# quiescent

**Deterministic, synchronous teardown and hot-swapping for shared state in Rust.**

Shut down, replace, or unload shared state while other threads may still be using it — without losing in-flight work and without guessing when memory is safe to free.

Every primitive in `quiescent` follows the same three-step lifecycle:

1. **Seal** — refuse new work.
2. **Drain** — block until every already-admitted operation has finished.
3. **Tear down** — destroy or replace the shared state on a thread *you* choose, knowing no reader or worker can still touch it.

- **Synchronous & runtime-agnostic:** waiting parks the calling thread; no async runtime and no OS-specific dependencies.
- **Checked at four layers:** Verus proofs for core state transitions, Loom model checking, Miri (Stacked & Tree Borrows), and typestate compile-fail tests.

> **Status:** Pre-1.0 (minor versions may include breaking changes). Requires **Rust 1.100+**.
> [API docs][docs] · [crates.io][crates]

## Where `quiescent` fits

* **Unloading plugins, DLLs, or FFI modules safely.**
  A host (such as Excel, an audio DAW, a game engine hot-reloading plugins, or a C/C++ application) invokes your `extern "C"` callbacks from arbitrary threads, then calls your unload hook and immediately unmaps the module or invalidates host handles. Leaving an in-flight callback running—or letting a panic unwind across FFI—crashes the process.
  → Gate every entry point with [`operation_gate::OperationGate`][mod-op-gate] and wrap callback bodies in [`panic::catch_no_unwind`][mod-panic].

* **Hot-reloading heavy read-mostly state without stalling readers on `Drop`.**
  Worker threads read a routing table, compiled pricing/ML model, or memory-mapped index on every request, so `RwLock` contention is unacceptable. With `arc-swap`, the old value is dropped on whichever reader happens to release the last `Arc`—potentially running a slow `Drop` (closing sockets, flushing files, freeing gigabytes of memory) on a latency-sensitive hot path.
  → Use [`service_slot::ReplaceableServiceSlot`][type-replaceable] so readers enter lock-freely and the updater thread receives the retired value back synchronously for deterministic cleanup.

* **Lazily initializing an expensive subsystem and cleanly tearing it down.**
  An embedded database, telemetry sink, connection pool, or background worker shouldn't start until first use—yet at shutdown you need ownership back on the coordinator thread to flush buffers and join threads. `OnceLock` cannot give ownership back through a shared reference such as a `static`, and `Mutex<Option<T>>` serializes every reader.
  → Use [`service_slot::GenerationServiceSlot`][type-generation] for on-demand startup with deterministic reclaim, or [`drain_gate`][mod-drain-gate] when you need repeatable `seal → wait → reopen` quiesce cycles (for example, pausing workers to take a consistent snapshot or compact state).

* **Graceful shutdown of synchronous servers and thread pools.**
  When a non-async service receives `SIGTERM`, it must stop accepting new requests, let in-flight handlers complete, and only then flush WALs or close shared sockets—without pulling in an async runtime just for task tracking.
  → Use [`operation_gate::OperationGate`][mod-op-gate] for shutdown draining, and pair with [`quota::Quota`][mod-quota] when you also need to bound concurrent in-flight requests or buffer leases.

## Installation

```bash
cargo add quiescent
```

## Quick start

Use [`OperationGate`][mod-op-gate] when worker threads handle requests and a coordinator needs to stop admitting new work and wait for all in-flight work to finish before releasing shared state:

```rust
use quiescent::operation_gate::OperationGate;
use std::sync::Arc;
use std::thread;

let gate = Arc::new(OperationGate::new());

let workers: Vec<_> = (0..4)
    .map(|_| {
        let gate = Arc::clone(&gate);
        thread::spawn(move || {
            // Admitted only while the gate is open; the guard stays counted until dropped.
            while let Ok(_request) = gate.enter() {
                thread::yield_now(); // handle one request
            }
        })
    })
    .collect();

// 1. Seal & 2. Drain: refuse new requests and wait for in-flight ones to finish.
gate.close_and_wait_begin().wait();
assert_eq!(gate.active(), 0);

// 3. Tear down: safe to release shared state here.
for worker in workers {
    worker.join().unwrap();
}
```

Entering and leaving the gate are lock-free atomic updates; only the closing thread ever waits.

## More examples

<details>
<summary><strong>Hot-swapping shared state</strong> (<code>ReplaceableServiceSlot</code>)</summary>

```rust
use quiescent::service_slot::ReplaceableServiceSlot;
use std::convert::Infallible;

struct Config {
    limit: usize,
}

let slot = ReplaceableServiceSlot::new();
// The closure validates the swap before anything is published; an `Err` leaves the current value in place.
slot.replace_with(Box::new(Config { limit: 10 }), |_, _| Ok::<_, Infallible>(()))
    .unwrap();

// Readers borrow the current value without touching a shared reference count.
if let Some(config) = slot.read_if_ready() {
    assert_eq!(config.limit, 10);
} // drop the read guard before replacing from the same thread

// Publishing a new version waits until all readers of the old one have left,
// then returns the old value synchronously for deterministic cleanup.
let retired = slot
    .replace_with(Box::new(Config { limit: 20 }), |_, _| Ok::<_, Infallible>(()))
    .unwrap();
assert_eq!(retired.map(|old| old.into_inner().limit), Some(10));
```

</details>

<details>
<summary><strong>Lazily built services with deterministic teardown</strong> (<code>GenerationServiceSlot</code>)</summary>

```rust
use quiescent::service_slot::GenerationServiceSlot;

struct Pool {
    size: usize,
}

// Config: `usize`, Service: `Pool`, Init error: `String`
let slot = GenerationServiceSlot::<usize, Pool, String>::new();
slot.arm(4).unwrap(); // configure without building yet

// First reader initializes the service; concurrent readers wait for it.
let pool = slot
    .read(|size| Ok(Box::new(Pool { size })), |_| {})
    .unwrap();
assert_eq!(pool.size, 4);
drop(pool);

// Withdraw publication, wait for readers, and take ownership back.
// `|| ()` runs if nothing was ever built; the second closure shuts down the drained service.
let (owner, ()) = slot.seal(|| (), |_pool| Ok(())).unwrap().into_parts();
assert_eq!(owner.map(|pool| pool.size), Some(4));
```

</details>

<details>
<summary><strong>Containing panics at FFI boundaries</strong> (<code>panic::catch_no_unwind</code>)</summary>

```rust
use quiescent::panic::catch_no_unwind;

extern "C" fn on_host_callback(value: i32) -> i32 {
    // Prevents unwinding into the host — even if the panic payload's Drop panics.
    catch_no_unwind(|| value.checked_mul(2).expect("overflow")).unwrap_or(-1)
}

assert_eq!(on_host_callback(21), 42);
assert_eq!(on_host_callback(i32::MAX), -1);
```

</details>

<details>
<summary><strong>Bounding concurrent work</strong> (<code>Quota</code>)</summary>

```rust
use quiescent::quota::Quota;

let quota = Quota::new(2);
let first = quota.try_acquire().unwrap();
let _second = quota.try_acquire().unwrap();
assert!(quota.try_acquire().is_err()); // 3rd request is refused

drop(first);
assert!(quota.try_acquire().is_ok());
```

</details>

## How it compares to alternatives

| Approach | Limitation at teardown | With `quiescent` |
| :--- | :--- | :--- |
| `Arc<T>` alone | Freed by whichever thread drops the last clone, at an unpredictable time | Coordinator seals, waits, and destroys the value itself |
| `RwLock<T>` | Every read contends on a single lock word; writers wait behind readers on each update | Readers enter through per-thread stripes; only the closing/replacing thread waits |
| `arc-swap`, `crossbeam-epoch` | Old values are reclaimed *eventually* once references or epochs clear | `replace_with` returns the old value synchronously once its readers have drained |
| `OnceLock<T>` / `Mutex<Option<T>>` | Cannot reclaim ownership through a shared reference (such as a `static`), or serializes every read behind a mutex | `GenerationServiceSlot` initializes lazily, serves reads lock-freely after initialization, and reclaims ownership on `seal` |
| `tokio_util::task::TaskTracker` | Tracks async tasks inside a Tokio runtime | Tracks synchronous threads and foreign callbacks with no runtime required |

## Module overview

### High-level primitives (start here)

| Module | Purpose |
| :--- | :--- |
| [`operation_gate`][mod-op-gate] | One-way gate: admit operations until shutdown, then wait for all to finish |
| [`drain_gate`][mod-drain-gate] | Reopenable gate with typestate-checked `seal → wait → reopen` control and optional per-thread striping |
| [`service_slot`][mod-service-slot] | Publish and reclaim a lazy service ([`GenerationServiceSlot`][type-generation]), or hot-swap it atomically ([`ReplaceableServiceSlot`][type-replaceable]) |
| [`quota`][mod-quota] | Bound the number of outstanding permits |
| [`panic`][mod-panic] | Catch panics at FFI/module boundaries without running arbitrary payload destructors |

### Low-level primitives & building blocks

| Module | Purpose |
| :--- | :--- |
| `rotating_read_domain` | Run a callback after every reader of the previous generation has left (RCU-style grace periods) |
| `sealable_counter` | Underlying sealable active counter for building custom gates |
| `published_owner` | Keep a `Box` owner valid while raw pointers to it are published to readers |
| `rollback` | Automatically undo a multi-step ownership transfer on error or panic |
| `thread_affine` | Confine state to its owning thread and require a witness to access it |
| `invariant`, `sync` | Fail-stop checked arithmetic and non-poisoning locks used internally |

## Caveats & safety contract

- **Never wait on a gate you are currently inside.** Closing a gate or replacing a slot while the same thread still holds a guard will deadlock.
- **Accounting bugs abort the process.** Counter overflow or releasing without a matching admission calls `invariant::fail_stop` instead of continuing with corrupted state.
- **Detached / owned permits are `unsafe`.** APIs like `enter_owned` let a guard outlive a borrow; the caller must keep the gate alive until the guard is released.
- **Blocking, not async.** Call `wait` from a regular OS thread (or `spawn_blocking`), not directly inside an async task.

## Verification

Beyond unit tests, `quiescent` checks its concurrency protocols at four layers:

- **Verus** — shared transition expressions of `sealable_counter`, `drain_gate`, `published_owner`, `rotating_read_domain`, and `service_slot` are included verbatim in the proofs under [`verification/verus`][verus] (see [the trusted boundary][tcb] for what is and is not proven).
- **Loom** — exhaustive or explicitly bounded memory-order interleaving tests for atomic protocols.
- **Miri** — pointer, aliasing, and ownership checks under both Stacked Borrows and Tree Borrows.
- **Typestate fixtures** — compile-fail tests in [`tools/typestate`][typestate] pinning the capability APIs.

## Background & development

`quiescent` was extracted from the [`xlfn`][xlfn] Excel add-in framework, where it guards add-in FFI callbacks, background services, and DLL unload.

Checks are managed via [`just`][just] recipes and a [`uv`][uv]-managed Python environment in `tools/`:

```bash
just quick   # fmt, Python tooling, panic-boundary audit, typestate, clippy, tests
just miri    # Miri under Stacked and Tree Borrows
just verus   # Verus TCB audit and proofs (see verification/verus)
just check   # quick + docs, cargo-deny, and package build
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.

[docs]: https://docs.rs/quiescent
[crates]: https://crates.io/crates/quiescent
[mod-op-gate]: https://docs.rs/quiescent/latest/quiescent/operation_gate/index.html
[mod-drain-gate]: https://docs.rs/quiescent/latest/quiescent/drain_gate/index.html
[mod-service-slot]: https://docs.rs/quiescent/latest/quiescent/service_slot/index.html
[type-replaceable]: https://docs.rs/quiescent/latest/quiescent/service_slot/struct.ReplaceableServiceSlot.html
[type-generation]: https://docs.rs/quiescent/latest/quiescent/service_slot/struct.GenerationServiceSlot.html
[mod-quota]: https://docs.rs/quiescent/latest/quiescent/quota/index.html
[mod-panic]: https://docs.rs/quiescent/latest/quiescent/panic/index.html
[verus]: verification/verus
[tcb]: verification/verus/TCB.md
[typestate]: tools/typestate
[xlfn]: https://github.com/nakashima-hikaru/xlfn
[just]: https://github.com/casey/just
[uv]: https://docs.astral.sh/uv/
