# quiescent

Shut down, replace, or unload shared state while other threads may still be using it — without losing in-flight work and without guessing when it is safe to free memory.

Every primitive in this crate follows the same three steps:

1. **Seal** — refuse new work.
2. **Drain** — wait until every piece of work that was already admitted has finished.
3. **Tear down** — destroy or replace the shared state, on a thread *you* choose, knowing nobody can still be touching it.

## When to use it

- **Graceful shutdown of a service or worker pool.** Requests arrive from many threads; on shutdown you need to stop accepting new ones and know exactly when the last in-flight one has returned, so you can release sockets, flush buffers, or free state. → [`operation_gate`](#graceful-shutdown)
- **Hot-reloading a value read on a hot path.** Readers on many threads look at a configuration, routing table, or compiled model; a writer occasionally swaps in a new version and wants the old one back, synchronously, once no reader can still see it. → [`service_slot::ReplaceableServiceSlot`](#hot-swapping-shared-state)
- **Lazily built services with deterministic teardown.** Build an expensive service on first use, share it with readers, and later take its ownership back for an orderly shutdown. → [`service_slot::GenerationServiceSlot`](#lazily-built-services)
- **Plugin, DLL, or FFI callback lifetimes.** A host calls into your code from arbitrary threads; before the module is unloaded you must be certain no callback is still running, and panics must never unwind across the boundary. → [`operation_gate`](#graceful-shutdown), [`panic`](#containing-panics-at-ffi-boundaries)
- **Deferred reclamation (RCU-style).** Readers run without locks; writers retire old data and free it after a grace period in which every reader that could still observe it has left. → `rotating_read_domain`
- **Bounding concurrent work.** Cap how many requests, subscriptions, or buffers may be outstanding at once. → [`quota`](#bounding-concurrent-work)

The crate targets synchronous code: waiting parks the calling thread. It has no async runtime dependency and no platform-specific dependencies.

## Examples

### Graceful shutdown

```rust
use quiescent::operation_gate::OperationGate;
use std::sync::Arc;
use std::thread;

let gate = Arc::new(OperationGate::new());

let workers: Vec<_> = (0..4)
    .map(|_| {
        let gate = Arc::clone(&gate);
        thread::spawn(move || {
            // Each request is admitted only while the gate is open. The guard
            // keeps the request counted until it is dropped.
            while let Ok(_request) = gate.enter() {
                thread::yield_now(); // ... handle one request ...
            }
        })
    })
    .collect();

// Refuse new requests, then block until every admitted request has finished.
gate.close_and_wait_begin().wait();
assert_eq!(gate.active(), 0);
// Nothing can be inside the gate any more: tear down shared state here.

for worker in workers {
    worker.join().unwrap();
}
```

Entering and leaving the gate are lock-free atomic updates; only the closing thread ever waits.

### Hot-swapping shared state

```rust
use quiescent::service_slot::ReplaceableServiceSlot;
use std::convert::Infallible;

struct Config {
    limit: usize,
}

let slot = ReplaceableServiceSlot::new();
slot.replace_with(Box::new(Config { limit: 10 }), |_, _| Ok::<_, Infallible>(()))
    .unwrap();

// Readers borrow the current value without touching a shared reference count.
if let Some(config) = slot.read_if_ready() {
    assert_eq!(config.limit, 10);
} // the read guard must be dropped before this thread replaces the value

// Publishing a new version returns once every reader of the old one has left,
// and hands the old value back for deterministic cleanup.
let retired = slot
    .replace_with(Box::new(Config { limit: 20 }), |_, _| Ok::<_, Infallible>(()))
    .unwrap();
assert_eq!(retired.map(|old| old.into_inner().limit), Some(10));
```

### Lazily built services

```rust
use quiescent::service_slot::GenerationServiceSlot;

struct Pool {
    size: usize,
}

// Configuration `usize`, service `Pool`, initialization error `String`.
let slot = GenerationServiceSlot::<usize, Pool, String>::new();
slot.arm(4).unwrap(); // configure; nothing is built yet

// The first reader builds the service; concurrent readers wait for it.
let pool = slot
    .read(|size| Ok(Box::new(Pool { size })), |_| {})
    .unwrap();
assert_eq!(pool.size, 4);
drop(pool);

// Withdraw publication, wait for readers, and take ownership back.
let (owner, ()) = slot.seal(|| (), |_pool| Ok(())).unwrap().into_parts();
assert_eq!(owner.map(|pool| pool.size), Some(4));
```

### Containing panics at FFI boundaries

```rust
use quiescent::panic::catch_no_unwind;

extern "C" fn on_host_callback(value: i32) -> i32 {
    // A panic never unwinds into the host. Unlike `catch_unwind` followed by
    // dropping the payload, a panicking payload destructor cannot escape either.
    catch_no_unwind(|| value.checked_mul(2).expect("overflow")).unwrap_or(-1)
}

assert_eq!(on_host_callback(21), 42);
assert_eq!(on_host_callback(i32::MAX), -1);
```

### Bounding concurrent work

```rust
use quiescent::quota::Quota;

let quota = Quota::new(2);
let first = quota.try_acquire().unwrap();
let _second = quota.try_acquire().unwrap();
assert!(quota.try_acquire().is_err()); // the third request is refused

drop(first);
assert!(quota.try_acquire().is_ok());
```

## How it differs from common alternatives

| Approach | What happens at teardown | quiescent instead |
| --- | --- | --- |
| `Arc<T>` alone | The value is freed by whichever thread drops the last clone, at a time you do not control | The coordinator seals, waits, and destroys the value itself |
| `RwLock<T>` | Every read contends on one lock word; the writer waits behind readers on each update | Readers enter through per-thread stripes; only the closing or replacing thread waits |
| `arc-swap`, `crossbeam-epoch` | Old values are reclaimed eventually, when the last reference or epoch goes away | `replace_with` returns the old value synchronously once its readers have drained |
| `tokio_util::task::TaskTracker` | Tracks async tasks inside a runtime | Tracks synchronous threads and foreign callbacks; no runtime required |

## Module guide

| Module | Use it when you need to |
| --- | --- |
| `operation_gate` | Admit operations until shutdown, then wait for all of them to finish (one-way) |
| `drain_gate` | The same, but reopenable, with typestate-checked `seal → wait → reopen` control and optional per-thread striping |
| `service_slot` | Publish a service to readers and take it back (`GenerationServiceSlot`), or swap it atomically (`ReplaceableServiceSlot`) |
| `rotating_read_domain` | Run a callback after every reader of the previous generation has left (grace periods, deferred reclamation) |
| `quota` | Bound the number of outstanding permits |
| `panic` | Catch panics at a boundary without running arbitrary payload destructors |
| `rollback` | Undo a multi-step ownership transfer automatically if a step fails or panics |
| `published_owner` | Keep a `Box` owner valid while raw pointers to it are published to readers |
| `thread_affine` | Keep state on its owning thread and require a witness to access it |
| `sealable_counter` | Build your own gate on the underlying sealable active counter |
| `invariant`, `sync` | Fail-stop checked arithmetic and the non-poisoning locks used by the other modules |

## Things to know

- **Do not wait on a gate you are inside.** Closing a gate or replacing a slot while the same thread still holds one of its guards blocks forever.
- **Accounting bugs abort.** Counter overflow or a release without a matching admission terminates the process (`invariant::fail_stop`) instead of continuing with corrupted state.
- **Detached and owned permits are `unsafe`.** Variants such as `enter_owned` let a guard outlive a borrow; the caller must keep the gate alive until that guard is released.
- **Blocking, not async.** Call waits from a regular thread (or `spawn_blocking`), not from an async task.

## Verification

Beyond unit tests, the protocols are checked at several layers:

- **Verus** — the shared transition expressions of `sealable_counter`, `drain_gate`, `published_owner`, `rotating_read_domain`, and `service_slot` are included verbatim by the proofs in [`verification/verus`](verification/verus). See [the trusted boundary](verification/verus/TCB.md) for what is and is not proven.
- **Loom** — modeled memory-order interleavings for the atomic protocols.
- **Miri** — pointer, aliasing, and ownership paths under both borrow models.
- **Typestate fixtures** — compile-fail tests in [`tools/typestate`](tools/typestate) that pin the capability APIs.

## Status

`quiescent` is pre-1.0; minor versions may contain breaking changes. It requires Rust 1.100 or later. It was extracted from the [`xlfn`](https://crates.io/crates/xlfn) Excel add-in framework, where it guards add-in callbacks, background services, and module unload.

Documentation: [API docs](https://docs.rs/quiescent) | [crates.io](https://crates.io/crates/quiescent)

## Development

The repository uses [`just`](https://github.com/casey/just) recipes and a [`uv`](https://docs.astral.sh/uv/)-managed Python project in `tools/` for its checks:

```bash
just quick      # fmt, Python tooling, panic-boundary audit, typestate, clippy, tests
just miri       # Miri under Stacked and Tree Borrows
just verus      # Verus TCB audit and proofs (see verification/verus)
just check      # quick + docs, cargo-deny and package build
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
