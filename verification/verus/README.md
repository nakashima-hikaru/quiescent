# Verus verification

This directory contains implementation-oriented protocol and ownership proofs.
Several proofs include production transition and control expressions verbatim
with `#[path]`, so the verified expression and the shipped one are the same
source. The remaining native representation obligations are listed in
[the worklist](REFINEMENT_WORKLIST.md); passing model proofs does not establish
an end-to-end proof of the native implementation.

The verification layers have distinct scopes:

| Layer | Scope |
| --- | --- |
| Verus | Shared arithmetic/control expressions and resource-backed protocol models |
| Loom | Exhaustive or explicitly bounded modeled memory-order interleavings |
| Miri | Executed pointer, aliasing and ownership paths under both borrow models |
| Typestate fixtures | Compile-time rejection of capability misuse (`tools/typestate`) |

## Maintained proof targets

| Target | Shared or modeled behavior | Remaining native boundary |
| --- | --- | --- |
| `sealable_counter` | Checked 32/64-bit admission, release, seal and reopen transitions (shares `src/sealable_counter/transitions.rs`) | Actual atomic location and concurrent history |
| `drain_gate` | Release/notify/unlock, wait reobservation, striped drain, idle seal and rollback (shares `src/drain_gate/protocol.rs`) | Native atomics, guards, wait/notify and stripe identity |
| `published_owner` | Initialized memory, provenance and allocator permission ownership | Native Box conversion, unsized payloads and Drop |
| `rotating_read_domain` | Reader retry, seal/publish/reopen, pending/idle recovery and certified queue withdrawal (shares `src/rotating_read_domain/protocol.rs` and `queue.rs`) | Native atomic/lock/queue identity and weak memory |
| `service_slot` | Publication, withdrawal and fault-state ownership | Native pointer publication and destruction |

`operation_gate`, `quota`, `rollback` and `thread_affine` have no Verus target;
they are covered by native tests, Loom, Miri and the typestate fixtures. See
[thread-affine](../thread-affine/README.md) for the binding-claim argument.

Native consuming service transactions bind publication and recovery to one
slot/lane and retain its transition lock. Published/withdrawn owners retain
their allocations on abandonment; quarantined owners have no ordinary payload
Drop. Normal slot and retirement-domain destruction drains before releasing
queued payloads. Gate management uses a separate exclusive claim, and admission
uses borrowed or lifetime-contracted detached permits. Rotating transactions
alone mint scoped generation/queue recovery capabilities. Queue extraction
stays non-dropping until queue/transition guards end; only then does the owning
retirement domain return a disposable batch.

The Verus targets retain their stated abstract/shared-expression scopes; they
do not mechanically prove all native capability wiring, allocation identity or
Box/Drop recovery. Detached owner lifetime remains a caller obligation even in
types with terminal-draining destructors. Verus objects and vstd atomics are
separate from the production fields unless a specific source connection is
stated. See [TCB.md](TCB.md) for trusted primitives, audit policy and claim
limits, and [NATIVE_ADAPTER_PLAN.md](NATIVE_ADAPTER_PLAN.md) for remaining
implementation work.

## Running verification

The installer needs `bash`, `curl`, `unzip`, `uv` and `rustup`. The uv project
in `tools/` selects Python 3.15:

```bash
./tools/install_verus.sh
just verus
```

The installer checks the pinned release against
`tools/verus_release_sha256.json`, reads the required Rust toolchain from the
release's `version.json`, and checks that Verus starts. It refuses an existing
destination. The default destination is
`~/.local/share/quiescent/verus/<version>/<platform>`; add it to `PATH` or
supply a new dedicated directory as the first argument. Updating the verifier
requires reviewing and committing the corresponding platform hashes.

`just verus` runs the TCB compliance audit (`just verus-audit`) and verifies
every maintained proof target directly with Verus.

```bash
# List proof entry points without invoking Verus.
uv run --project tools --locked python -B -m quiescent_tools.check_verus_refinement --list

# Save timings locally when diagnosing verification throughput.
uv run --project tools --locked python -B -m quiescent_tools.check_verus_refinement --jobs 2 --report /tmp/verus-timings.json
```
