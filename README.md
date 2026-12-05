# quiescent

Admission gates, drain barriers, and ownership primitives for shutting concurrent subsystems down without losing in-flight work.

The central pattern is *seal, drain, then tear down*: refuse new work, wait for every admitted operation to finish, and only then destroy shared state.

| Module | Purpose |
| --- | --- |
| `sealable_counter` | Fail-stop active counter that can be sealed, drained, and reopened |
| `drain_gate` | Single- and multi-stripe sealable admission gates with blocking drain |
| `operation_gate` | Admission gate for operations that must drain before shutdown |
| `rotating_read_domain` | Two-generation reader domain with a grace-period callback |
| `service_slot` | Lazily published service whose owner is recovered after readers drain |
| `published_owner` | Unique allocation ownership compatible with published raw readers |
| `rollback` | Consuming rollback for an owner that stays intact until transferred |
| `thread_affine` | Thread-affine ownership with explicit owner-thread witnesses |
| `quota` | Bounded permit counter |
| `panic` | Panic containment that never runs arbitrary payload destructors |
| `invariant` | Checked arithmetic that aborts on accounting violations |
| `sync` | Non-poisoning `parking_lot` primitives used by the other modules |

The crate has no platform-specific dependencies. It was extracted from the [`xlfn`](https://crates.io/crates/xlfn) Excel add-in framework.

## Verification

Beyond unit tests, the protocols are checked at several layers:

- **Verus** — the shared transition expressions of `sealable_counter`, `drain_gate`, `published_owner`, `rotating_read_domain`, and `service_slot` are included verbatim by the proofs in [`verification/verus`](verification/verus). See [the trusted boundary](verification/verus/TCB.md) for what is and is not proven.
- **Loom** — modeled memory-order interleavings for the atomic protocols.
- **Miri** — pointer, aliasing, and ownership paths under both borrow models.
- **Typestate fixtures** — compile-fail tests in [`tools/typestate`](tools/typestate) that pin the capability APIs.

`quiescent` is pre-1.0. Minor versions may contain breaking changes.

Documentation: [API docs](https://docs.rs/quiescent) | [crates.io](https://crates.io/crates/quiescent)

## Development

The repository uses [`just`](https://github.com/casey/just) recipes and a [`uv`](https://docs.astral.sh/uv/)-managed Python project in `tools/` for its checks:

```bash
just quick      # fmt, Python tooling, panic-boundary audit, typestate, clippy, tests
just miri       # Miri under Stacked and Tree Borrows
just verus      # Verus TCB audit and proofs (see verification/verus)
just check      # quick + docs, cargo-deny and package build
```
