# Native representation work

This plan lists missing native connections. Shared kernels and resource models
remain useful, but completion requires the same fields, allocations and gate
instances through admission, observation, rotation, retirement and
recovery. No project-owned trusted adapter is authorized to assume that result.

| Native surface | Proof surface | Required connection |
| --- | --- | --- |
| `SealableCounter.state: AtomicUsize` | Independent vstd atomic and lifecycle instance | Bind permissions and operations to the actual state field and history |
| Idle rotation and retirement queues | vstd transition handle, current atomic, stripe leases and exact withdrawn records | Connect the native owner, guards, callback and restored state to those resources |
| `parking_lot` guards and wait/notify | Executable wait models and vstd locks | Preserve object identity, unlock/relock, lost-wakeup discipline, RAII and unwind exits |
| Box conversion and Drop | `HeapPermission` supplied at initialization and recovered after drain | Transfer matching layout/provenance/allocator rights exactly once and destroy inline payloads in place |

## Required invariants

- Atomic construction issues permission for the actual location. Failed and
  spuriously failed CAS preserve the matching resources. A fresh proof atomic
  does not identify an existing native field.
- Per-location arithmetic does not establish cross-location publication. Native
  Relaxed/Release/Acquire operations and fences need a memory-order argument;
  a SeqCst proof backend cannot silently replace them.
- Atomic interior mutability remains compatible with payload read permissions.
  A whole-allocation permission cannot imply that embedded atomics are frozen.
- Primitive lock/wait contracts provide mutual exclusion and wait behavior.
  Admission, notification, sealed quiescence and reclamation remain caller
  obligations.
- Box conversion preserves allocation identity, initialized memory, provenance
  and allocator permission. Generic Drop, unwind cleanup and unsized
  `PublishedOwner` payloads require explicit treatment.
- Ghost erasure preserves native operations and lock structure.
