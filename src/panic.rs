//! Panic containment that never runs an arbitrary payload destructor.
//!
//! A caught panic's payload is arbitrary user data. Dropping it can panic
//! again, including during cleanup of another panic, so ordinary `catch_unwind`
//! followed by discarding its result is not a no-unwind boundary. These helpers
//! destroy only the standard `&'static str` and `String` payloads. Arbitrary
//! payloads are deliberately retained without running their destructors. This
//! leaks custom payloads and their resources only on that exceptional path,
//! in exchange for preserving ABI, notification, and teardown progress.
//!
//! Use ordinary `catch_unwind` only at boundaries that resume the original
//! payload. Consuming catches and worker joins should use these helpers. This
//! policy does not contain aborting panics, panicking panic hooks, or double
//! panics raised before unwinding reaches the boundary.

use std::mem::ManuallyDrop;
use std::panic::UnwindSafe;

/// Opaque marker that a panic was caught and its payload contained.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CaughtPanic;

/// Consumes a caught panic without invoking an arbitrary payload destructor.
/// This also accepts a worker's `JoinHandle::join` result.
///
/// ```
/// use quiescent::panic::{CaughtPanic, contain_panic};
///
/// let worker = std::thread::spawn(|| panic!("worker failed"));
/// assert_eq!(contain_panic(worker.join()), Err(CaughtPanic));
/// ```
pub fn contain_panic<T>(result: std::thread::Result<T>) -> Result<T, CaughtPanic> {
    result.map_err(|payload| {
        if payload.is::<&'static str>() || payload.is::<String>() {
            // Exact standard-library types have no user-defined destructor.
            drop(payload);
        } else {
            // Intentionally never destroyed: even trying to catch payload Drop
            // can abort if it unwinds through another panicking destructor.
            let _retained = ManuallyDrop::new(payload);
        }
        CaughtPanic
    })
}

/// Runs a panic-consuming boundary. Callers explicitly establish unwind
/// safety, using `AssertUnwindSafe` only for their audited cleanup operation.
///
/// ```
/// use quiescent::panic::{CaughtPanic, catch_no_unwind};
///
/// assert_eq!(catch_no_unwind(|| 7), Ok(7));
/// assert_eq!(catch_no_unwind(|| -> u8 { panic!("boom") }), Err(CaughtPanic));
/// ```
pub fn catch_no_unwind<T>(operation: impl FnOnce() -> T + UnwindSafe) -> Result<T, CaughtPanic> {
    contain_panic(std::panic::catch_unwind(operation))
}

impl std::fmt::Display for CaughtPanic {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("a panic was caught and contained")
    }
}

impl std::error::Error for CaughtPanic {}
