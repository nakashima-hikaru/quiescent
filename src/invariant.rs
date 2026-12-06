//! Fail-stop primitives for internal ownership accounting.

use std::sync::atomic::{AtomicUsize, Ordering};

/// Stops the process after an internal ownership invariant is violated.
#[cold]
pub(crate) fn fail_stop() -> ! {
    std::process::abort()
}

#[inline]
fn checked_atomic_sub_ordered(
    counter: &AtomicUsize,
    amount: usize,
    success: Ordering,
    failure: Ordering,
) -> usize {
    counter
        .try_update(success, failure, |value| value.checked_sub(amount))
        .unwrap_or_else(|_| fail_stop())
}

/// Subtracts accounting units without publishing or acquiring other memory.
/// The owner must provide lifetime synchronization independently of this count.
#[inline]
pub(crate) fn checked_atomic_sub_relaxed(counter: &AtomicUsize, amount: usize) -> usize {
    checked_atomic_sub_ordered(counter, amount, Ordering::Relaxed, Ordering::Relaxed)
}

/// Releases one accounting unit without synchronizing other memory accesses.
#[inline]
pub(crate) fn checked_atomic_dec_relaxed(counter: &AtomicUsize) -> usize {
    checked_atomic_sub_relaxed(counter, 1)
}
