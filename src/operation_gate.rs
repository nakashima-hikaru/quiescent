//! A generic admission gate for operations that must drain before shutdown.

#![allow(
    unsafe_code,
    reason = "owned operation guards are audited non-owning shutdown capabilities"
)]

use crate::drain_gate::{DetachedDrainPermit, DrainPermit, TerminalDrainGate};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
/// Returned when an operation tries to enter a gate that is closing.
pub struct GateClosed;

/// A one-way admission gate for shutting down work exactly once.
///
/// Operations enter through [`OperationGate::enter`] while the gate is open.
/// [`OperationGate::close`] refuses new operations, and the
/// returned guard waits for admitted ones to finish. The gate never reopens.
pub struct OperationGate {
    drain: TerminalDrainGate,
}

impl Default for OperationGate {
    fn default() -> Self {
        Self::new()
    }
}

impl OperationGate {
    /// Creates an open gate.
    pub const fn new() -> Self {
        Self {
            drain: TerminalDrainGate::new(),
        }
    }

    #[inline]
    /// Returns whether closing has begun and new operations are refused.
    pub fn is_closing(&self) -> bool {
        self.drain.is_sealed()
    }

    #[inline]
    /// Returns the number of operations currently inside the gate.
    ///
    /// The value is a snapshot and may be stale by the time it is observed.
    pub fn active(&self) -> usize {
        self.drain.active()
    }

    /// Begins closing the gate to prevent new admissions.
    ///
    /// Formal theorem [OG-1]: After this linearization point (`drain.seal()`),
    /// all future `enter` and `enter_owned` attempts will return `Err(GateClosed)`.
    #[inline]
    pub fn begin_close(&self) {
        self.drain.seal();
    }

    /// Enters an operation producing an RAII-scoped [`OperationGuard`].
    ///
    /// Formal theorem [OG-1], [OG-3]: Guarantees a live permit backed by active count.
    /// Linearization point: `self.drain.try_enter()`.
    #[inline]
    pub fn enter(&self) -> Result<OperationGuard<'_>, GateClosed> {
        let permit = self.drain.try_enter().map_err(|_| GateClosed)?;
        Ok(OperationGuard { _permit: permit })
    }

    /// Enters an operation whose guard cannot borrow the gate directly.
    ///
    /// # Safety
    ///
    /// The owner must retain the gate through all accesses by the returned
    /// guard, including its final release notification. Sealing and draining
    /// this same gate synchronizes with that final access; the owner may then
    /// be reclaimed if no other capability can access it.
    ///
    /// Formal theorem [OG-4]: Owned guard establishes a reclamation barrier until release.
    pub unsafe fn enter_owned(&self) -> Result<OwnedOperationGuard, GateClosed> {
        // SAFETY: the caller retains this gate through final release and drain.
        let permit = unsafe { self.drain.try_enter_detached() }.map_err(|_| GateClosed)?;
        Ok(OwnedOperationGuard { _permit: permit })
    }

    /// Refuses new operations and returns a guard whose
    /// [`wait`](TerminationWaitGuard::wait) blocks until admitted ones finish.
    ///
    /// Formal theorem [OG-1], [OG-2]: Marks gate closed and initiates drain barrier.
    pub fn close(&self) -> TerminationWaitGuard<'_> {
        self.begin_close();
        TerminationWaitGuard { gate: self }
    }
}

/// An admitted operation. The gate cannot finish draining until it is dropped.
pub struct OperationGuard<'a> {
    _permit: DrainPermit<'a>,
}

/// An admitted operation that does not borrow its gate.
///
/// Created by the unsafe [`OperationGate::enter_owned`], whose caller keeps
/// the gate alive until this guard is released.
pub struct OwnedOperationGuard {
    _permit: DetachedDrainPermit,
}

impl OwnedOperationGuard {
    /// Explicit consuming counterpart of Drop. The exact gate is retained in
    /// the permit; callers cannot release an unrelated operation count.
    pub fn release(self) {
        drop(self);
    }
}

impl OperationGuard<'_> {
    /// Leaves the gate. Equivalent to dropping the guard.
    pub fn release(self) {
        drop(self);
    }
}

#[must_use = "call wait to observe terminal operation drain"]
/// Returned by [`OperationGate::close`]; call
/// [`wait`](Self::wait) to block until admitted operations have finished.
pub struct TerminationWaitGuard<'a> {
    gate: &'a OperationGate,
}

impl<'a> TerminationWaitGuard<'a> {
    /// Waits until all operations admitted before or during close have finished.
    ///
    /// Formal theorem [OG-2]: Upon return, `active == 0` and quiescence is certified.
    pub fn wait(self) -> OperationsDrained<'a> {
        self.gate.drain.wait();
        OperationsDrained { gate: self.gate }
    }
}

/// A persistent terminal observation, not exclusive ownership of any protected
/// allocation. OperationGate never reopens; this fact may be copied/reobserved.
#[derive(Clone, Copy)]
pub struct OperationsDrained<'a> {
    gate: &'a OperationGate,
}

impl OperationsDrained<'_> {
    /// Returns whether this observation was issued by `gate`.
    pub fn belongs_to(&self, gate: &OperationGate) -> bool {
        std::ptr::eq(self.gate, gate)
    }
}

impl std::fmt::Display for GateClosed {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("operation gate is closed")
    }
}

impl std::error::Error for GateClosed {}

impl std::fmt::Debug for OperationGate {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("OperationGate")
            .field("closing", &self.is_closing())
            .field("active", &self.active())
            .finish()
    }
}

impl std::fmt::Debug for TerminationWaitGuard<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TerminationWaitGuard")
            .field("gate", self.gate)
            .finish()
    }
}

impl std::fmt::Debug for OperationsDrained<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("OperationsDrained")
            .field("gate", self.gate)
            .finish()
    }
}

impl std::fmt::Debug for OperationGuard<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("OperationGuard")
            .finish_non_exhaustive()
    }
}

impl std::fmt::Debug for OwnedOperationGuard {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("OwnedOperationGuard")
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_permit_release_is_drained_by_the_close_wait() {
        let gate = OperationGate::new();
        let permit = gate.enter().unwrap();
        let wait = gate.close();
        assert!(gate.enter().is_err());
        permit.release();
        wait.wait();
    }

    #[test]
    fn miri_terminal_drain_observation_is_repeatable_and_bound_to_its_gate() {
        let gate = OperationGate::new();
        let other = OperationGate::new();
        let drained = gate.close().wait();
        let repeated = gate.close().wait();
        assert!(drained.belongs_to(&gate));
        assert!(repeated.belongs_to(&gate));
        assert!(!drained.belongs_to(&other));
        assert!(gate.enter().is_err());
    }

    #[test]
    fn an_operation_guard_releases_its_permit() {
        let gate = OperationGate::new();
        let operation = gate.enter().unwrap();
        gate.begin_close();
        drop(operation);
        gate.close().wait();
    }

    #[test]
    fn miri_owned_operation_drains_before_reclaiming_its_gate() {
        for _ in 0..8 {
            let owner = crate::published_owner::PublishedOwner::new(OperationGate::new());
            // SAFETY: sealing and waiting retains the owner through the
            // permit's final gate access, including its notification tail.
            let permit = unsafe { owner.enter_owned() }.unwrap();
            let worker = std::thread::spawn(move || drop(permit));
            owner.close().wait();
            drop(owner);
            worker.join().unwrap();
        }
    }
}
