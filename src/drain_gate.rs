//! Single- and multi-stripe sealable admission gates.

use std::cell::Cell;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::sync::{Condvar, Mutex, MutexGuard};
use crossbeam_utils::CachePadded;

pub use crate::sealable_counter::Sealed;
use crate::sealable_counter::{ReleaseOutcome, ReopenError, SealableCounter};

mod control;
mod protocol;
pub use control::*;
use protocol::protocol_expr;

/// Synchronization surface shared by the production protocol and its Loom
/// model. Implementations are private and cannot run application callbacks.
trait IdleWait {
    type Guard<'a>
    where
        Self: 'a;

    fn lock(&self) -> Self::Guard<'_>;
    fn wait<'a>(&'a self, guard: Self::Guard<'a>) -> Self::Guard<'a>;
    fn notify_all(&self);
}

struct IdleNotification {
    lock: Mutex<()>,
    changed: Condvar,
    #[cfg(test)]
    before_wait: Mutex<Option<std::sync::mpsc::Sender<()>>>,
}

impl IdleNotification {
    const fn new() -> Self {
        Self {
            lock: Mutex::new(()),
            changed: Condvar::new(),
            #[cfg(test)]
            before_wait: Mutex::new(None),
        }
    }
}

impl IdleWait for IdleNotification {
    type Guard<'a> = MutexGuard<'a, ()>;

    fn lock(&self) -> Self::Guard<'_> {
        self.lock.lock()
    }

    fn wait<'a>(&'a self, mut guard: Self::Guard<'a>) -> Self::Guard<'a> {
        #[cfg(test)]
        if let Some(entered) = self.before_wait.lock().take() {
            let _ = entered.send(());
        }
        self.changed.wait(&mut guard);
        guard
    }

    fn notify_all(&self) {
        self.changed.notify_all();
    }
}

/// A stack-local view for releases that can permit immediate owner reclamation.
/// Each borrowed field is interior mutable; the view avoids keeping a shared
/// borrow of the containing gate's immutable padding alive past mutex unlock.
struct IdleNotificationRef<'a> {
    lock: &'a Mutex<()>,
    changed: &'a Condvar,
}

impl IdleWait for IdleNotificationRef<'_> {
    type Guard<'a>
        = MutexGuard<'a, ()>
    where
        Self: 'a;

    fn lock(&self) -> Self::Guard<'_> {
        self.lock.lock()
    }

    fn wait<'a>(&'a self, mut guard: Self::Guard<'a>) -> Self::Guard<'a> {
        self.changed.wait(&mut guard);
        guard
    }

    fn notify_all(&self) {
        self.changed.notify_all();
    }
}

fn release_and_notify<W: IdleWait>(
    idle: &W,
    release: impl FnOnce() -> ReleaseOutcome,
) -> ReleaseOutcome {
    // The last count remains live until this lock is acquired. Publishing
    // zero before locking would let a waiter reclaim the gate while release
    // was still trying to access its mutex/condvar.
    protocol::release_tail!(guard, outcome;
        idle.lock(), release(), idle.notify_all(), drop(guard))
}

// The unique wait/control claim outlives this cleanup; a releaser that
// already retained its count can still finish its notification under idle.lock.
struct WaitRegistration<F: FnOnce()>(Option<F>);

impl<F: FnOnce()> Drop for WaitRegistration<F> {
    fn drop(&mut self) {
        if let Some(clear) = self.0.take() {
            clear();
        }
    }
}

fn wait_for_idle<W: IdleWait>(
    idle: &W,
    mut register_and_observe: impl FnMut() -> usize,
    clear: impl FnOnce(),
) {
    // On unwind, clear only our registration; the exclusive control claim
    // prevents a replacement waiter from registering until this returns.
    let registration = WaitRegistration(Some(clear));
    // Register through each counter's RMW under this mutex. Either the last
    // release won that RMW and we observe zero, or it must retain its count
    // until we atomically unlock and park. Re-observe after every wake.
    protocol::wait_loop!(guard, active;
        idle.lock(), register_and_observe(), idle.wait(guard), drop(registration), drop(guard);)
}

fn wait_for_idle_timeout(
    idle: &IdleNotification,
    timeout: std::time::Duration,
    mut register_and_observe_idle: impl FnMut() -> bool,
    clear: impl FnOnce(),
) -> bool {
    let deadline = std::time::Instant::now().checked_add(timeout);
    let registration = WaitRegistration(Some(clear));
    let mut guard = idle.lock();
    loop {
        if register_and_observe_idle() {
            drop(registration);
            drop(guard);
            return true;
        }
        let timed_out = match deadline {
            Some(deadline) => idle.changed.wait_until(&mut guard, deadline).timed_out(),
            None => {
                idle.changed.wait(&mut guard);
                false
            }
        };
        if timed_out {
            let is_idle = register_and_observe_idle();
            drop(registration);
            drop(guard);
            return is_idle;
        }
    }
}

/// Default stripe count for scalable concurrency without false sharing or cache-line bouncing.
pub const DEFAULT_STRIPE_COUNT: usize = 32;

thread_local! {
    static THREAD_STRIPE: Cell<usize> = const { Cell::new(usize::MAX) };
}
static NEXT_STRIPE: AtomicUsize = AtomicUsize::new(0);

/// Returns the assigned stripe index in `[0, DEFAULT_STRIPE_COUNT)` for the calling thread.
///
/// Threads lazily receive a round-robin stripe assignment on first access, cached in TLS.
#[inline]
pub fn current_thread_stripe() -> usize {
    let current = THREAD_STRIPE.get();
    if current != usize::MAX {
        return current;
    }
    let assigned = NEXT_STRIPE.fetch_add(1, Ordering::Relaxed) & (DEFAULT_STRIPE_COUNT - 1);
    THREAD_STRIPE.set(assigned);
    assigned
}

/// A one-counter drain gate with lost-wakeup-safe waiting.
pub struct DrainGate {
    counter: SealableCounter,
    idle: IdleNotification,
    // Exclusive management authority. Never touched by admission or release.
    control: Mutex<()>,
}

impl DrainGate {
    /// Creates a gate that admits permits immediately.
    pub const fn new_open() -> Self {
        Self {
            counter: SealableCounter::new_open(),
            idle: IdleNotification::new(),
            control: Mutex::new(()),
        }
    }

    /// Creates a gate that refuses permits until it is reopened through [`DrainGate::control`].
    pub const fn new_sealed() -> Self {
        Self {
            counter: SealableCounter::new_sealed(),
            idle: IdleNotification::new(),
            control: Mutex::new(()),
        }
    }

    /// Acquires a permit, or returns [`Sealed`] if the gate is sealed.
    #[inline]
    pub fn try_enter(&self) -> Result<DrainPermit<'_>, Sealed> {
        self.counter.try_acquire()?;
        Ok(DrainPermit { gate: self })
    }

    /// Acquires a lifetime-erased permit for an owner-managed shutdown path.
    ///
    /// # Safety
    /// Keep this gate initialized at the same address through the final
    /// release and its notification tail. While a detached permit can access
    /// it, do not move the gate or create an exclusive reference covering it.
    /// Seal and drain this exact gate before reclaiming its owner.
    #[inline]
    pub unsafe fn try_enter_detached(&self) -> Result<DetachedDrainPermit, Sealed> {
        // SAFETY: forwards the caller's exact owner-lifetime contract.
        unsafe { DetachedDrainPermit::acquire(self) }
    }

    /// Claims this gate's unique administration authority.
    pub fn control(&self) -> GateControl<'_, GateUnknown> {
        GateControl::claim(self)
    }

    /// Nonblocking counterpart for polling lifecycle transitions.
    pub fn try_control(&self) -> Option<GateControl<'_, GateUnknown>> {
        GateControl::try_claim(self)
    }

    /// Acquires an owned permit from a process-lifetime (`'static`) gate.
    ///
    /// Returns [`Sealed`] if the gate is sealed.
    #[inline]
    pub fn try_enter_owned(&'static self) -> Result<OwnedDrainPermit, Sealed> {
        self.counter.try_acquire()?;
        Ok(OwnedDrainPermit { gate: self })
    }

    /// Acquires one count without retaining an RAII permit.
    ///
    /// Callers using this form must pair it with [`DrainGate::release`].
    #[inline]
    #[cfg(test)]
    fn try_acquire(&self) -> Result<(), Sealed> {
        self.counter.try_acquire()
    }

    /// Releases one active permit capability.
    ///
    /// [DG-1] Decrements outstanding active count.
    /// [DG-5] Fast-path succeeds only when no waiter is pending on final count.
    #[inline]
    fn release(&self) -> ReleaseOutcome {
        let counter = &self.counter;
        if let Some(outcome) = counter.try_release_without_notification() {
            // No gate access is allowed after this final-count CAS: an owner
            // may already observe zero and reclaim the gate.
            return outcome;
        }
        release_and_notify(&self.idle, || counter.release())
    }

    /// Releases a raw capability without borrowing the whole allocation
    /// across the final count/notification operation.
    ///
    /// # Safety
    /// The pointer must identify a live gate with one count owned by this
    /// caller. Its owner may reclaim only after sealing and waiting for idle.
    ///
    /// Guaranteed by Verus:
    /// [DG-5] / [SC-9] The fast-path rejects when `waiting && active == 1`, guaranteeing
    /// that the final count is held until the slow path acquires `idle.lock`.
    unsafe fn release_owned(gate: NonNull<Self>) -> ReleaseOutcome {
        let gate = gate.as_ptr();
        // SAFETY: the caller's active count retains every field until this
        // release publishes zero. Only interior-mutable fields are borrowed.
        let counter = unsafe { &(*gate).counter };
        if let Some(outcome) = counter.try_release_without_notification() {
            return outcome;
        }
        // SAFETY: the slow path still owns its last count. Do not create a
        // reference to DrainGate or IdleNotification spanning the unlock.
        let lock = unsafe { &(*gate).idle.lock };
        // SAFETY: the same live count retains the condition variable.
        let changed = unsafe { &(*gate).idle.changed };
        let idle = IdleNotificationRef { lock, changed };
        release_and_notify(&idle, || counter.release())
    }

    /// [DG-2] Once sealed, all subsequent admission attempts fail.
    #[inline]
    fn seal(&self) {
        self.counter.seal();
    }

    fn try_seal_if_idle(&self) -> bool {
        self.counter.try_seal_if_idle()
    }

    fn try_wait_until_idle(&self) -> bool {
        let Some(_guard) = self.idle.lock.try_lock() else {
            return false;
        };
        self.counter.active() == 0
    }

    /// Waits for an idle observation. Seal admission first when that
    /// observation must remain valid for reclamation or shutdown.
    fn wait_until_idle(&self, _claim: &MutexGuard<'_, ()>) {
        wait_for_idle(
            &self.idle,
            || self.counter.mark_waiting(),
            || self.counter.clear_waiting(),
        );
    }

    fn wait_until_idle_timeout(
        &self,
        _claim: &MutexGuard<'_, ()>,
        timeout: std::time::Duration,
    ) -> bool {
        wait_for_idle_timeout(
            &self.idle,
            timeout,
            || self.counter.mark_waiting() == 0,
            || self.counter.clear_waiting(),
        )
    }

    #[inline]
    fn reopen(&self) -> Result<(), ReopenError> {
        let _guard = self.idle.lock();
        self.counter.reopen()
    }

    #[inline]
    /// Returns the number of currently admitted permits.
    ///
    /// The value is a snapshot and may be stale by the time it is observed.
    pub fn active(&self) -> usize {
        self.counter.active()
    }

    #[inline]
    /// Returns whether the gate currently refuses new permits.
    pub fn is_sealed(&self) -> bool {
        self.counter.is_sealed()
    }
}

impl std::fmt::Debug for DrainGate {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("DrainGate")
            .field("sealed", &self.is_sealed())
            .field("active", &self.active())
            .finish()
    }
}

/// One active admission held in a [`DrainGate`].
#[must_use = "retain the permit until the admitted work completes"]
#[derive(Debug)]
pub struct DrainPermit<'a> {
    gate: &'a DrainGate,
}

impl DrainPermit<'_> {
    /// Releases the permit. Equivalent to dropping it.
    pub fn release(self) {
        drop(self);
    }
}

impl Drop for DrainPermit<'_> {
    fn drop(&mut self) {
        self.gate.release();
    }
}

/// An active admission whose gate has process lifetime.
#[must_use = "retain the permit until the admitted work completes"]
#[derive(Debug)]
pub struct OwnedDrainPermit {
    gate: &'static DrainGate,
}

impl OwnedDrainPermit {
    /// Releases the permit. Equivalent to dropping it.
    pub fn release(self) {
        drop(self);
    }
}

impl Drop for OwnedDrainPermit {
    fn drop(&mut self) {
        self.gate.release();
    }
}

/// A striped drain gate. Stripe selection remains a policy of the caller.
///
/// At least one stripe is required; zero-stripe constructors are rejected at
/// compile time, including when invoked outside a constant expression.
///
/// ```compile_fail
/// use quiescent::drain_gate::StripedDrainGate;
/// let _gate = StripedDrainGate::<0>::new_open();
/// ```
///
/// ```compile_fail
/// use quiescent::drain_gate::StripedDrainGate;
/// let _gate = StripedDrainGate::<0>::new_sealed();
/// ```
pub struct StripedDrainGate<const N: usize = DEFAULT_STRIPE_COUNT> {
    counters: [CachePadded<SealableCounter>; N],
    idle: IdleNotification,
    // Exclusive management authority. Never touched by admission or release.
    control: Mutex<()>,
}

impl<const N: usize> StripedDrainGate<N> {
    /// Creates a striped gate that admits permits immediately.
    pub const fn new_open() -> Self {
        const { assert!(N > 0, "a striped drain gate requires at least one stripe") };
        Self {
            counters: [const { CachePadded::new(SealableCounter::new_open()) }; N],
            idle: IdleNotification::new(),
            control: Mutex::new(()),
        }
    }

    /// Creates a striped gate that refuses permits until it is reopened through [`StripedDrainGate::control`].
    pub const fn new_sealed() -> Self {
        const { assert!(N > 0, "a striped drain gate requires at least one stripe") };
        Self {
            counters: [const { CachePadded::new(SealableCounter::new_sealed()) }; N],
            idle: IdleNotification::new(),
            control: Mutex::new(()),
        }
    }

    fn counter(&self, stripe: usize) -> &SealableCounter {
        self.counters
            .get(stripe)
            .expect("striped drain gate stripe index out of range")
    }

    #[inline]
    /// Acquires a permit on `stripe`, or returns [`Sealed`] if the gate is sealed.
    ///
    /// # Panics
    ///
    /// Panics if `stripe >= N`.
    pub fn try_enter(&self, stripe: usize) -> Result<StripedDrainPermit<'_, N>, Sealed> {
        self.counter(stripe).try_acquire()?;
        Ok(StripedDrainPermit { gate: self, stripe })
    }

    /// Acquires a stripe-bound permit for an owner-managed shutdown path.
    ///
    /// # Safety
    /// Keep this gate initialized at the same address through notification
    /// after the final release. Do not move the gate or create an exclusive
    /// reference covering it while a detached permit can access it. Seal
    /// and drain all stripes before reclaiming the owner.
    #[inline]
    pub unsafe fn try_enter_detached(
        &self,
        stripe: usize,
    ) -> Result<DetachedStripedDrainPermit<N>, Sealed> {
        // SAFETY: forwards the caller's exact owner-lifetime contract.
        unsafe { DetachedStripedDrainPermit::acquire(self, stripe) }
    }

    /// Claims exclusive management of the gate, blocking while another thread holds it.
    pub fn control(&self) -> StripedGateControl<'_, GateUnknown, N> {
        StripedGateControl::claim(self)
    }

    /// Claims exclusive management of the gate if no other thread holds it.
    pub fn try_control(&self) -> Option<StripedGateControl<'_, GateUnknown, N>> {
        StripedGateControl::try_claim(self)
    }

    #[inline]
    fn release(&self, stripe: usize) -> ReleaseOutcome {
        let counter = self.counter(stripe);
        if let Some(outcome) = counter.try_release_without_notification() {
            // Do not inspect another stripe or notification state after
            // releasing the last count that might keep this gate alive.
            return outcome;
        }
        // Any stripe becoming idle may be the last one. Notify under the
        // shared mutex; the waiter rechecks every stripe before returning.
        release_and_notify(&self.idle, || counter.release())
    }

    /// Raw-capability counterpart of [`Self::release`].
    ///
    /// # Safety
    /// The caller must own one count on `stripe` in this live gate. The owner
    /// may reclaim the gate only after sealing and waiting for all stripes.
    unsafe fn release_owned(gate: NonNull<Self>, stripe: usize) -> ReleaseOutcome {
        let gate = gate.as_ptr();
        // SAFETY: the active count retains the allocation. Deref projects
        // through CachePadded before release; no borrow of its padding is
        // passed to the notification tail.
        let counter: &SealableCounter = unsafe { &(*gate).counters[stripe] };
        if let Some(outcome) = counter.try_release_without_notification() {
            return outcome;
        }
        // SAFETY: the slow path retains its final count until locking.
        let lock = unsafe { &(*gate).idle.lock };
        // SAFETY: the same live count retains the condition variable.
        let changed = unsafe { &(*gate).idle.changed };
        let idle = IdleNotificationRef { lock, changed };
        release_and_notify(&idle, || counter.release())
    }

    fn seal(&self) {
        // Serialize whole-gate administrative changes with reopen. Otherwise
        // a concurrent seal could reseal an early stripe during partial reopen.
        let guard = self.idle.lock();
        self.seal_locked(&guard);
    }

    fn seal_locked(&self, _notification: &MutexGuard<'_, ()>) {
        protocol::seal_all_stripes!(index; self.counters.len(), self.counters[index].seal(););
    }

    /// Seals every stripe only if each is idle, without waiting for readers.
    /// The caller must serialize this operation with other seal/reopen calls.
    /// On failure, stripes sealed by this attempt are reopened before return.
    fn try_seal_if_idle(&self) -> bool {
        if self.counters.iter().any(|counter| counter.active() != 0) {
            return false;
        }
        protocol::seal_stripes!(index, rollback;
            N, self.counters[index].try_seal_if_idle(),
            self.counters[rollback].undo_idle_seal()
                .unwrap_or_else(|_| crate::invariant::fail_stop());
            []; []
        )
    }

    /// Waits until every stripe is observed idle. Seal all stripes first when
    /// an owner needs a stable grace period rather than an open-gate snapshot.
    fn try_wait_until_idle(&self) -> bool {
        let Some(_guard) = self.idle.lock.try_lock() else {
            return false;
        };
        // Synchronize with the final release's notification tail, not only
        // its zero count. A successful check is stable after admission seals.
        self.observe_stripes_idle(&_guard)
    }

    /// Waits until every stripe is observed idle. Seal all stripes first when
    /// an owner needs a stable grace period rather than an open-gate snapshot.
    fn wait_until_idle(&self, _claim: &MutexGuard<'_, ()>) {
        wait_for_idle(
            &self.idle,
            || usize::from(!self.register_stripes_and_observe_idle()),
            || {
                self.counters
                    .iter()
                    .for_each(|counter| counter.clear_waiting())
            },
        );
    }

    fn wait_until_idle_timeout(
        &self,
        _claim: &MutexGuard<'_, ()>,
        timeout: std::time::Duration,
    ) -> bool {
        wait_for_idle_timeout(
            &self.idle,
            timeout,
            || self.register_stripes_and_observe_idle(),
            || {
                self.counters
                    .iter()
                    .for_each(|counter| counter.clear_waiting())
            },
        )
    }

    // Load-only poll: a failed call does not register future notification.
    // The caller must also exclude admission and reopen to certify drainage.
    fn observe_stripes_idle(&self, _notification: &MutexGuard<'_, ()>) -> bool {
        self.counters.iter().all(|counter| counter.active() == 0)
    }

    fn register_stripes_and_observe_idle(&self) -> bool {
        protocol::observe_stripes!(index, idle;
            N, self.counters[index].mark_waiting();
        )
    }

    fn reopen(&self) -> Result<(), ReopenError> {
        let guard = self.idle.lock();
        self.reopen_locked(&guard)
    }

    fn reopen_locked(&self, _notification: &MutexGuard<'_, ()>) -> Result<(), ReopenError> {
        if self
            .counters
            .iter()
            .any(|counter| !counter.is_sealed() || counter.active() != 0)
        {
            return Err(ReopenError);
        }
        let opened = protocol::reopen_stripes!(index;
            self.counters.len(), self.counters[index].reopen().is_ok();
        );
        if opened == self.counters.len() {
            Ok(())
        } else {
            Err(ReopenError)
        }
    }

    #[inline]
    /// Returns the number of currently admitted permits across all stripes.
    ///
    /// The value is a snapshot and may be stale by the time it is observed.
    pub fn active(&self) -> usize {
        self.counters.iter().fold(0, |active, counter| {
            active
                .checked_add(counter.active())
                .unwrap_or_else(|| crate::invariant::fail_stop())
        })
    }

    /// Writer-side observation only. A nonzero count may belong to any
    /// thread assigned this stripe; it is not proof of thread ownership.
    pub(crate) fn stripe_active(&self, stripe: usize) -> usize {
        self.counter(stripe).active()
    }

    #[inline]
    /// Returns whether every stripe currently refuses new permits.
    pub fn is_sealed(&self) -> bool {
        self.counters.iter().all(|counter| counter.is_sealed())
    }
}

impl<const N: usize> StripedDrainGate<N> {
    #[inline]
    /// Acquires a permit on `stripe` that borrows a `'static` gate and can be moved freely.
    ///
    /// # Panics
    ///
    /// Panics if `stripe >= N`.
    pub fn try_enter_owned(
        &'static self,
        stripe: usize,
    ) -> Result<StripedOwnedDrainPermit<N>, Sealed> {
        self.counter(stripe).try_acquire()?;
        Ok(StripedOwnedDrainPermit { gate: self, stripe })
    }

    /// Attempts to enter using the calling thread's assigned stripe (modulo `N`).
    #[inline]
    pub fn try_enter_current(&self) -> Result<StripedDrainPermit<'_, N>, Sealed> {
        self.try_enter(current_thread_stripe() % N)
    }

    /// Attempts to enter and acquire an owned permit using the calling thread's
    /// assigned stripe (modulo `N`).
    #[inline]
    pub fn try_enter_owned_current(&'static self) -> Result<StripedOwnedDrainPermit<N>, Sealed> {
        self.try_enter_owned(current_thread_stripe() % N)
    }
}

impl<const N: usize> std::fmt::Debug for StripedDrainGate<N> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("StripedDrainGate")
            .field("stripes", &N)
            .field("sealed", &self.is_sealed())
            .field("active", &self.active())
            .finish()
    }
}

/// One active admission held in a [`StripedDrainGate`].
#[must_use = "retain the permit until the admitted work completes"]
#[derive(Debug)]
pub struct StripedDrainPermit<'a, const N: usize = DEFAULT_STRIPE_COUNT> {
    gate: &'a StripedDrainGate<N>,
    stripe: usize,
}

impl<const N: usize> StripedDrainPermit<'_, N> {
    /// Transfers the existing count without crossing admission again.
    ///
    /// # Safety
    /// The gate must stay alive at the same address and be accessed through
    /// shared references or shared-derived pointers until the detached
    /// permit completes release, including the notification tail.
    pub(crate) unsafe fn detach(self) -> DetachedStripedDrainPermit<N> {
        let permit = std::mem::ManuallyDrop::new(self);
        DetachedStripedDrainPermit::from_admitted(NonNull::from(permit.gate), permit.stripe)
    }

    /// Releases the permit. Equivalent to dropping it.
    pub fn release(self) {
        drop(self);
    }
}

impl<const N: usize> Drop for StripedDrainPermit<'_, N> {
    fn drop(&mut self) {
        self.gate.release(self.stripe);
    }
}

/// An owned active admission held in a [`StripedDrainGate`].
#[must_use = "retain the permit until the admitted work completes"]
#[derive(Debug)]
pub struct StripedOwnedDrainPermit<const N: usize = DEFAULT_STRIPE_COUNT> {
    gate: &'static StripedDrainGate<N>,
    stripe: usize,
}

impl<const N: usize> StripedOwnedDrainPermit<N> {
    /// Releases the permit. Equivalent to dropping it.
    pub fn release(self) {
        drop(self);
    }
}

impl<const N: usize> Drop for StripedOwnedDrainPermit<N> {
    fn drop(&mut self) {
        self.gate.release(self.stripe);
    }
}

/// Kernel adapter for permanent closure. It deliberately exposes no reopen or
/// reusable management claim, so repeated terminal observations never expire.
pub(crate) struct TerminalDrainGate {
    gate: DrainGate,
}

impl TerminalDrainGate {
    pub(crate) const fn new() -> Self {
        Self {
            gate: DrainGate::new_open(),
        }
    }
    #[inline]
    pub(crate) fn is_sealed(&self) -> bool {
        self.gate.is_sealed()
    }
    #[inline]
    pub(crate) fn active(&self) -> usize {
        self.gate.active()
    }
    pub(crate) fn seal(&self) {
        self.gate.seal();
    }
    #[inline]
    pub(crate) fn try_enter(&self) -> Result<DrainPermit<'_>, Sealed> {
        self.gate.try_enter()
    }
    #[inline]
    pub(crate) fn try_enter_owned(&'static self) -> Result<OwnedDrainPermit, Sealed> {
        self.gate.try_enter_owned()
    }
    #[inline]
    pub(crate) unsafe fn try_enter_detached(&self) -> Result<DetachedDrainPermit, Sealed> {
        // SAFETY: the adapter is retained by the caller's owner contract.
        unsafe { self.gate.try_enter_detached() }
    }
    pub(crate) fn wait(&self) {
        let _drained = self.gate.control().seal().wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::time::Duration;

    #[test]
    fn idle_snapshot_deregisters_the_last_release_notification() {
        let gate = DrainGate::new_open();
        drop(gate.control().wait_idle());
        gate.counter.try_acquire().unwrap();
        assert_eq!(
            gate.counter.try_release_without_notification(),
            Some(ReleaseOutcome::BecameIdle)
        );

        let gate = StripedDrainGate::<4>::new_open();
        drop(gate.control().wait_idle());
        for counter in &gate.counters {
            counter.try_acquire().unwrap();
            assert_eq!(
                counter.try_release_without_notification(),
                Some(ReleaseOutcome::BecameIdle)
            );
        }
    }

    #[test]
    fn failed_drain_poll_does_not_register_notification() {
        let gate = DrainGate::new_open();
        gate.try_acquire().unwrap();
        drop(gate.control().seal());
        assert!(gate.control().try_drained().is_err());
        assert_eq!(
            gate.counter.try_release_without_notification(),
            Some(ReleaseOutcome::BecameIdle)
        );
        assert!(gate.control().try_drained().is_ok());

        let gate = StripedDrainGate::<2>::new_open();
        gate.counters[1].try_acquire().unwrap();
        drop(gate.control().seal());
        assert!(gate.control().try_drained().is_err());
        assert!(gate.control().try_prepare_reopen().is_none());
        assert_eq!(
            gate.counters[1].try_release_without_notification(),
            Some(ReleaseOutcome::BecameIdle)
        );
        assert!(gate.control().try_drained().is_ok());
    }

    #[test]
    fn abandoning_registered_wait_clears_notification() {
        let gate = DrainGate::new_open();
        let _claim = gate.control();
        gate.try_acquire().unwrap();
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            wait_for_idle(
                &gate.idle,
                || {
                    assert_eq!(gate.counter.mark_waiting(), 1);
                    panic!("abandon wait after registering");
                },
                || gate.counter.clear_waiting(),
            );
        }));
        assert!(outcome.is_err());
        assert_eq!(
            gate.counter.try_release_without_notification(),
            Some(ReleaseOutcome::BecameIdle)
        );
    }

    #[test]
    fn miri_management_claim_is_exclusive_and_reopen_requires_drained_admission() {
        let gate = DrainGate::new_open();
        let control = gate.control();
        assert!(gate.try_control().is_none());
        let control = control
            .try_drained()
            .expect_err("open admission has no stable drain proof");
        let permit = gate.try_enter().unwrap();
        let sealed = control.seal();
        assert!(gate.try_enter().is_err());
        drop(permit);
        let opened = sealed.wait().reopen();
        assert!(gate.try_control().is_none());
        assert!(gate.try_enter().is_ok());
        drop(opened);
        assert!(gate.try_control().is_some());
    }

    #[test]
    fn miri_abandoned_striped_management_leaves_admission_sealed() {
        let gate = StripedDrainGate::<2>::new_open();
        let control = gate.control().seal();
        drop(control);
        assert!(gate.try_enter(0).is_err());
        assert!(gate.try_enter(1).is_err());
        let drained = gate
            .control()
            .wait_if_sealed()
            .expect("sealed gate can be drained");
        // The reusable proof keeps the unique management claim, so no second
        // controller can reopen or invalidate it while it remains live.
        assert!(gate.try_control().is_none());
        drop(drained.reopen());
        assert!(gate.try_enter(0).is_ok());
    }

    #[test]
    fn drain_gate_waits_for_the_last_permit() {
        use std::sync::mpsc;
        let gate = Arc::new(DrainGate::new_open());
        let permit = gate.try_enter().unwrap();
        gate.seal();
        let (entered_tx, entered_rx) = mpsc::channel();
        let (done_tx, done_rx) = mpsc::channel();
        *gate.idle.before_wait.lock() = Some(entered_tx);
        let waiting = Arc::clone(&gate);
        let waiter = std::thread::spawn(move || {
            // Keep the public wrapper's counter observation in the tested
            // path; the native condvar reports entry while holding its lock.
            let _drained = waiting.control().seal().wait();
            done_tx.send(()).unwrap();
        });
        let entered = entered_rx.recv_timeout(Duration::from_secs(10)).is_ok();
        // The witness precedes Condvar::wait. Acquiring this lock afterwards
        // confirms the waiter atomically released it to park.
        drop(gate.idle.lock());
        let premature = done_rx.try_recv().is_ok();
        drop(permit);
        let completed = done_rx.recv_timeout(Duration::from_secs(10)).is_ok();
        if !completed {
            gate.idle.notify_all();
        }
        waiter.join().unwrap();
        assert!(entered, "waiter must enter the production parking branch");
        assert!(!premature, "a live permit must keep the waiter blocked");
        assert!(completed, "final release must wake the waiter");
    }

    #[test]
    fn striped_gate_reopens_only_after_all_stripes_drain() {
        let gate = StripedDrainGate::<2>::new_sealed();
        assert!(gate.try_enter(0).is_err());
        gate.reopen().unwrap();
        let first = gate.try_enter(0).unwrap();
        let second = gate.try_enter(1).unwrap();
        assert_eq!(gate.active(), 2);
        gate.seal();
        assert!(gate.reopen().is_err());
        drop(first);
        drop(second);
        drop(gate.control().seal().wait());
        gate.reopen().unwrap();
        assert_eq!(gate.active(), 0);
    }

    #[test]
    fn miri_idle_seal_rolls_back_partial_progress_without_waiting() {
        let gate = StripedDrainGate::<3>::new_open();
        let permit = gate.try_enter(1).unwrap();

        assert!(!gate.try_seal_if_idle());
        assert!(gate.counters.iter().all(|counter| !counter.is_sealed()));
        let first = gate.try_enter(0).expect("rolled-back stripe is open");
        let last = gate.try_enter(2).expect("unvisited stripe stays open");
        drop((first, last, permit));

        assert!(gate.try_seal_if_idle());
        assert!(gate.is_sealed());
        assert_eq!(gate.active(), 0);
        assert!(gate.try_enter(0).is_err());
        gate.reopen().unwrap();
        assert!(gate.try_enter(0).is_ok());
    }

    #[test]
    fn miri_wait_does_not_return_before_final_release_finishes_using_the_gate() {
        use std::sync::atomic::{AtomicBool, Ordering};
        use std::sync::mpsc;

        let gate = Arc::new(DrainGate::new_open());
        gate.try_acquire().unwrap();
        gate.seal();
        let (zero_tx, zero_rx) = mpsc::channel();
        let (finish_tx, finish_rx) = mpsc::channel();
        let (drained_tx, drained_rx) = mpsc::channel();
        let released = Arc::new(AtomicBool::new(false));
        let releasing_gate = Arc::clone(&gate);
        let releasing_done = Arc::clone(&released);
        let releaser = std::thread::spawn(move || {
            // Exercise the production slow-release protocol with a hook after
            // zero is published, while the notification mutex is still held.
            release_and_notify(&releasing_gate.idle, || {
                let outcome = releasing_gate.counter.release();
                zero_tx.send(()).unwrap();
                finish_rx.recv().unwrap();
                releasing_done.store(true, Ordering::Release);
                outcome
            });
        });
        zero_rx.recv().unwrap();
        let waiting_gate = Arc::clone(&gate);
        let waiter = std::thread::spawn(move || {
            let _drained = waiting_gate.control().seal().wait();
            assert!(released.load(Ordering::Acquire));
            drained_tx.send(()).unwrap();
        });
        assert!(drained_rx.recv_timeout(Duration::from_millis(10)).is_err());
        finish_tx.send(()).unwrap();
        drained_rx.recv_timeout(Duration::from_secs(1)).unwrap();
        releaser.join().unwrap();
        waiter.join().unwrap();
    }

    #[test]
    fn control_timeouts_try_wait_and_custom_stripe_current() {
        let gate = DrainGate::new_open();
        let permit = gate.try_enter().unwrap();
        let control = gate.control();
        let (control, idle) = control.wait_idle_timeout(Duration::from_millis(1));
        assert!(!idle);
        let control = control.try_seal_if_idle().unwrap_err();
        let sealed = control.seal();
        let sealed = sealed.try_wait().unwrap_err();
        let sealed = sealed.wait_timeout(Duration::from_millis(1)).unwrap_err();
        permit.release();
        let drained = sealed.wait_timeout(Duration::MAX).unwrap();
        let _open = drained.reopen();

        let striped = StripedDrainGate::<3>::new_open();
        let permit = striped.try_enter_current().unwrap();
        let sealed = striped.control().seal();
        let sealed = sealed.wait_timeout(Duration::from_millis(1)).unwrap_err();
        permit.release();
        let drained = sealed.wait_timeout(Duration::MAX).unwrap();
        let _open = drained.reopen();
    }
}

#[cfg(all(test, not(all(target_os = "windows", target_arch = "x86"))))]
mod loom_tests {
    use super::{IdleWait, ReleaseOutcome, protocol_expr, release_and_notify, wait_for_idle};
    use crate::sealable_counter::loom_support::Counter;
    use loom::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use loom::sync::{Arc, Condvar, Mutex, MutexGuard};
    use loom::thread;

    struct ModelNotification {
        lock: Mutex<()>,
        changed: Condvar,
        reclaimed: AtomicBool,
    }

    impl IdleWait for ModelNotification {
        type Guard<'a> = MutexGuard<'a, ()>;

        fn lock(&self) -> Self::Guard<'_> {
            self.lock.lock().unwrap()
        }

        fn wait<'a>(&'a self, guard: Self::Guard<'a>) -> Self::Guard<'a> {
            self.changed.wait(guard).unwrap()
        }

        fn notify_all(&self) {
            assert!(
                !self.reclaimed.load(Ordering::Acquire),
                "release accessed the gate after drain allowed reclamation"
            );
            self.changed.notify_all();
        }
    }

    struct ModelGate<const N: usize> {
        counters: [Counter; N],
        idle: ModelNotification,
        control: Mutex<()>,
    }

    impl<const N: usize> ModelGate<N> {
        fn new() -> Self {
            Self {
                counters: std::array::from_fn(|_| Counter::new()),
                idle: ModelNotification {
                    lock: Mutex::new(()),
                    changed: Condvar::new(),
                    reclaimed: AtomicBool::new(false),
                },
                control: Mutex::new(()),
            }
        }

        fn acquire(&self, stripe: usize) {
            self.counters[stripe].try_acquire().unwrap();
        }

        fn release(&self, stripe: usize) -> ReleaseOutcome {
            let counter = &self.counters[stripe];
            if let Some(outcome) = counter.try_release_without_notification() {
                return outcome;
            }
            release_and_notify(&self.idle, || counter.release())
        }

        fn wait(&self) {
            let _claim = self.control.lock().unwrap();
            wait_for_idle(
                &self.idle,
                || {
                    let idle = super::protocol::observe_stripes!(index, idle;
                        N, self.counters[index].mark_waiting();
                    );
                    usize::from(!idle)
                },
                || self.counters.iter().for_each(Counter::clear_waiting),
            );
        }

        fn seal(&self) {
            let _claim = self.control.lock().unwrap();
            let _guard = self.idle.lock();
            super::protocol::seal_all_stripes!(index; N, self.counters[index].seal(););
        }

        fn reopen(&self) {
            let _claim = self.control.lock().unwrap();
            let _guard = self.idle.lock();
            let opened = super::protocol::reopen_stripes!(index;
                N, self.counters[index].reopen().is_ok();
            );
            assert_eq!(opened, N);
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn loom_striped_seal_racing_reopen_does_not_leave_partial_admission() {
        loom::model(|| {
            let gate = Arc::new(ModelGate::<2>::new());
            gate.seal();
            let sealing = Arc::clone(&gate);
            let seal = thread::spawn(move || sealing.seal());
            let reopening = Arc::clone(&gate);
            let reopen = thread::spawn(move || reopening.reopen());
            seal.join().unwrap();
            reopen.join().unwrap();
            assert_eq!(gate.counters[0].is_sealed(), gate.counters[1].is_sealed());
        });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn loom_waiter_racing_final_release_cannot_miss_notification_or_release_tail() {
        for sealed in [false, true] {
            loom::model(move || {
                let gate = Arc::new(ModelGate::<1>::new());
                gate.acquire(0);
                if sealed {
                    gate.seal();
                }
                let value = Arc::new(AtomicUsize::new(0));
                let releasing_gate = Arc::clone(&gate);
                let releasing_value = Arc::clone(&value);
                let releaser = thread::spawn(move || {
                    releasing_value.store(7, Ordering::Relaxed);
                    releasing_gate.release(0);
                });

                gate.wait();
                assert_eq!(value.load(Ordering::Relaxed), 7);
                gate.idle.reclaimed.store(true, Ordering::Release);
                releaser.join().unwrap();
            });
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn loom_striped_wait_observes_every_release_and_eventually_finishes() {
        let mut model = loom::model::Builder::new();
        // Bound this larger three-thread/two-counter model to two preemptions.
        // The one-counter release/registration model above is exhaustive.
        model.preemption_bound = Some(2);
        model.check(|| {
            let gate = Arc::new(ModelGate::<2>::new());
            let values = Arc::new([AtomicUsize::new(0), AtomicUsize::new(0)]);
            gate.acquire(0);
            gate.acquire(1);
            gate.seal();
            let mut releases = Vec::new();
            for stripe in 0..2 {
                let releasing_gate = Arc::clone(&gate);
                let releasing_values = Arc::clone(&values);
                releases.push(thread::spawn(move || {
                    releasing_values[stripe].store(stripe + 1, Ordering::Relaxed);
                    releasing_gate.release(stripe);
                }));
            }

            gate.wait();
            assert_eq!(values[0].load(Ordering::Relaxed), 1);
            assert_eq!(values[1].load(Ordering::Relaxed), 2);
            gate.idle.reclaimed.store(true, Ordering::Release);
            for release in releases {
                release.join().unwrap();
            }
        });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn loom_wait_claim_serializes_drain_and_reopen() {
        let mut model = loom::model::Builder::new();
        model.preemption_bound = Some(2);
        model.check(|| {
            let gate = Arc::new(ModelGate::<1>::new());
            gate.acquire(0);
            gate.seal();

            let first_gate = Arc::clone(&gate);
            let first = thread::spawn(move || {
                first_gate.wait();
                first_gate.reopen();
                first_gate.acquire(0);
                first_gate.release(0);
            });
            let second_gate = Arc::clone(&gate);
            let second = thread::spawn(move || second_gate.wait());

            gate.release(0);
            first.join().unwrap();
            second.join().unwrap();
        });
    }
}
