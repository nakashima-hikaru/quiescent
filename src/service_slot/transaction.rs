//! Consuming service transitions. Constructors stay in this module so a caller
//! cannot pair a foreign owner or drain gate with a reclamation capability.
use super::*;
use crate::rollback::{Rollback, RollbackGuard};
use crate::sync::MutexGuard;
mod reclamation;
pub(super) use reclamation::{
    DrainedReplacement, PublishedServiceOwner, QuarantinedServiceOwner, QuiescedTxn, SealingTxn,
};

struct Initialization<'slot, C, R, E: Clone> {
    slot: &'slot GenerationServiceSlot<C, R, E>,
}

impl<C, R, E: Clone> Initialization<'_, C, R, E> {
    fn record_fault(self, fault: ServiceFault<E>) {
        let fault = Arc::new(fault);
        let mut state = self.slot.state.lock();
        // The unique initialization owner is the only operation allowed to
        // leave Initializing. Arm/disarm reject it and readers/sealers wait;
        // unlocked callbacks cannot acquire a competing transition owner.
        *state = GenerationServiceState::InitFaulted { fault };
        self.slot.changed.notify_all();
    }
}

impl<C, R, E: Clone> Rollback for Initialization<'_, C, R, E> {
    fn rollback(self) {
        self.record_fault(ServiceFault::Panicked);
    }
}

#[must_use = "initialization must commit or retain a fault"]
pub(super) struct InitializingTxn<'slot, C, R, E: Clone> {
    recovery: RollbackGuard<Initialization<'slot, C, R, E>>,
}

impl<'slot, C, R, E: Clone> InitializingTxn<'slot, C, R, E> {
    pub(super) fn commit(
        self,
        runtime: Box<R>,
        on_initialized: impl FnOnce(&R),
    ) -> GenerationServiceRead<'slot, R> {
        // [SS-1]: raw allocation ownership survives subsequent owner moves.
        let runtime = PublishedOwner::from_box(runtime);
        // Still unpublished: callback panic destroys only the local candidate
        // and the guard retains InitFaulted, outside the lifecycle lock [SS-5].
        on_initialized(runtime.as_ref());
        let pointer = NonNull::from(runtime.as_ref());
        let slot = self.recovery.get().slot;
        let mut state = slot.state.lock();
        // Consuming this transaction transfers its sole initialization claim.
        // Reacquiring the mutex synchronizes publication; it does not reacquire
        // or reconstruct a phase permission from the shared enum.
        *state = GenerationServiceState::Ready {
            runtime: PublishedServiceOwner::publish(runtime),
        };
        slot.published.store(pointer.as_ptr(), Ordering::Release);
        drop(
            slot.readers
                .control()
                .wait_if_sealed()
                .unwrap_or_else(|_| crate::invariant::fail_stop())
                .reopen(),
        );
        // Publish and reserve the initializer's first permit under one lock.
        let permit = slot
            .readers
            .try_enter_current()
            .unwrap_or_else(|_| crate::invariant::fail_stop());
        self.recovery.complete();
        slot.changed.notify_all();
        drop(state);
        GenerationServiceRead { pointer, permit }
    }

    pub(super) fn fail(self, error: E) -> ServiceSlotError<E> {
        // Error cloning can panic; the same guard then records Panicked.
        let fault = ServiceFault::Error(error.clone());
        self.recovery.complete().record_fault(fault);
        ServiceSlotError::Fault(ServiceFault::Error(error))
    }
}

struct Transition<'slot, R> {
    // Unlock before dropping an unpublished candidate in a following field.
    owners: MutexGuard<'slot, ReplaceableOwners<R>>,
    slot: &'slot ReplaceableServiceSlot<R>,
    previous: Option<PreviousLane<R>>,
    target: usize,
    recovery: TransitionRecovery,
}

// The canonical current lane owns its allocation alongside its index. The
// atomic active index is only the read-side projection, never an owner lookup
// key. Abandoned retirements retain their allocations until exclusive Drop.
pub(super) struct ReplaceableOwners<R> {
    current: Option<PreviousLane<R>>,
    retained: [Option<PublishedServiceOwner<R>>; 2],
}

impl<R> ReplaceableOwners<R> {
    pub(super) const fn new() -> Self {
        Self {
            current: None,
            retained: [None, None],
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.current.is_none() && self.retained.iter().all(Option::is_none)
    }
}

enum TransitionRecovery {
    RestorePublication,
    RetainWithdrawal,
}

// Withdrawal transfers the exact allocation into the transition. Reader
// pointers stay published until drain; no later stage has to fetch an owner
// from an independently selected lane.
struct PreviousLane<R> {
    index: usize,
    owner: PublishedServiceOwner<R>,
}

impl<'slot, R> Transition<'slot, R> {
    fn new(slot: &'slot ReplaceableServiceSlot<R>) -> Self {
        let mut owners = slot.transition.lock();
        let previous = owners.current.take();
        let target = previous.as_ref().map_or(0, |previous| 1 - previous.index);
        Self {
            owners,
            slot,
            previous,
            target,
            recovery: TransitionRecovery::RestorePublication,
        }
    }
}

impl<R> Drop for Transition<'_, R> {
    fn drop(&mut self) {
        if let Some(previous) = self.previous.take() {
            match self.recovery {
                TransitionRecovery::RestorePublication => self.owners.current = Some(previous),
                TransitionRecovery::RetainWithdrawal => {
                    self.owners.retained[previous.index] = Some(previous.owner);
                }
            }
        }
    }
}

#[must_use]
pub(super) struct ReplacementTxn<'slot, R> {
    transition: Transition<'slot, R>,
    candidate: Box<R>,
}
#[must_use]
pub(super) struct PreparedReplacement<'slot, R> {
    transition: Transition<'slot, R>,
    candidate: Box<R>,
}
#[must_use]
pub(super) struct RetiringReplacement<'slot, R> {
    transition: Transition<'slot, R>,
}
#[must_use]
struct ClosingTxn<'slot, R> {
    transition: Transition<'slot, R>,
}

impl<'slot, R> ReplacementTxn<'slot, R> {
    fn new(slot: &'slot ReplaceableServiceSlot<R>, candidate: Box<R>) -> Self {
        Self {
            transition: Transition::new(slot),
            candidate,
        }
    }
    pub(super) fn prepare<E>(
        self,
        precommit: impl FnOnce(Option<&R>) -> Result<(), E>,
    ) -> Result<PreparedReplacement<'slot, R>, E> {
        let lane = &self.transition.slot.lanes[self.transition.target];
        if !lane.readers.is_sealed()
            || lane.readers.active() != 0
            || !lane.published.load(Ordering::Acquire).is_null()
            || self.transition.owners.retained[self.transition.target].is_some()
        {
            crate::invariant::fail_stop();
        }
        let old = self
            .transition
            .previous
            .as_ref()
            .map(|previous| previous.owner.as_ref());
        precommit(old)?;
        Ok(PreparedReplacement {
            transition: self.transition,
            candidate: self.candidate,
        })
    }
}
impl<'slot, R> PreparedReplacement<'slot, R> {
    pub(super) fn publish(self) -> RetiringReplacement<'slot, R> {
        let Self {
            mut transition,
            candidate,
        } = self;
        let lane = &transition.slot.lanes[transition.target];
        let owner = PublishedServiceOwner::publish(PublishedOwner::from_box(candidate));
        let pointer = owner.as_ptr();
        transition.recovery = TransitionRecovery::RetainWithdrawal;
        transition.owners.current = Some(PreviousLane {
            index: transition.target,
            owner,
        });
        lane.published.store(pointer, Ordering::Release);
        drop(
            lane.readers
                .control()
                .wait_if_sealed()
                .unwrap_or_else(|_| crate::invariant::fail_stop())
                .reopen(),
        );
        // This uninterrupted sequence has no user callbacks or fallible steps.
        transition
            .slot
            .active
            .store(transition.target as u8, Ordering::Release);
        if let Some(previous) = &transition.previous {
            drop(
                transition.slot.lanes[previous.index]
                    .readers
                    .control()
                    .seal(),
            );
        }
        RetiringReplacement { transition }
    }
}
impl<'slot, R> ClosingTxn<'slot, R> {
    fn new(slot: &'slot ReplaceableServiceSlot<R>) -> Self {
        Self {
            transition: Transition::new(slot),
        }
    }
    fn withdraw(mut self) -> RetiringReplacement<'slot, R> {
        self.transition.recovery = TransitionRecovery::RetainWithdrawal;
        self.transition
            .slot
            .active
            .store(NO_ACTIVE_LANE, Ordering::Release);
        if let Some(previous) = &self.transition.previous {
            drop(
                self.transition.slot.lanes[previous.index]
                    .readers
                    .control()
                    .seal(),
            );
        }
        RetiringReplacement {
            transition: self.transition,
        }
    }
}
impl<C, R, E: Clone> GenerationServiceSlot<C, R, E> {
    #[cold]
    pub(super) fn read_slow(
        &self,
        initialize: impl FnOnce(C) -> Result<Box<R>, E>,
        on_initialized: impl FnOnce(&R),
    ) -> Result<GenerationServiceRead<'_, R>, ServiceSlotError<E>> {
        let mut state = self.state.lock();

        loop {
            match std::mem::replace(&mut *state, GenerationServiceState::Closed) {
                ready @ GenerationServiceState::Ready { .. } => {
                    *state = ready;
                    drop(state);
                    if let Some(read) = self.read_if_ready() {
                        return Ok(read);
                    }
                    state = self.state.lock();
                }
                GenerationServiceState::InitFaulted { fault } => {
                    let observed = Arc::clone(&fault);
                    *state = GenerationServiceState::InitFaulted { fault };
                    drop(state);
                    return Err(ServiceSlotError::Fault(observed.as_ref().clone()));
                }
                GenerationServiceState::TeardownFaulted { fault, runtime } => {
                    let observed = Arc::clone(&fault);
                    *state = GenerationServiceState::TeardownFaulted { fault, runtime };
                    drop(state);
                    return Err(ServiceSlotError::Fault(observed.as_ref().clone()));
                }
                waiting @ (GenerationServiceState::Initializing
                | GenerationServiceState::Sealing) => {
                    *state = waiting;
                    #[cfg(test)]
                    if let Some(observed) = self.before_read_wait.lock().take() {
                        observed.send(()).unwrap();
                    }
                    self.changed.wait(&mut state);
                }
                GenerationServiceState::Cold { config } => {
                    *state = GenerationServiceState::Initializing;
                    drop(state);

                    let transaction = InitializingTxn {
                        recovery: RollbackGuard::new(Initialization { slot: self }),
                    };
                    let candidate = initialize(config);

                    match candidate {
                        Ok(runtime) => {
                            return Ok(transaction.commit(runtime, on_initialized));
                        }
                        Err(error) => return Err(transaction.fail(error)),
                    }
                }
                GenerationServiceState::Closed => return Err(ServiceSlotError::Closed),
            }
        }
    }

    /// Withdraws publication, waits for all readers to drain, and returns the
    /// built service if one existed.
    pub fn seal(&self) -> Result<Option<Box<R>>, ServiceSlotError<E>> {
        let (service, ()) = self.seal_with(|| (), |_| Ok(()))?.into_parts();
        Ok(service)
    }

    /// Withdraws publication, drains every non-owning reader, runs `shutdown`
    /// (or `empty` if no service was built), and transfers the unique service
    /// owner to the returned [`ServiceSeal`].
    ///
    /// If `shutdown` returns an error or panics, the drained service is
    /// quarantined inside the slot and will be leaked rather than dropped when
    /// the slot is eventually destroyed.
    pub fn seal_with<S>(
        &self,
        empty: impl FnOnce() -> S,
        shutdown: impl FnOnce(&R) -> Result<S, E>,
    ) -> Result<ServiceSeal<R, S>, ServiceSlotError<E>> {
        match self.begin_seal()? {
            Some(transaction) => transaction.wait().finish(shutdown),
            None => Ok(ServiceSeal::Empty(empty())),
        }
    }
}

impl<R> ReplaceableServiceSlot<R> {
    /// Replaces the currently active service with `candidate`, waits for all
    /// readers of the previous service to drain, and returns the retired
    /// service if one was active.
    pub fn replace(&self, candidate: R) -> Option<RetiredService<R>> {
        match self.replace_with(Box::new(candidate), |_| {
            Ok::<(), std::convert::Infallible>(())
        }) {
            Ok(retired) => retired,
        }
    }

    /// Replaces the currently active service with `candidate` after running
    /// `precommit` validation.
    ///
    /// The `precommit` closure runs before candidate installation into the
    /// inactive lane, passing a shared reference to the currently active
    /// service (if any). If `precommit` returns an error or panics, the
    /// inactive lane is untouched and the active lane continues uninterrupted.
    ///
    /// Once `precommit` succeeds, the candidate is installed, the inactive lane
    /// is reopened, and the active lane atomically switches to the new lane.
    /// The previous lane is sealed, drained, unlinked, and returned as
    /// [`RetiredService`].
    pub fn replace_with<E>(
        &self,
        candidate: Box<R>,
        precommit: impl FnOnce(Option<&R>) -> Result<(), E>,
    ) -> Result<Option<RetiredService<R>>, E> {
        self.replace_with_guard(candidate, precommit)
    }

    /// Replaces the service while retaining a caller-supplied guard only
    /// through validation and publication, never through reader drain.
    ///
    /// `precommit` acquires and returns the guard after the slot's transition
    /// lock is acquired. Its error and panic behavior matches [`Self::replace_with`].
    /// The guard may serialize publication with external observations, but
    /// must not borrow the retiring service. Readers may acquire that external
    /// lock before releasing their read capabilities.
    pub fn replace_with_guard<E, G>(
        &self,
        candidate: Box<R>,
        precommit: impl FnOnce(Option<&R>) -> Result<G, E>,
    ) -> Result<Option<RetiredService<R>>, E> {
        let mut guard = None;
        let prepared = ReplacementTxn::new(self, candidate).prepare(|previous| {
            guard = Some(precommit(previous)?);
            Ok::<(), E>(())
        })?;
        let retiring = prepared.publish();
        drop(guard);
        Ok(retiring.wait().reclaim())
    }

    /// Closes the active lane, drains all active readers, unlinks the service,
    /// and returns the retired `Box<R>` if any was active.
    pub fn close(&self) -> Option<RetiredService<R>> {
        self.close_with_guard(|| ())
    }

    /// Withdraws publication while holding a caller-supplied guard, then
    /// releases that guard before waiting for any admitted readers.
    ///
    /// The closure acquires the guard after the slot's transition lock. Use
    /// the same lock order as [`Self::replace_with_guard`].
    pub fn close_with_guard<G>(&self, acquire: impl FnOnce() -> G) -> Option<RetiredService<R>> {
        let closing = ClosingTxn::new(self);
        let guard = acquire();
        let retiring = closing.withdraw();
        drop(guard);
        retiring.wait().reclaim()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc as StdArc, atomic::AtomicUsize};

    #[test]
    fn external_publication_guard_is_released_before_reader_drain() {
        use std::sync::{Mutex as StdMutex, mpsc};
        use std::time::{Duration, Instant};

        for replace in [false, true] {
            let slot = ReplaceableServiceSlot::new();
            let external = StdMutex::new(());
            slot.replace(1);
            std::thread::scope(|scope| {
                let (pinned_tx, pinned_rx) = mpsc::channel();
                let slot = &slot;
                let external = &external;
                let reader = scope.spawn(move || {
                    let read = slot.read_if_ready().unwrap();
                    pinned_tx.send(()).unwrap();
                    let deadline = Instant::now() + Duration::from_secs(5);
                    while slot.read_if_ready().is_some_and(|current| *current == 1) {
                        assert!(Instant::now() < deadline, "publication never changed");
                        std::thread::yield_now();
                    }
                    // Publication can become visible just before the guard
                    // is released. A reader must acquire it while still pinned,
                    // so the transition must never retain it through drain.
                    loop {
                        if let Ok(guard) = external.try_lock() {
                            assert_eq!(*read, 1);
                            drop(guard);
                            break;
                        }
                        assert!(
                            Instant::now() < deadline,
                            "drain retained the external guard"
                        );
                        std::thread::yield_now();
                    }
                });
                pinned_rx.recv_timeout(Duration::from_secs(5)).unwrap();
                let old = if replace {
                    slot.replace_with_guard(Box::new(2), |_| Ok::<_, ()>(external.lock().unwrap()))
                        .unwrap()
                } else {
                    slot.close_with_guard(|| external.lock().unwrap())
                }
                .unwrap();
                assert_eq!(*old, 1);
                reader.join().unwrap();
            });
        }
    }

    struct Counted {
        value: usize,
        drops: StdArc<AtomicUsize>,
    }

    impl Drop for Counted {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[test]
    fn miri_abandoned_seal_retains_its_owner_before_and_after_drain() {
        for drained in [false, true] {
            let drops = StdArc::new(AtomicUsize::new(0));
            let mut slot = GenerationServiceSlot::<(), Counted, ()>::new();
            slot.arm(()).unwrap();
            let read = slot
                .read(|_| {
                    Ok(Box::new(Counted {
                        value: 17,
                        drops: StdArc::clone(&drops),
                    }))
                })
                .unwrap();
            let pointer = NonNull::from(&*read).as_ptr();
            let transaction = slot.begin_seal().unwrap().unwrap();
            assert!(slot.read_if_ready().is_none());
            if drained {
                drop(read);
                drop(transaction.wait());
            } else {
                drop(transaction);
                // Recovery must not move back into a Box or destroy a value
                // still accessed through an admitted raw read capability.
                assert_eq!(read.value, 17);
                drop(read);
            }
            assert_eq!(drops.load(Ordering::Relaxed), 0);
            assert!(slot.arm(()).is_err());
            let GenerationServiceState::TeardownFaulted { runtime, fault } =
                std::mem::replace(slot.state.get_mut(), GenerationServiceState::Closed)
            else {
                panic!("abandonment must quarantine the owner")
            };
            assert_eq!(*fault, ServiceFault::Panicked);
            let owner = runtime.recover_for_test();
            assert_eq!(owner.as_ptr(), pointer);
            // Test-only cleanup after the read is gone and slot is exclusive.
            drop(owner.into_box());
            assert_eq!(drops.load(Ordering::Relaxed), 1);
        }
    }

    #[test]
    fn miri_abandoned_lane_retirement_keeps_the_lane_owner_until_drain() {
        let drops = StdArc::new(AtomicUsize::new(0));
        let slot = ReplaceableServiceSlot::new();
        slot.replace(Counted {
            value: 23,
            drops: StdArc::clone(&drops),
        });
        let read = slot.read_if_ready().unwrap();
        let pointer = NonNull::from(&*read).as_ptr();
        let retirement = ClosingTxn::new(&slot).withdraw();
        drop(retirement);
        assert_eq!(read.value, 23);
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(read);
        assert_eq!(
            slot.transition.lock().retained[0]
                .as_ref()
                .unwrap()
                .as_ptr(),
            pointer
        );
        // Abandonment leaves the allocation in its sealed lane. Exclusive
        // slot destruction drains and releases it exactly once.
        drop(slot);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn miri_abandoned_replacement_retains_both_exact_allocations() {
        for drained in [false, true] {
            let drops = StdArc::new(AtomicUsize::new(0));
            let slot = ReplaceableServiceSlot::new();
            let value = |value| {
                Box::new(Counted {
                    value,
                    drops: StdArc::clone(&drops),
                })
            };
            slot.replace_with(value(1), |_| Ok::<_, ()>(())).unwrap();
            let old = slot.read_if_ready().unwrap();
            let retirement = ReplacementTxn::new(&slot, value(2))
                .prepare(|_| Ok::<_, ()>(()))
                .unwrap()
                .publish();
            let current = slot.read_if_ready().unwrap();
            assert_eq!(old.value, 1);
            assert_eq!(current.value, 2);
            if drained {
                drop(old);
                drop(retirement.wait());
            } else {
                drop(retirement);
                assert_eq!(old.value, 1);
                drop(old);
            }
            assert_eq!(drops.load(Ordering::Relaxed), 0);
            drop(current);
            drop(slot.close());
            assert_eq!(drops.load(Ordering::Relaxed), 1);
            // The abandoned, withdrawn allocation stays retained even after
            // the new service closes, and is reclaimed only by exclusive Drop.
            drop(slot);
            assert_eq!(drops.load(Ordering::Relaxed), 2);
        }
    }
}

#[cfg(test)]
mod replacement_tests {
    use super::*;
    use std::sync::{Arc as StdArc, Weak, atomic::AtomicUsize};

    struct Probe {
        slot: Weak<ReplaceableServiceSlot<Probe>>,
        drops: StdArc<AtomicUsize>,
    }
    impl Drop for Probe {
        fn drop(&mut self) {
            if let Some(slot) = self.slot.upgrade() {
                assert!(
                    slot.transition.try_lock().is_some(),
                    "candidate destructor runs outside transition lock"
                );
            }
            self.drops.fetch_add(1, Ordering::Relaxed);
        }
    }
    #[test]
    fn miri_abandoned_preparation_restores_the_exact_live_previous_owner() {
        let drops = StdArc::new(AtomicUsize::new(0));
        let slot = StdArc::new(ReplaceableServiceSlot::new());
        let value = || {
            Box::new(Probe {
                slot: StdArc::downgrade(&slot),
                drops: StdArc::clone(&drops),
            })
        };
        slot.replace_with(value(), |_| Ok::<_, ()>(())).unwrap();
        let reader = slot.read_if_ready().unwrap();
        let original = std::ptr::from_ref(&*reader);
        let prepared = ReplacementTxn::new(&slot, value())
            .prepare(|previous| {
                assert!(std::ptr::eq(previous.unwrap(), original));
                Ok::<_, ()>(())
            })
            .unwrap();
        // The transition retains the old allocation while its real reader
        // stays admitted. Abandoning candidate preparation restores it.
        drop(prepared);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        assert!(std::ptr::eq(&*reader, original));
        assert_eq!(
            slot.transition
                .lock()
                .current
                .as_ref()
                .unwrap()
                .owner
                .as_ptr(),
            original.cast_mut()
        );
        drop(reader);
        drop(slot.close());
        assert_eq!(drops.load(Ordering::Relaxed), 2);
    }
    #[test]
    fn miri_prepared_replacement_abandonment_and_precommit_error_release_candidate_unlocked() {
        let slot = StdArc::new(ReplaceableServiceSlot::new());
        let drops = StdArc::new(AtomicUsize::new(0));
        let candidate = || {
            Box::new(Probe {
                slot: StdArc::downgrade(&slot),
                drops: StdArc::clone(&drops),
            })
        };
        assert!(
            ReplacementTxn::new(&slot, candidate())
                .prepare(|_| Err(()))
                .is_err()
        );
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        let prepared = ReplacementTxn::new(&slot, candidate())
            .prepare(|_| Ok::<_, ()>(()))
            .unwrap();
        drop(prepared);
        assert_eq!(drops.load(Ordering::Relaxed), 2);
        assert!(slot.read_if_ready().is_none());
        assert!(slot.is_empty());
    }
    #[test]
    fn miri_precommit_panic_releases_candidate_after_transition_lock() {
        let slot = StdArc::new(ReplaceableServiceSlot::new());
        let drops = StdArc::new(AtomicUsize::new(0));
        let candidate = Box::new(Probe {
            slot: StdArc::downgrade(&slot),
            drops: StdArc::clone(&drops),
        });
        let worker = StdArc::clone(&slot);
        assert!(
            std::thread::spawn(move || {
                let _prepared = ReplacementTxn::new(&worker, candidate)
                    .prepare(|_| -> Result<(), ()> { panic!("injected precommit panic") });
            })
            .join()
            .is_err()
        );
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        assert!(slot.is_empty());
    }
    // Intentional retention is the specified outcome of forget; not a leak-free
    // Miri execution. No forgotten authority is converted back into ownership.
    #[test]
    #[cfg(not(miri))]
    #[allow(
        clippy::mem_forget,
        reason = "assert forgotten prepared authority retains its candidate and lock"
    )]
    fn forgotten_prepared_replacement_does_not_publish_or_destroy_its_candidate() {
        let slot = StdArc::new(ReplaceableServiceSlot::new());
        let drops = StdArc::new(AtomicUsize::new(0));
        let candidate = Box::new(Probe {
            slot: StdArc::downgrade(&slot),
            drops: StdArc::clone(&drops),
        });
        let prepared = ReplacementTxn::new(&slot, candidate)
            .prepare(|_| Ok::<_, ()>(()))
            .unwrap();
        std::mem::forget(prepared);
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        assert!(slot.read_if_ready().is_none());
        assert!(slot.transition.try_lock().is_none());
    }
    #[test]
    fn miri_slot_destruction_reclaims_published_owners_after_drain() {
        let drops = StdArc::new(AtomicUsize::new(0));
        let slot = ReplaceableServiceSlot::new();
        slot.replace(Probe {
            slot: Weak::new(),
            drops: StdArc::clone(&drops),
        });
        drop(slot);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        let slot = GenerationServiceSlot::<(), Probe, ()>::new();
        slot.arm(()).unwrap();
        drop(
            slot.read(|_| {
                Ok(Box::new(Probe {
                    slot: Weak::new(),
                    drops: StdArc::clone(&drops),
                }))
            })
            .unwrap(),
        );
        drop(slot);
        assert_eq!(drops.load(Ordering::Relaxed), 2);
    }
}
