//! Queue-bound retirement capabilities issued by the exact transition.
use super::*;
use std::mem::ManuallyDrop;

/// A transfer in progress while a transition lock may still be held. Its field
/// never runs payload destructors, even if panic or abandonment drops this
/// wrapper. Only the completed outer operation can make it disposable.
struct DetachedLocked<'owner, Q: RetirementStorage, const N: usize> {
    owner: &'owner RotatingRetirementDomain<Q, N>,
    records: ManuallyDrop<Q>,
}

impl<'owner, Q: RetirementStorage, const N: usize> DetachedLocked<'owner, Q, N> {
    fn detach(owner: &'owner RotatingRetirementDomain<Q, N>, mut queue: MutexGuard<'_, Q>) -> Self {
        Self {
            owner,
            records: ManuallyDrop::new(super::queue::take_retired!(&mut *queue)),
        }
    }

    fn after_unlock(self) -> DisposableBatch<'owner, Q, N> {
        DisposableBatch {
            owner: self.owner,
            records: ManuallyDrop::into_inner(self.records),
        }
    }
}

/// Owners whose readers have drained and whose kernel queue and transition
/// locks have both been released. This does not certify caller-held locks.
#[must_use = "the batch retains its payload until consumed or dropped"]
pub struct DisposableBatch<'owner, Q: RetirementStorage, const N: usize = DEFAULT_STRIPE_COUNT> {
    owner: &'owner RotatingRetirementDomain<Q, N>,
    records: Q,
}

impl<Q: RetirementStorage, const N: usize> DisposableBatch<'_, Q, N> {
    /// Returns whether this batch was issued by `owner`.
    pub fn belongs_to(&self, owner: &RotatingRetirementDomain<Q, N>) -> bool {
        std::ptr::eq(self.owner, owner)
    }
    /// Returns the number of drained owners in the batch.
    pub fn len(&self) -> usize {
        self.records.len()
    }
    /// Returns whether the batch is empty.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Returns the drained owners so the caller can dispose of them.
    pub fn into_inner(self) -> Q {
        self.records
    }
}

/// Repeatable observation of permanent closure, bound to the issuing queues.
pub struct ClosedRetirement<'owner, Q: RetirementStorage, const N: usize = DEFAULT_STRIPE_COUNT> {
    owner: &'owner RotatingRetirementDomain<Q, N>,
    _certificate: ClosedDomain<'owner>,
}

impl<Q: RetirementStorage, const N: usize> Clone for ClosedRetirement<'_, Q, N> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Q: RetirementStorage, const N: usize> Copy for ClosedRetirement<'_, Q, N> {}

impl<Q: RetirementStorage, const N: usize> ClosedRetirement<'_, Q, N> {
    /// Returns whether this observation was issued by `owner`.
    pub fn belongs_to(&self, owner: &RotatingRetirementDomain<Q, N>) -> bool {
        std::ptr::eq(self.owner, owner)
    }

    /// Takes every owner still queued in the closed domain.
    pub fn take_queues(&self) -> [DisposableBatch<'_, Q, N>; 2] {
        // This terminal receiver retains its issuing domain; no caller can
        // pair a certificate with another queue array.
        let first = self.owner.queues[0].lock();
        let second = self.owner.queues[1].lock();
        let batches = [
            DetachedLocked::detach(self.owner, first),
            DetachedLocked::detach(self.owner, second),
        ];
        // take_queues released both queue guards; terminal closure released
        // its transition guard before this observation was returned.
        batches.map(DetachedLocked::after_unlock)
    }
}

impl<Q: RetirementStorage, const N: usize> RotatingRetirementDomain<Q, N> {
    /// Drains and transfers retired work. No caller can obtain a disposable
    /// owner until the entire transition (including pending retirement) ends.
    pub fn quiesce(
        &self,
    ) -> Result<(Option<DisposableBatch<'_, Q, N>>, DisposableBatch<'_, Q, N>), DomainClosed> {
        let (pending, current) = self.domain.quiesce_with_publication_barrier(
            |generation| self.queues[generation.index()].lock(),
            |certificate| {
                // The scoped certificate was just issued by self.domain.
                // Its index selects self's queue inside this issuing operation;
                // there is no independent domain/certificate join API.
                DetachedLocked::detach(self, self.queues[certificate.index.index()].lock())
            },
        )?;
        Ok((
            pending.map(DetachedLocked::after_unlock),
            current.after_unlock(),
        ))
    }

    /// Rotates generations only if the current one has no readers, without
    /// waiting for locks or readers.
    ///
    /// Returns `None` if a reader is active or a lock is busy,
    /// `Some(Ok(batch))` with the owners retired from the drained generation,
    /// or `Some(Err(DomainClosed))` if the domain is closed.
    pub fn try_quiesce_if_idle(&self) -> Option<Result<DisposableBatch<'_, Q, N>, DomainClosed>> {
        let batch = self.domain.try_quiesce_if_idle_with_publication_barrier(
            |generation| self.queues[generation.index()].try_lock(),
            |certificate| {
                // The scoped certificate was just issued by self.domain.
                // Its index selects self's queue inside this issuing operation;
                // there is no independent domain/certificate join API.
                self.queues[certificate.index.index()]
                    .try_lock()
                    .map(|queue| DetachedLocked::detach(self, queue))
            },
        )?;
        Some(batch.map(|batch| batch.after_unlock()))
    }

    /// Starts or completes a grace period without waiting for readers.
    ///
    /// Unlike [`try_quiesce_if_idle`](Self::try_quiesce_if_idle), this seals
    /// the current generation even while readers remain, so later readers
    /// cannot prolong it. Returns `None` while the old readers are still
    /// active or a lock is busy, `Some(Ok(batch))` with the owners retired from
    /// the drained generation, or `Some(Err(DomainClosed))` if the domain is
    /// closed.
    pub fn poll_quiesce(&self) -> Option<Result<DisposableBatch<'_, Q, N>, DomainClosed>> {
        let batch = self.domain.poll_quiesce_with_publication_barrier(
            |generation| self.queues[generation.index()].try_lock(),
            |certificate| {
                // The scoped certificate was just issued by self.domain.
                // Its index selects self's queue inside this issuing operation;
                // there is no independent domain/certificate join API.
                self.queues[certificate.index.index()]
                    .try_lock()
                    .map(|queue| DetachedLocked::detach(self, queue))
            },
        )?;
        Some(batch.map(|batch| batch.after_unlock()))
    }

    /// Permanently closes the domain and waits for every reader to leave.
    pub fn seal_and_wait(&self) -> ClosedRetirement<'_, Q, N> {
        ClosedRetirement {
            owner: self,
            _certificate: self.domain.seal_and_wait(),
        }
    }
}

impl<Q: RetirementStorage, const N: usize> Drop for RotatingRetirementDomain<Q, N> {
    fn drop(&mut self) {
        // The detached-permit owner contract must end before exclusive owner
        // destruction starts. Both guards end before queue field destructors.
        let _closed = self.domain.seal_and_wait();
    }
}

impl<Q: RetirementStorage, const N: usize> std::fmt::Debug for DisposableBatch<'_, Q, N> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("DisposableBatch")
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

impl<Q: RetirementStorage, const N: usize> std::fmt::Debug for ClosedRetirement<'_, Q, N> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ClosedRetirement")
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, atomic::AtomicUsize};

    #[test]
    fn idle_retirement_keeps_the_same_drained_queue_pending_when_busy() {
        let domain = RotatingRetirementDomain::<Vec<usize>, 2>::new();
        let original_generation = domain.domain.current_generation();
        let reader = domain.domain.enter(0).unwrap();
        assert!(domain.poll_quiesce().is_none());
        assert_ne!(domain.domain.current_generation(), original_generation);
        drop(reader);

        let mut busy = domain.queues[original_generation.index()].lock();
        busy.push(42);
        assert!(domain.try_quiesce_if_idle().is_none());
        assert_ne!(domain.domain.current_generation(), original_generation);
        drop(busy);

        let batch = domain.try_quiesce_if_idle().unwrap().unwrap();
        assert_eq!(batch.into_inner(), vec![42]);
        assert_ne!(domain.domain.current_generation(), original_generation);
    }

    struct Probe(Arc<AtomicUsize>);
    impl Drop for Probe {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[test]
    fn miri_registration_capacity_panic_retains_incoming_owners() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        struct ZeroSizedOwner;
        impl Drop for ZeroSizedOwner {
            fn drop(&mut self) {
                DROPS.fetch_add(1, Ordering::Relaxed);
            }
        }
        for bulk in [false, true] {
            // A ZST vector can represent this many valid elements without an
            // allocation. Suppress normal Drop of the synthetic huge length.
            let mut full = ManuallyDrop::new(Vec::<ZeroSizedOwner>::new());
            // SAFETY: the element has no fields, so every ZST slot is valid.
            unsafe {
                full.set_len(usize::MAX);
            }
            let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                if bulk {
                    full.append_owned(vec![ZeroSizedOwner]);
                } else {
                    full.append_one(ZeroSizedOwner);
                }
            }));
            assert!(failure.is_err());
            assert_eq!(DROPS.load(Ordering::Relaxed), 0);
            // SAFETY: forget only the synthetic ZST owners; no heap allocation
            // is involved. The failed incoming owner is intentionally retained.
            unsafe {
                full.set_len(0);
            }
            drop(ManuallyDrop::into_inner(full));
        }
    }

    #[test]
    fn miri_registration_panic_retains_all_registered_owners() {
        let drops = Arc::new(AtomicUsize::new(0));
        let domain = RotatingRetirementDomain::<Vec<Probe>, 2>::new();
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            domain.register_retired(|_, mut registration| {
                registration.append(Probe(Arc::clone(&drops)));
                panic!("after append");
            });
        }));
        assert!(failure.is_err());
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(domain.seal_and_wait().take_queues());
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }

    #[test]
    #[allow(
        clippy::drop_non_drop,
        reason = "dropping a locked transfer must suppress payload destruction"
    )]
    fn miri_abandoned_locked_transfer_does_not_destroy_payload() {
        let drops = Arc::new(AtomicUsize::new(0));
        let owner = RotatingRetirementDomain::<Vec<Probe>, 1>::new();
        let queue = Mutex::new(vec![Probe(Arc::clone(&drops))]);
        let batch = DetachedLocked::detach(&owner, queue.lock());
        // SAFETY: preserve the suppressed-drop storage only for later cleanup.
        // The original wrapper cannot access or destroy it after being dropped.
        let records = unsafe { std::ptr::read(&batch.records) };
        drop(batch);
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(ManuallyDrop::into_inner(records));
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }

    #[test]
    #[allow(
        clippy::mem_forget,
        clippy::forget_non_drop,
        reason = "forgotten transfer retains payload until explicit test-only cleanup"
    )]
    fn miri_forgotten_locked_transfer_does_not_destroy_payload() {
        let drops = Arc::new(AtomicUsize::new(0));
        let owner = RotatingRetirementDomain::<Vec<Probe>, 1>::new();
        let queue = Mutex::new(vec![Probe(Arc::clone(&drops))]);
        let batch = DetachedLocked::detach(&owner, queue.lock());
        // SAFETY: the forgotten wrapper cannot access or destroy these owners;
        // retain its suppressed-drop bits solely for leak-free test cleanup.
        let records = unsafe { std::ptr::read(&batch.records) };
        std::mem::forget(batch);
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(ManuallyDrop::into_inner(records));
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn miri_disposable_payload_can_reenter_queue_and_transition() {
        use std::sync::Weak;
        struct Reenter {
            owner: Weak<RotatingRetirementDomain<Vec<Reenter>, 1>>,
            drops: Arc<AtomicUsize>,
        }
        impl Drop for Reenter {
            fn drop(&mut self) {
                let owner = self.owner.upgrade().unwrap();
                assert!(owner.try_queue_lens().is_some());
                assert!(owner.domain.transition.try_lock().is_some());
                self.drops.fetch_add(1, Ordering::Relaxed);
            }
        }
        let owner = Arc::new(RotatingRetirementDomain::<Vec<Reenter>, 1>::new());
        let drops = Arc::new(AtomicUsize::new(0));
        owner.register_retired(|_, mut registration| {
            registration.append(Reenter {
                owner: Arc::downgrade(&owner),
                drops: Arc::clone(&drops),
            })
        });
        drop(owner.quiesce().unwrap());
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }

    #[cfg(feature = "smallvec")]
    #[test]
    fn miri_small_retirement_batches_keep_inline_storage() {
        let domain = RotatingRetirementDomain::<smallvec::SmallVec<usize, 4>, 1>::new();
        domain.register_retired(|_, mut registration| {
            registration.append_batch(smallvec::SmallVec::from([1, 2, 3]))
        });
        let (pending, current) = domain.quiesce().unwrap();
        assert!(pending.is_none());
        let batch = current.into_inner();
        assert!(!batch.spilled());
        assert_eq!(batch.as_slice(), &[1, 2, 3]);
    }

    #[test]
    fn miri_retirement_owner_drop_destroys_queued_payload_after_terminal_drain() {
        let drops = Arc::new(AtomicUsize::new(0));
        let owner = RotatingRetirementDomain::<Vec<Probe>, 2>::new();
        let reader = owner.enter(0).unwrap();
        owner
            .register_retired(|_, mut registration| registration.append(Probe(Arc::clone(&drops))));
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(reader);
        let closed = owner.seal_and_wait();
        assert!(closed.belongs_to(&owner));
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(owner);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }
}
