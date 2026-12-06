//! Generic generation-scoped lazy service publication.
//!
//! The slot is the sole owner of the published service. Readers hold a
//! non-owning pointer together with a drain permit; sealing first withdraws
//! publication, then waits for every permit before transferring the `Box` to
//! the teardown owner. No read capability participates in shared ownership.
//! Internal consuming transactions bind each recovery to its slot or lane.
//! Generation shutdown cannot finish before reader quiescence; lane recovery
//! additionally retains the transition lock until the exact owner is extracted.

use crate::drain_gate::{
    DEFAULT_STRIPE_COUNT, DetachedStripedDrainPermit, StripedDrainGate, StripedDrainPermit,
};
use crate::published_owner::PublishedOwner;
use crate::sync::{Condvar, Mutex};
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::ptr::NonNull;
use std::sync::Arc;
use std::sync::atomic::{AtomicPtr, AtomicU8, Ordering};
use transaction::{PublishedServiceOwner, QuarantinedServiceOwner};

/// Number of reader stripes for the generation service slot.
pub(crate) const SERVICE_READER_STRIPES: usize = DEFAULT_STRIPE_COUNT;

#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
/// A failure of a service initialization or shutdown callback.
pub enum ServiceFault<E> {
    /// The callback returned an error.
    Error(E),
    /// The callback panicked. The panic was contained and its payload discarded.
    Panicked,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
/// Returned when a [`GenerationServiceSlot`] operation cannot proceed.
pub enum ServiceSlotError<E> {
    /// The slot is closed (not armed) or is being sealed.
    Closed,
    /// The slot is not in a state that permits this lifecycle transition
    /// (for example, calling [`GenerationServiceSlot::arm`] when already armed
    /// or active, or calling [`GenerationServiceSlot::disarm`] after
    /// initialization has started).
    InvalidState,
    /// An earlier initialization or shutdown callback failed.
    Fault(ServiceFault<E>),
}

/// Shared lifecycle vocabulary for one generation-scoped lazy service.
enum GenerationServiceState<C, R, E> {
    Closed,
    Cold {
        config: C,
    },
    Initializing,
    Ready {
        runtime: PublishedServiceOwner<R>,
    },
    Sealing,
    InitFaulted {
        // Only fault snapshots use shared ownership: readers can clone E
        // after unlocking, even if another transition removes the fault.
        // This intentionally requires E: Sync for a thread-safe slot.
        fault: Arc<ServiceFault<E>>,
    },
    TeardownFaulted {
        fault: Arc<ServiceFault<E>>,
        runtime: QuarantinedServiceOwner<R>,
    },
}

/// A non-owning read capability over one published generation service.
#[must_use = "retain the read guard while accessing the published service"]
pub struct GenerationServiceRead<'slot, R> {
    pointer: NonNull<R>,
    permit: StripedDrainPermit<'slot, SERVICE_READER_STRIPES>,
}

impl<R> GenerationServiceRead<'_, R> {
    /// Moves the read into storage that cannot carry the slot borrow in its type.
    ///
    /// # Safety
    /// Keep the issuing slot alive at a stable address and avoid exclusive
    /// references covering it through the detached read's complete drop.
    /// Release this read before dropping the slot or waiting for the slot
    /// to drain on the same thread.
    pub unsafe fn detach(self) -> DetachedGenerationServiceRead<R> {
        DetachedGenerationServiceRead {
            pointer: self.pointer,
            // SAFETY: the caller guarantees the issuing slot/gate's lifetime.
            _permit: unsafe { self.permit.detach() },
        }
    }
}

/// The same read capability with an externally guaranteed slot lifetime.
#[must_use = "retain the detached read guard while accessing the published service"]
pub struct DetachedGenerationServiceRead<R> {
    pointer: NonNull<R>,
    _permit: DetachedStripedDrainPermit<SERVICE_READER_STRIPES>,
}

// SAFETY: read guards provide only shared `&R` access while their drain permit
// keeps the allocation alive; sharing or sending across threads requires `R: Sync`.
unsafe impl<R: Sync> Send for GenerationServiceRead<'_, R> {}
// SAFETY: `&GenerationServiceRead<R>` only exposes `&R`.
unsafe impl<R: Sync> Sync for GenerationServiceRead<'_, R> {}
// SAFETY: detached read guards provide only shared `&R` access while their
// detached permit keeps the allocation alive; sending requires `R: Sync`.
unsafe impl<R: Sync> Send for DetachedGenerationServiceRead<R> {}
// SAFETY: `&DetachedGenerationServiceRead<R>` only exposes `&R`.
unsafe impl<R: Sync> Sync for DetachedGenerationServiceRead<R> {}

impl<R> Deref for DetachedGenerationServiceRead<R> {
    type Target = R;

    #[inline]
    fn deref(&self) -> &Self::Target {
        // SAFETY: the detached count prevents reclamation of this publication.
        unsafe { self.pointer.as_ref() }
    }
}

impl<R> Deref for GenerationServiceRead<'_, R> {
    type Target = R;

    #[inline]
    fn deref(&self) -> &Self::Target {
        // SAFETY: the pointer originates from the slot-owned Box. The permit
        // prevents seal/reclamation until this guard is dropped.
        unsafe { self.pointer.as_ref() }
    }
}

/// Ownership transferred out of a successfully sealed service slot.
#[must_use = "handle or drop the sealed service ownership"]
#[derive(Debug)]
pub enum ServiceSeal<R, S> {
    /// No service was built before the slot was sealed.
    Empty(S),
    /// A service was built; it is returned after its readers drained.
    Present {
        /// The drained service.
        service: Box<R>,
        /// The result of the shutdown callback.
        sealed: S,
    },
}

impl<R, S> ServiceSeal<R, S> {
    /// Splits the seal into the service, if one was built, and the callback result.
    pub fn into_parts(self) -> (Option<Box<R>>, S) {
        match self {
            Self::Empty(sealed) => (None, sealed),
            Self::Present { service, sealed } => (Some(service), sealed),
        }
    }
}

mod transaction;
#[cfg(test)]
mod transaction_tests;

/// A generation-scoped lazy service slot with deterministic quiescent reclaim.
///
/// Call [`arm`](Self::arm) to provide configuration, [`read`](Self::read) (or
/// [`read_with_hook`](Self::read_with_hook)) to lazily build and borrow the
/// service, and [`seal`](Self::seal) (or [`seal_with`](Self::seal_with)) to
/// withdraw publication, wait for all readers to drain, and reclaim ownership.
///
/// # Fault retention on teardown
///
/// If a shutdown callback passed to [`seal_with`](Self::seal_with) returns an
/// error or panics, the slot records a teardown fault and quarantines the
/// drained service. Subsequent lifecycle calls return that fault, and dropping
/// the slot leaks the quarantined service rather than running its destructor
/// after a failed shutdown.
pub struct GenerationServiceSlot<C, R, E> {
    published: AtomicPtr<R>,
    readers: StripedDrainGate<SERVICE_READER_STRIPES>,
    state: Mutex<GenerationServiceState<C, R, E>>,
    changed: Condvar,
    #[cfg(test)]
    before_read_wait: Mutex<Option<std::sync::mpsc::SyncSender<()>>>,
    _runtime: PhantomData<R>,
}

impl<C, R, E> GenerationServiceSlot<C, R, E> {
    /// Creates a closed slot. Call [`arm`](Self::arm) to configure it.
    pub const fn new() -> Self {
        Self {
            published: AtomicPtr::new(std::ptr::null_mut()),
            readers: StripedDrainGate::new_sealed(),
            state: Mutex::new(GenerationServiceState::Closed),
            changed: Condvar::new(),
            #[cfg(test)]
            before_read_wait: Mutex::new(None),
            _runtime: PhantomData,
        }
    }

    /// Stores the configuration used to build the service on first read.
    ///
    /// Fails with [`ServiceSlotError::InvalidState`] unless the slot is closed
    /// and has no readers.
    pub fn arm(&self, config: C) -> Result<(), ServiceSlotError<E>> {
        let mut state = self.state.lock();
        if !matches!(*state, GenerationServiceState::Closed)
            || !self.readers.is_sealed()
            || self.readers.active() != 0
            || !self.published.load(Ordering::Acquire).is_null()
        {
            return Err(ServiceSlotError::InvalidState);
        }
        *state = GenerationServiceState::Cold { config };
        self.changed.notify_all();
        Ok(())
    }

    /// Discards the stored configuration, or a recorded initialization fault,
    /// before the service is built.
    ///
    /// Fails with [`ServiceSlotError::InvalidState`] if the service is already
    /// initializing, ready, sealing, or in a teardown-faulted state.
    pub fn disarm(&self) -> Result<(), ServiceSlotError<E>> {
        let mut state = self.state.lock();
        match &*state {
            GenerationServiceState::Cold { .. } | GenerationServiceState::InitFaulted { .. } => {
                let retired = std::mem::replace(&mut *state, GenerationServiceState::Closed);
                self.changed.notify_all();
                drop(state);
                // Config and error destructors may inspect or reenter the slot.
                drop(retired);
                Ok(())
            }
            GenerationServiceState::Closed => Ok(()),
            _ => Err(ServiceSlotError::InvalidState),
        }
    }

    /// Returns whether no service is published and none can be built without
    /// arming the slot again.
    pub fn is_empty(&self) -> bool {
        self.published.load(Ordering::Acquire).is_null()
            && matches!(
                *self.state.lock(),
                GenerationServiceState::Closed | GenerationServiceState::InitFaulted { .. }
            )
    }

    /// Returns a read of the published service, or `None` if it is not built
    /// or the slot is sealing. Never initializes or waits.
    pub fn read_if_ready(&self) -> Option<GenerationServiceRead<'_, R>> {
        let permit = self.readers.try_enter_current().ok()?;
        let pointer = NonNull::new(self.published.load(Ordering::Acquire));
        match pointer {
            Some(pointer) => Some(GenerationServiceRead { pointer, permit }),
            None => {
                drop(permit);
                None
            }
        }
    }

    /// Calls `callback` with the published service, if any, without initializing it.
    pub fn with_published(&self, callback: impl FnOnce(Option<&R>)) {
        let published = self.read_if_ready();
        callback(published.as_deref());
    }
}

impl<C, R, E> Default for GenerationServiceSlot<C, R, E> {
    fn default() -> Self {
        Self::new()
    }
}

impl<C, R, E: Clone> GenerationServiceSlot<C, R, E> {
    /// Returns a read of the service, building it with `initialize` on first use.
    ///
    /// One caller runs `initialize`; concurrent callers wait for it.
    /// Fails if the slot is closed or initialization fails or panics.
    pub fn read(
        &self,
        initialize: impl FnOnce(C) -> Result<Box<R>, E>,
    ) -> Result<GenerationServiceRead<'_, R>, ServiceSlotError<E>> {
        self.read_with_hook(initialize, |_| {})
    }

    /// Returns a read of the service, building it with `initialize` on first use
    /// and running `on_initialized` once before publication.
    ///
    /// One caller runs `initialize`; concurrent callers wait for it.
    /// `on_initialized` runs once after a successful build, before the service is
    /// published. Fails if the slot is closed or initialization fails or panics.
    pub fn read_with_hook(
        &self,
        initialize: impl FnOnce(C) -> Result<Box<R>, E>,
        on_initialized: impl FnOnce(&R),
    ) -> Result<GenerationServiceRead<'_, R>, ServiceSlotError<E>> {
        if let Some(read) = self.read_if_ready() {
            return Ok(read);
        }
        self.read_slow(initialize, on_initialized)
    }
}

/// Sentinel value for `ReplaceableServiceSlot::active` indicating no lane is active.
pub(crate) const NO_ACTIVE_LANE: u8 = 2;

/// A non-owning read capability over a replaceable service.
#[must_use = "retain the read guard while accessing the published service"]
pub struct ReplaceableServiceRead<'slot, R> {
    pointer: NonNull<R>,
    _permit: StripedDrainPermit<'slot, SERVICE_READER_STRIPES>,
}

// SAFETY: read guards provide only shared `&R` access while their drain permit
// keeps the allocation alive; sharing or sending across threads requires `R: Sync`.
unsafe impl<R: Sync> Send for ReplaceableServiceRead<'_, R> {}
// SAFETY: `&ReplaceableServiceRead<R>` only exposes `&R`.
unsafe impl<R: Sync> Sync for ReplaceableServiceRead<'_, R> {}

impl<R> Deref for ReplaceableServiceRead<'_, R> {
    type Target = R;

    #[inline]
    fn deref(&self) -> &Self::Target {
        // SAFETY: the pointer originates from the lane-owned Box. The permit
        // prevents seal/reclamation of this lane until this guard is dropped.
        unsafe { self.pointer.as_ref() }
    }
}

/// A retired service unlinked, drained, and transferred out of a replaceable slot.
#[must_use = "handle or drop the retired service"]
#[derive(Debug)]
pub struct RetiredService<R> {
    runtime: Box<R>,
}

impl<R> RetiredService<R> {
    pub(crate) fn new(runtime: Box<R>) -> Self {
        Self { runtime }
    }

    /// Returns the retired service.
    pub fn into_inner(self) -> Box<R> {
        self.runtime
    }
}

impl<R> Deref for RetiredService<R> {
    type Target = R;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.runtime
    }
}

impl<R> DerefMut for RetiredService<R> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.runtime
    }
}

/// One lane in a 2-lane replaceable service slot.
struct ReplaceableLane<R> {
    published: AtomicPtr<R>,
    readers: StripedDrainGate<SERVICE_READER_STRIPES>,
    _runtime: PhantomData<R>,
}

impl<R> ReplaceableLane<R> {
    const fn new() -> Self {
        Self {
            published: AtomicPtr::new(std::ptr::null_mut()),
            readers: StripedDrainGate::new_sealed(),
            _runtime: PhantomData,
        }
    }
}

impl<R> Default for ReplaceableLane<R> {
    fn default() -> Self {
        Self::new()
    }
}

/// Two-lane ping-pong replaceable service slot.
///
/// Permits seamless replacement of an active service without shared ownership or
/// intermediate blackout:
/// 1. Precommit validation runs before candidate installation.
/// 2. Candidate is installed into the idle lane and its reader gate is reopened.
/// 3. Infallible linearization: active lane index atomically switches to the new lane.
/// 4. Old lane is sealed, drained, unlinked, and its Box transferred as `RetiredService<R>`.
pub struct ReplaceableServiceSlot<R> {
    lanes: [ReplaceableLane<R>; 2],
    active: AtomicU8,
    transition: Mutex<transaction::ReplaceableOwners<R>>,
    _runtime: PhantomData<R>,
}

impl<R> ReplaceableServiceSlot<R> {
    /// Creates an empty slot.
    pub const fn new() -> Self {
        Self {
            lanes: [ReplaceableLane::new(), ReplaceableLane::new()],
            active: AtomicU8::new(NO_ACTIVE_LANE),
            transition: Mutex::new(transaction::ReplaceableOwners::new()),
            _runtime: PhantomData,
        }
    }

    /// Returns whether a service is currently published.
    pub fn is_active(&self) -> bool {
        self.active.load(Ordering::Acquire) < 2
    }

    /// Returns a read of the current service, or `None` if none is published.
    pub fn read_if_ready(&self) -> Option<ReplaceableServiceRead<'_, R>> {
        loop {
            let index = self.active.load(Ordering::Acquire);
            if index >= 2 {
                return None;
            }

            let lane = &self.lanes[index as usize];

            let permit = match lane.readers.try_enter_current() {
                Ok(permit) => permit,
                Err(_) => continue,
            };

            // Publication changed while entering? Revalidate active lane.
            if self.active.load(Ordering::Acquire) != index {
                drop(permit);
                continue;
            }

            let pointer = NonNull::new(lane.published.load(Ordering::Acquire))
                .unwrap_or_else(|| crate::invariant::fail_stop());

            return Some(ReplaceableServiceRead {
                pointer,
                _permit: permit,
            });
        }
    }

    /// Calls `callback` with the current service, if any.
    pub fn with_published(&self, callback: impl FnOnce(Option<&R>)) {
        let published = self.read_if_ready();
        callback(published.as_deref());
    }

    /// Returns whether no service is published and both lanes are sealed, idle,
    /// and empty.
    pub fn is_empty(&self) -> bool {
        let owners = self.transition.lock();
        if self.active.load(Ordering::Acquire) != NO_ACTIVE_LANE || !owners.is_empty() {
            return false;
        }
        self.lanes.iter().all(|lane| {
            lane.readers.is_sealed()
                && lane.readers.active() == 0
                && lane.published.load(Ordering::Acquire).is_null()
        })
    }
}

impl<R> Default for ReplaceableServiceSlot<R> {
    fn default() -> Self {
        Self::new()
    }
}

impl<E: std::fmt::Display> std::fmt::Display for ServiceFault<E> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Error(error) => write!(formatter, "service lifecycle callback failed: {error}"),
            Self::Panicked => formatter.write_str("service lifecycle callback panicked"),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for ServiceFault<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Error(error) => Some(error),
            Self::Panicked => None,
        }
    }
}

impl<E: std::fmt::Display> std::fmt::Display for ServiceSlotError<E> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Closed => formatter.write_str("service slot is closed"),
            Self::InvalidState => {
                formatter.write_str("service slot is not in a valid state for this operation")
            }
            Self::Fault(fault) => std::fmt::Display::fmt(fault, formatter),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for ServiceSlotError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Closed | Self::InvalidState => None,
            Self::Fault(fault) => fault.source(),
        }
    }
}

impl<R: std::fmt::Debug> std::fmt::Debug for GenerationServiceRead<'_, R> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("GenerationServiceRead")
            .field(&**self)
            .finish()
    }
}

impl<R: std::fmt::Debug> std::fmt::Debug for DetachedGenerationServiceRead<R> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("DetachedGenerationServiceRead")
            .field(&**self)
            .finish()
    }
}

impl<R: std::fmt::Debug> std::fmt::Debug for ReplaceableServiceRead<'_, R> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("ReplaceableServiceRead")
            .field(&**self)
            .finish()
    }
}

impl<C, R, E> std::fmt::Debug for GenerationServiceSlot<C, R, E> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("GenerationServiceSlot")
            .field(
                "published",
                &!self.published.load(Ordering::Acquire).is_null(),
            )
            .field("readers", &self.readers.active())
            .finish_non_exhaustive()
    }
}

impl<R> std::fmt::Debug for ReplaceableServiceSlot<R> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ReplaceableServiceSlot")
            .field(
                "published",
                &(self.active.load(Ordering::Acquire) != NO_ACTIVE_LANE),
            )
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::{
        DetachedGenerationServiceRead, GenerationServiceRead, GenerationServiceSlot,
        GenerationServiceState, ReplaceableServiceRead, ReplaceableServiceSlot, ServiceFault,
        ServiceSeal, ServiceSlotError,
    };
    use static_assertions::{assert_impl_all, assert_not_impl_any};
    use std::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    assert_impl_all!(ReplaceableServiceSlot<u32>: Send, Sync);
    assert_impl_all!(ReplaceableServiceSlot<Cell<u32>>: Send);
    assert_not_impl_any!(ReplaceableServiceSlot<Cell<u32>>: Sync);

    assert_impl_all!(GenerationServiceRead<'static, u32>: Send, Sync);
    assert_not_impl_any!(GenerationServiceRead<'static, Cell<u32>>: Send, Sync);
    assert_impl_all!(DetachedGenerationServiceRead<u32>: Send, Sync);
    assert_not_impl_any!(DetachedGenerationServiceRead<Cell<u32>>: Send, Sync);
    assert_impl_all!(ReplaceableServiceRead<'static, u32>: Send, Sync);
    assert_not_impl_any!(ReplaceableServiceRead<'static, Cell<u32>>: Send, Sync);

    assert_impl_all!(GenerationServiceSlot<(), u32, ()>: Send, Sync);
    assert_impl_all!(GenerationServiceSlot<(), Cell<u32>, ()>: Send);
    assert_not_impl_any!(GenerationServiceSlot<(), Cell<u32>, ()>: Sync);
    // Fault snapshots may be read concurrently after the lifecycle lock is
    // released, so a shared slot requires a Sync error payload as well.
    assert_not_impl_any!(GenerationServiceSlot<(), u32, Cell<u32>>: Send, Sync);

    #[derive(Clone, Debug, Eq, PartialEq)]
    struct TestError(&'static str);

    struct NonCopyConfig(String);
    struct Service;

    type Slot = GenerationServiceSlot<NonCopyConfig, Service, TestError>;

    #[test]
    fn miri_generation_read_remains_valid_while_seal_moves_the_owner() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let slot = GenerationServiceSlot::<(), AtomicUsize, ()>::new();
        slot.arm(()).unwrap();
        let read = slot.read(|_| Ok(Box::new(AtomicUsize::new(4)))).unwrap();
        std::thread::scope(|scope| {
            let sealer = scope.spawn(|| slot.seal().unwrap());
            while !slot.readers.is_sealed() {
                std::thread::yield_now();
            }
            // Seal has withdrawn publication and moved the unique owner into
            // its transaction, but the outstanding capability remains valid.
            assert_eq!(read.fetch_add(1, Ordering::Relaxed), 4);
            drop(read);
            let runtime = sealer.join().unwrap();
            assert_eq!(runtime.unwrap().load(Ordering::Relaxed), 5);
        });
    }

    #[test]
    fn miri_replaceable_read_remains_valid_during_replacement_and_close() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let slot = ReplaceableServiceSlot::<AtomicUsize>::new();
        slot.replace(AtomicUsize::new(4));
        let read = slot.read_if_ready().unwrap();
        std::thread::scope(|scope| {
            let replacer = scope.spawn(|| slot.replace(AtomicUsize::new(9)).unwrap());
            while !slot.lanes[0].readers.is_sealed() {
                std::thread::yield_now();
            }
            assert_eq!(read.fetch_add(1, Ordering::Relaxed), 4);
            drop(read);
            assert_eq!(replacer.join().unwrap().load(Ordering::Relaxed), 5);
        });
        let read = slot.read_if_ready().unwrap();
        std::thread::scope(|scope| {
            let closer = scope.spawn(|| slot.close().unwrap());
            while slot.is_active() {
                std::thread::yield_now();
            }
            assert_eq!(read.fetch_add(1, Ordering::Relaxed), 9);
            drop(read);
            assert_eq!(closer.join().unwrap().load(Ordering::Relaxed), 10);
        });
    }

    #[test]
    fn miri_cold_config_drop_and_empty_callback_can_inspect_the_slot() {
        use std::sync::{
            Arc,
            atomic::{AtomicUsize, Ordering},
        };
        struct Config(Box<dyn Fn() + Send + Sync>);
        impl Drop for Config {
            fn drop(&mut self) {
                (self.0)();
            }
        }
        let drops = Arc::new(AtomicUsize::new(0));
        for disarm in [false, true] {
            let slot = Arc::new(GenerationServiceSlot::<Config, (), ()>::new());
            let weak = Arc::downgrade(&slot);
            let drops = Arc::clone(&drops);
            slot.arm(Config(Box::new(move || {
                let slot = weak.upgrade().unwrap();
                assert!(
                    slot.state.try_lock().is_some(),
                    "config Drop ran under the state lock"
                );
                assert!(slot.is_empty());
                drops.fetch_add(1, Ordering::Relaxed);
            })))
            .unwrap();
            if disarm {
                slot.disarm().unwrap();
            } else {
                let _ = slot
                    .seal_with(
                        || {
                            assert!(
                                slot.state.try_lock().is_some(),
                                "empty callback ran under the state lock"
                            );
                            assert!(slot.is_empty());
                        },
                        |_| Ok(()),
                    )
                    .unwrap();
            }
            let _ = slot
                .seal_with(
                    || {
                        assert!(
                            slot.state.try_lock().is_some(),
                            "closed callback ran under the state lock"
                        );
                        assert!(slot.is_empty());
                    },
                    |_| Ok(()),
                )
                .unwrap();
        }
        assert_eq!(drops.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn miri_fault_clones_can_inspect_the_slot_outside_the_state_lock() {
        use std::sync::{
            Arc, Weak,
            atomic::{AtomicUsize, Ordering},
        };
        #[derive(Debug)]
        struct Error {
            slot: Weak<GenerationServiceSlot<(), (), Error>>,
            clones: Arc<AtomicUsize>,
        }
        impl Clone for Error {
            fn clone(&self) -> Self {
                let slot = self.slot.upgrade().unwrap();
                assert!(
                    slot.state.try_lock().is_some(),
                    "error Clone ran under the state lock"
                );
                let _ = slot.is_empty();
                self.clones.fetch_add(1, Ordering::Relaxed);
                Self {
                    slot: Weak::clone(&self.slot),
                    clones: Arc::clone(&self.clones),
                }
            }
        }
        let slot = Arc::new(GenerationServiceSlot::<(), (), Error>::new());
        let clones = Arc::new(AtomicUsize::new(0));
        let error = || Error {
            slot: Arc::downgrade(&slot),
            clones: Arc::clone(&clones),
        };
        slot.arm(()).unwrap();
        assert!(slot.read(|_| Err(error())).is_err());
        assert!(slot.read(|_| Ok(Box::new(()))).is_err());
        slot.disarm().unwrap();
        slot.arm(()).unwrap();
        drop(slot.read(|_| Ok(Box::new(()))).unwrap());
        assert!(slot.seal_with(|| (), |_| Err(error())).is_err());
        assert!(slot.seal_with(|| (), |_| Ok(())).is_err());
        assert_eq!(clones.load(Ordering::Relaxed), 4);
    }

    #[test]
    fn initialization_moves_a_non_copy_config_once() {
        let slot = Slot::new();
        slot.arm(NonCopyConfig("moved once".to_owned()))
            .expect("service slot can be armed");
        let read = slot
            .read(|config| {
                assert_eq!(config.0, "moved once");
                Ok(Box::new(Service))
            })
            .expect("service slot initializes from its moved config");
        std::hint::black_box(&*read);
    }

    #[test]
    fn initialization_panic_is_retained_and_wakes_waiters() {
        use std::sync::{Arc, mpsc};
        use std::time::Duration;
        let slot = Arc::new(GenerationServiceSlot::<(), Service, TestError>::new());
        slot.arm(()).unwrap();
        let (started_tx, started_rx) = mpsc::channel();
        let (panic_tx, panic_rx) = mpsc::channel();
        let initializing = Arc::clone(&slot);
        let initializer = std::thread::spawn(move || {
            catch_unwind(AssertUnwindSafe(|| {
                let _ = initializing.read(|_| -> Result<Box<Service>, TestError> {
                    started_tx.send(()).unwrap();
                    panic_rx.recv().unwrap();
                    panic!("injected initializer panic");
                });
            }))
        });
        started_rx.recv_timeout(Duration::from_secs(10)).unwrap();
        let (waiting_tx, waiting_rx) = mpsc::sync_channel(1);
        *slot.before_read_wait.lock() = Some(waiting_tx);
        let (finished_tx, finished_rx) = mpsc::channel();
        let waiting = Arc::clone(&slot);
        let waiter = std::thread::spawn(move || {
            let faulted = matches!(
                waiting.read(|_| panic!("waiter must not initialize")),
                Err(ServiceSlotError::Fault(ServiceFault::Panicked))
            );
            finished_tx.send(faulted).unwrap();
        });
        let enrolled = waiting_rx.recv_timeout(Duration::from_secs(10)).is_ok();
        // Acquiring the state lock after the witness ensures Condvar::wait
        // atomically released it before we permit the initializer to panic.
        drop(slot.state.lock());
        panic_tx.send(()).unwrap();
        assert!(initializer.join().unwrap().is_err());
        let woke = finished_rx.recv_timeout(Duration::from_secs(10));
        if woke.is_err() {
            // Rescue a missing-notification regression before joining.
            slot.changed.notify_all();
        }
        waiter.join().unwrap();
        assert!(enrolled, "reader must wait on the initializing state");
        assert!(woke.unwrap());
        assert!(matches!(
            slot.read(|_| Ok(Box::new(Service))),
            Err(ServiceSlotError::Fault(ServiceFault::Panicked))
        ));
    }

    #[test]
    fn seal_transfers_the_unique_runtime_owner() {
        let slot = GenerationServiceSlot::<(), Service, TestError>::new();
        slot.arm(()).expect("service slot can be armed");
        let read = slot
            .read(|_| Ok(Box::new(Service)))
            .expect("service slot initializes");
        drop(read);
        let sealed = slot
            .seal_with(|| (), |_| Ok(()))
            .expect("service slot seals");
        assert!(matches!(sealed, ServiceSeal::Present { .. }));
        assert!(slot.is_empty());
    }

    #[test]
    fn shutdown_panic_retains_runtime_as_teardown_fault() {
        let slot = GenerationServiceSlot::<(), Service, TestError>::new();
        slot.arm(()).expect("service slot can be armed");
        let read = slot
            .read(|_| Ok(Box::new(Service)))
            .expect("service slot initializes");
        drop(read);
        let result = catch_unwind(AssertUnwindSafe(|| {
            let _ = slot.seal_with(
                || (),
                |_| -> Result<(), TestError> { panic!("injected shutdown panic") },
            );
        }));
        assert!(result.is_err());
        assert!(matches!(
            &*slot.state.lock(),
            GenerationServiceState::TeardownFaulted {
                fault,
                ..
            } if matches!(fault.as_ref(), ServiceFault::Panicked)
        ));
        assert!(matches!(
            slot.seal_with(|| (), |_| Ok(())),
            Err(ServiceSlotError::Fault(ServiceFault::Panicked))
        ));
    }

    #[test]
    fn replaceable_slot_initial_state() {
        let slot = ReplaceableServiceSlot::<String>::new();
        assert!(!slot.is_active());
        assert!(slot.read_if_ready().is_none());
        assert!(slot.is_empty());
    }

    #[test]
    fn replaceable_slot_replace_and_ping_pong() {
        let slot = ReplaceableServiceSlot::<u32>::new();

        // 1st publish: empty -> lane 0
        let prev = slot
            .replace_with(Box::new(10), |old| {
                assert!(old.is_none());
                Ok::<(), ()>(())
            })
            .expect("first publish succeeds");
        assert!(prev.is_none());
        assert!(slot.is_active());
        assert_eq!(*slot.read_if_ready().unwrap(), 10);

        // 2nd publish: lane 0 -> lane 1
        let prev = slot
            .replace_with(Box::new(20), |old| {
                assert_eq!(*old.unwrap(), 10);
                Ok::<(), ()>(())
            })
            .expect("second publish succeeds")
            .expect("previous service exists");
        assert_eq!(*prev, 10);
        assert_eq!(*slot.read_if_ready().unwrap(), 20);

        // 3rd publish: lane 1 -> lane 0 (ping-pong)
        let prev = slot
            .replace_with(Box::new(30), |old| {
                assert_eq!(*old.unwrap(), 20);
                Ok::<(), ()>(())
            })
            .expect("third publish succeeds")
            .expect("previous service exists");
        assert_eq!(*prev, 20);
        assert_eq!(*slot.read_if_ready().unwrap(), 30);
    }

    #[test]
    fn replaceable_slot_precommit_rollback() {
        let slot = ReplaceableServiceSlot::<u32>::new();
        slot.replace(100);

        let err = slot
            .replace_with(Box::new(200), |_| Err::<(), &'static str>("rejected"))
            .unwrap_err();
        assert_eq!(err, "rejected");

        // Active service remains untouched
        assert_eq!(*slot.read_if_ready().unwrap(), 100);

        // Candidate lane can be reused cleanly afterwards
        let prev = slot
            .replace_with(Box::new(300), |old| {
                assert_eq!(*old.unwrap(), 100);
                Ok::<(), &'static str>(())
            })
            .unwrap()
            .unwrap();
        assert_eq!(*prev, 100);
        assert_eq!(*slot.read_if_ready().unwrap(), 300);
    }

    #[test]
    fn replaceable_slot_precommit_panic_leaves_active_and_inactive_intact() {
        let slot = ReplaceableServiceSlot::<u32>::new();
        slot.replace(100);

        let result = catch_unwind(AssertUnwindSafe(|| {
            let _ = slot.replace_with(Box::new(200), |_| -> Result<(), ()> {
                panic!("precommit exploded");
            });
        }));
        assert!(result.is_err());

        // Active service remains untouched
        assert_eq!(*slot.read_if_ready().unwrap(), 100);

        // Inactive lane can still be used cleanly afterwards
        let prev = slot
            .replace_with(Box::new(300), |old| {
                assert_eq!(*old.unwrap(), 100);
                Ok::<(), ()>(())
            })
            .unwrap()
            .unwrap();
        assert_eq!(*prev, 100);
        assert_eq!(*slot.read_if_ready().unwrap(), 300);
    }

    #[test]
    fn replaceable_slot_concurrent_readers_and_drain() {
        use std::sync::Arc;
        let slot = Arc::new(ReplaceableServiceSlot::<u32>::new());
        slot.replace(1);

        let (reader_entered_tx, reader_entered_rx) = std::sync::mpsc::channel();
        let (release_reader_tx, release_reader_rx) = std::sync::mpsc::channel();

        let reader_slot = Arc::clone(&slot);
        let reader_handle = std::thread::spawn(move || {
            let read = reader_slot.read_if_ready().unwrap();
            assert_eq!(*read, 1);
            reader_entered_tx.send(()).unwrap();
            release_reader_rx.recv().unwrap();
            drop(read);
        });

        reader_entered_rx.recv().unwrap();

        let replacer_slot = Arc::clone(&slot);
        let (replacer_finished_tx, replacer_finished_rx) = std::sync::mpsc::channel();
        let replacer_handle = std::thread::spawn(move || {
            let retired = replacer_slot.replace(2).unwrap();
            assert_eq!(*retired, 1);
            replacer_finished_tx.send(()).unwrap();
        });

        // Replacer should be waiting for reader to release its permit
        assert!(
            replacer_finished_rx
                .recv_timeout(std::time::Duration::from_millis(50))
                .is_err()
        );

        // Release reader
        release_reader_tx.send(()).unwrap();
        reader_handle.join().unwrap();

        // Replacer now unblocks and finishes
        replacer_finished_rx
            .recv_timeout(std::time::Duration::from_secs(1))
            .unwrap();
        replacer_handle.join().unwrap();

        assert_eq!(*slot.read_if_ready().unwrap(), 2);
    }

    #[test]
    fn replaceable_slot_close_and_reset() {
        let slot = ReplaceableServiceSlot::<u32>::new();
        slot.replace(42);

        let mut retired = slot.close().expect("close returns retired service");
        assert_eq!(*retired, 42);
        *retired = 43;
        assert_eq!(*retired.into_inner(), 43);
        assert!(!slot.is_active());
        assert!(slot.read_if_ready().is_none());
        assert!(slot.is_empty());

        // Can be re-opened with new service after close
        slot.replace(84);
        assert_eq!(*slot.read_if_ready().unwrap(), 84);
    }
}
