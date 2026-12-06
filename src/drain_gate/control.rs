use super::*;
use std::marker::PhantomData;

/// Management state not yet classified under the unique control claim.
#[derive(Debug)]
pub enum GateUnknown {}
/// Admission has been sealed under this control claim.
#[derive(Debug)]
pub enum GateSealed {}
/// Admission is sealed and its final notification tail has completed.
#[derive(Debug)]
pub enum GateDrained {}
/// Admission has been reopened by this control claim.
#[derive(Debug)]
pub enum GateOpen {}

/// Exclusive reusable-gate management. The claim mutex is distinct from the
/// final-release notification mutex; waiting never holds the latter while
/// releases are trying to acquire it. Dropping/forgetting a control cannot
/// reopen admission or reclaim any owner.
#[must_use = "retain exclusive management until the transition is complete"]
pub struct GateControl<'a, Phase> {
    gate: &'a DrainGate,
    claim: MutexGuard<'a, ()>,
    phase: PhantomData<Phase>,
}

impl<'a> GateControl<'a, GateUnknown> {
    pub(super) fn claim(gate: &'a DrainGate) -> Self {
        Self {
            gate,
            claim: gate.control.lock(),
            phase: PhantomData,
        }
    }
    pub(super) fn try_claim(gate: &'a DrainGate) -> Option<Self> {
        Some(Self {
            gate,
            claim: gate.control.try_lock()?,
            phase: PhantomData,
        })
    }
}

impl<'a, Phase> GateControl<'a, Phase> {
    /// Seals the gate so that it refuses new permits. Existing permits are unaffected.
    pub fn seal(self) -> GateControl<'a, GateSealed> {
        self.gate.seal();
        GateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        }
    }
}

impl<'a> GateControl<'a, GateUnknown> {
    /// Open-gate idle observation only; this does not produce a drained
    /// capability and cannot authorize reopening or allocation reclamation.
    pub fn wait_idle(self) -> Self {
        self.gate.wait_until_idle(&self.claim);
        self
    }

    /// Bounded counterpart to [`Self::wait_idle`]. Returns whether the gate
    /// was observed idle before `timeout` elapsed.
    pub fn wait_idle_timeout(self, timeout: std::time::Duration) -> (Self, bool) {
        let idle = self.gate.wait_until_idle_timeout(&self.claim, timeout);
        (self, idle)
    }

    /// Recognizes sealed admission, retaining the claim while waiting for the
    /// final notification tail. Unlike [`Self::try_drained`] this may wait for releases.
    pub fn wait_if_sealed(self) -> Result<GateControl<'a, GateDrained>, Self> {
        if !self.gate.is_sealed() {
            return Err(self);
        }
        self.gate.wait_until_idle(&self.claim);
        Ok(GateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }

    /// Returns a drained capability without waiting if the gate is sealed and
    /// no permit is outstanding; otherwise returns the control unchanged.
    pub fn try_drained(self) -> Result<GateControl<'a, GateDrained>, Self> {
        if !self.gate.is_sealed() || !self.gate.try_wait_until_idle() {
            return Err(self);
        }
        Ok(GateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }

    /// Attempts to seal the gate without waiting if no permit is currently held.
    pub fn try_seal_if_idle(self) -> Result<GateControl<'a, GateSealed>, Self> {
        if !self.gate.try_seal_if_idle() {
            return Err(self);
        }
        Ok(GateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }
}

impl<'a> GateControl<'a, GateSealed> {
    /// Waits until every permit admitted before the seal has been released.
    pub fn wait(self) -> GateControl<'a, GateDrained> {
        self.gate.wait_until_idle(&self.claim);
        GateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        }
    }

    /// Waits up to `timeout` for every permit admitted before the seal to be
    /// released, returning `Err(self)` if permits are still active when the
    /// timeout expires.
    pub fn wait_timeout(
        self,
        timeout: std::time::Duration,
    ) -> Result<GateControl<'a, GateDrained>, Self> {
        if !self.gate.wait_until_idle_timeout(&self.claim, timeout) {
            return Err(self);
        }
        Ok(GateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }

    /// Returns a drained capability if no permit is outstanding; otherwise
    /// returns the control unchanged without waiting.
    pub fn try_wait(self) -> Result<GateControl<'a, GateDrained>, Self> {
        if !self.gate.try_wait_until_idle() {
            return Err(self);
        }
        Ok(GateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }
}

impl<'a> GateControl<'a, GateDrained> {
    /// Reopens the drained gate so that it admits permits again.
    pub fn reopen(self) -> GateControl<'a, GateOpen> {
        self.gate
            .reopen()
            .unwrap_or_else(|_| crate::invariant::fail_stop());
        GateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        }
    }
}

#[must_use = "retain exclusive management until the transition is complete"]
/// Exclusive management of a [`StripedDrainGate`], tracking the gate phase in its type.
///
/// The striped counterpart of [`GateControl`].
pub struct StripedGateControl<'a, Phase, const N: usize = DEFAULT_STRIPE_COUNT> {
    gate: &'a StripedDrainGate<N>,
    claim: MutexGuard<'a, ()>,
    phase: PhantomData<Phase>,
}

impl<'a, const N: usize> StripedGateControl<'a, GateUnknown, N> {
    pub(super) fn claim(gate: &'a StripedDrainGate<N>) -> Self {
        Self {
            gate,
            claim: gate.control.lock(),
            phase: PhantomData,
        }
    }
    pub(super) fn try_claim(gate: &'a StripedDrainGate<N>) -> Option<Self> {
        Some(Self {
            gate,
            claim: gate.control.try_lock()?,
            phase: PhantomData,
        })
    }
}

impl<'a, Phase, const N: usize> StripedGateControl<'a, Phase, N> {
    /// Seals every stripe so that the gate refuses new permits. Existing permits are unaffected.
    pub fn seal(self) -> StripedGateControl<'a, GateSealed, N> {
        self.gate.seal();
        StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        }
    }
}

impl<'a, const N: usize> StripedGateControl<'a, GateUnknown, N> {
    /// Observes each stripe idle, not necessarily at the same instant while
    /// admission remains open. Does not authorize reclamation or reopen.
    pub fn wait_idle(self) -> Self {
        self.gate.wait_until_idle(&self.claim);
        self
    }

    /// Bounded counterpart to [`Self::wait_idle`]. Returns whether all stripes
    /// were observed idle before `timeout` elapsed.
    pub fn wait_idle_timeout(self, timeout: std::time::Duration) -> (Self, bool) {
        let idle = self.gate.wait_until_idle_timeout(&self.claim, timeout);
        (self, idle)
    }

    /// Waits for the drain if the gate is sealed; otherwise returns the control unchanged.
    pub fn wait_if_sealed(self) -> Result<StripedGateControl<'a, GateDrained, N>, Self> {
        if !self.gate.is_sealed() {
            return Err(self);
        }
        self.gate.wait_until_idle(&self.claim);
        Ok(StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }

    /// Returns a drained capability without waiting if the gate is sealed and
    /// no permit is outstanding; otherwise returns the control unchanged.
    pub fn try_drained(self) -> Result<StripedGateControl<'a, GateDrained, N>, Self> {
        if !self.gate.is_sealed() || !self.gate.try_wait_until_idle() {
            return Err(self);
        }
        Ok(StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }

    // Reserve both gate locks before committing a polled rotation. Keeping
    // the notification guard through reopen eliminates a blocking re-lock.
    pub(crate) fn try_prepare_reopen(self) -> Option<PreparedStripedReopen<'a, N>> {
        let notification = self.gate.idle.lock.try_lock()?;
        if !self.gate.is_sealed() || !self.gate.observe_stripes_idle(&notification) {
            return None;
        }
        Some(PreparedStripedReopen {
            control: self,
            notification,
        })
    }

    pub(crate) fn try_seal(self) -> Option<StripedGateControl<'a, GateSealed, N>> {
        let notification = self.gate.idle.lock.try_lock()?;
        self.gate.seal_locked(&notification);
        Some(StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }

    /// Attempts to seal all stripes without waiting for readers or locks.
    /// When a stripe is busy, earlier stripes that were sealed reopen before
    /// return. Admissions racing that partial seal may observe rejection.
    pub fn try_seal_if_idle(self) -> Result<StripedGateControl<'a, GateSealed, N>, Self> {
        if !self.gate.try_seal_if_idle() {
            return Err(self);
        }
        Ok(StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }
}

impl<'a, const N: usize> StripedGateControl<'a, GateSealed, N> {
    /// Waits until every permit admitted before the seal has been released.
    pub fn wait(self) -> StripedGateControl<'a, GateDrained, N> {
        self.gate.wait_until_idle(&self.claim);
        StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        }
    }

    /// Waits up to `timeout` for every permit admitted before the seal to be
    /// released, returning `Err(self)` if permits are still active when the
    /// timeout expires.
    pub fn wait_timeout(
        self,
        timeout: std::time::Duration,
    ) -> Result<StripedGateControl<'a, GateDrained, N>, Self> {
        if !self.gate.wait_until_idle_timeout(&self.claim, timeout) {
            return Err(self);
        }
        Ok(StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }

    /// Returns a drained capability if no permit is outstanding; otherwise
    /// returns the control unchanged without waiting.
    pub fn try_wait(self) -> Result<StripedGateControl<'a, GateDrained, N>, Self> {
        if !self.gate.try_wait_until_idle() {
            return Err(self);
        }
        Ok(StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        })
    }
}

impl<'a, const N: usize> StripedGateControl<'a, GateDrained, N> {
    /// Reopens the drained gate so that it admits permits again.
    pub fn reopen(self) -> StripedGateControl<'a, GateOpen, N> {
        self.gate
            .reopen()
            .unwrap_or_else(|_| crate::invariant::fail_stop());
        StripedGateControl {
            gate: self.gate,
            claim: self.claim,
            phase: PhantomData,
        }
    }
}

#[must_use = "retain the prepared reopen until publication"]
pub(crate) struct PreparedStripedReopen<'a, const N: usize> {
    notification: MutexGuard<'a, ()>,
    control: StripedGateControl<'a, GateUnknown, N>,
}

impl<const N: usize> PreparedStripedReopen<'_, N> {
    pub(crate) fn reopen(self) {
        self.control
            .gate
            .reopen_locked(&self.notification)
            .unwrap_or_else(|_| crate::invariant::fail_stop());
    }
}

/// Lifetime-erased permit for an explicitly owner-managed gate. It can only be
/// constructed through an unsafe lifetime contract; there is no safe borrowed
/// permit conversion which erases its lifetime.
#[must_use = "retain the detached permit until the admitted work completes"]
#[derive(Debug)]
pub struct DetachedDrainPermit {
    gate: NonNull<DrainGate>,
}

impl DetachedDrainPermit {
    #[inline]
    pub(super) unsafe fn acquire(gate: &DrainGate) -> Result<Self, Sealed> {
        gate.counter.try_acquire()?;
        Ok(Self {
            gate: NonNull::from(gate),
        })
    }
    #[inline]
    /// Releases the permit. Equivalent to dropping it.
    pub fn release(self) {
        drop(self);
    }
}

impl Drop for DetachedDrainPermit {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: acquisition's owner-lifetime contract retains this gate
        // through the complete release/notification tail.
        unsafe { DrainGate::release_owned(self.gate) };
    }
}

// SAFETY: the gate is synchronized; its owner-lifetime contract holds across threads.
unsafe impl Send for DetachedDrainPermit {}
// SAFETY: shared references never release or mutate the permit capability.
unsafe impl Sync for DetachedDrainPermit {}

#[must_use = "retain the detached permit until the admitted work completes"]
#[derive(Debug)]
/// Lifetime-erased permit for an explicitly owner-managed striped gate.
///
/// The striped counterpart of [`DetachedDrainPermit`]; it can only be
/// constructed through an unsafe lifetime contract.
pub struct DetachedStripedDrainPermit<const N: usize = DEFAULT_STRIPE_COUNT> {
    gate: NonNull<StripedDrainGate<N>>,
    stripe: usize,
}

impl<const N: usize> DetachedStripedDrainPermit<N> {
    pub(super) fn from_admitted(gate: NonNull<StripedDrainGate<N>>, stripe: usize) -> Self {
        Self { gate, stripe }
    }

    #[inline]
    pub(super) unsafe fn acquire(
        gate: &StripedDrainGate<N>,
        stripe: usize,
    ) -> Result<Self, Sealed> {
        gate.counter(stripe).try_acquire()?;
        Ok(Self {
            gate: NonNull::from(gate),
            stripe,
        })
    }
    #[inline]
    /// Releases the permit. Equivalent to dropping it.
    pub fn release(self) {
        drop(self);
    }
}

impl<const N: usize> Drop for DetachedStripedDrainPermit<N> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: acquisition binds the count to this exact live gate/stripe,
        // retained by its owner through the final notification tail.
        unsafe { StripedDrainGate::release_owned(self.gate, self.stripe) };
    }
}

// SAFETY: release is synchronized and acquisition's lifetime contract is thread-independent.
unsafe impl<const N: usize> Send for DetachedStripedDrainPermit<N> {}
// SAFETY: shared references cannot consume the permit or release its count.
unsafe impl<const N: usize> Sync for DetachedStripedDrainPermit<N> {}

impl<Phase> std::fmt::Debug for GateControl<'_, Phase> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("GateControl")
            .field("phase", &std::any::type_name::<Phase>())
            .field("gate", self.gate)
            .finish_non_exhaustive()
    }
}

impl<Phase, const N: usize> std::fmt::Debug for StripedGateControl<'_, Phase, N> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("StripedGateControl")
            .field("phase", &std::any::type_name::<Phase>())
            .field("gate", self.gate)
            .finish_non_exhaustive()
    }
}
