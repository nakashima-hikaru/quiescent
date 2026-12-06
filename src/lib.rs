//! Admission gates, drain barriers, and ownership primitives for shutting
//! concurrent subsystems down without losing in-flight work.
//!
//! The central pattern is *seal, drain, then tear down*: new work is refused,
//! every admitted operation finishes, and only then is shared state destroyed.
//!
//! - [`drain_gate`] and [`operation_gate`] admit work until sealed and let a
//!   coordinator wait for every permit to return.
//! - [`rotating_read_domain`] runs a grace-period callback between two reader
//!   generations.
//! - [`service_slot`] publishes a lazily built service to readers and recovers
//!   its owner only after they have drained.
//! - [`published_owner`], [`rollback`] and [`thread_affine`] keep allocation,
//!   cleanup and thread ownership explicit across those transitions.
//! - [`quota`] is a bounded permit counter, and [`panic`](mod@panic) contains caught
//!   panics without running arbitrary payload destructors.
//!
//! Internal accounting violations are fail-stop: the process aborts instead of
//! continuing with corrupted state.
//!
//! [`rotating_read_domain::RetirementStorage`] is implemented for `Vec`, and
//! for `smallvec::SmallVec` when the optional `smallvec` feature is enabled.
//!
//! # Crate features
//!
//! - `smallvec`: implements [`rotating_read_domain::RetirementStorage`] for
//!   `smallvec::SmallVec` (opt-in public dependency on `smallvec` 1.x).
//!
//! The crate has no platform-specific dependencies. It was extracted from the
//! [`xlfn`](https://crates.io/crates/xlfn) Excel add-in framework. Several
//! protocols are modeled and checked with Verus in the `verification/verus`
//! directory of the source repository.

#![deny(unsafe_code)]
#![warn(missing_docs)]

#[allow(
    unsafe_code,
    reason = "striped drain counter acquires and seals per-stripe reader scopes"
)]
pub mod drain_gate;
mod invariant;
pub mod operation_gate;
pub mod panic;
pub mod published_owner;
pub mod quota;
#[allow(
    unsafe_code,
    reason = "rollback drop guard destroys uninitialized/moved host state"
)]
pub mod rollback;
pub mod rotating_read_domain;
mod sealable_counter;
#[allow(
    unsafe_code,
    reason = "service slot synchronizes aligned storage initialization and destruction"
)]
pub mod service_slot;
mod sync;
pub mod thread_affine;

pub use drain_gate::{DrainGate, StripedDrainGate};
pub use operation_gate::OperationGate;
pub use panic::{CaughtPanic, catch_no_unwind, contain_panic};
pub use published_owner::PublishedOwner;
pub use quota::Quota;
pub use rollback::{Rollback, RollbackGuard};
pub use rotating_read_domain::{RotatingReadDomain, RotatingRetirementDomain};
pub use service_slot::{GenerationServiceSlot, ReplaceableServiceSlot};
pub use thread_affine::ThreadAffineSlot;

/// Compiles and runs the README examples as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;
