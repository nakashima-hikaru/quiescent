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
//! [`rotating_read_domain::RetirementStorage`] is implemented for `Vec` and
//! [`smallvec::SmallVec`], so `smallvec` 1.x is a public dependency.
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

/// Compiles and runs the README examples as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;
