//! Non-poisoning synchronization primitives backed by `parking_lot`.

pub(crate) use parking_lot::{Condvar, Mutex, MutexGuard};
