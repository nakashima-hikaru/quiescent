// module: kernel/rotating_read_domain
use super::RotatingRetirementDomain;
use std::sync::Mutex;
fn invalid(_: &RotatingRetirementDomain<Mutex<Vec<usize>>, 1>) {} // error: E0277
