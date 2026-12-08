// TODO: remove
#![allow(dead_code)]
mod objectfile;
pub use objectfile::*;
pub use ee::*;

mod ee;
mod intern;
mod scheme_object;
mod read;
mod allegro_hash_table;
mod regalloc;
mod containers;
mod ir;
mod regalloc_debug;

pub mod goos;
