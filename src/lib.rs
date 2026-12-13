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
mod project;
mod definition;
mod frontend;
mod deftype;
mod type_system;
pub mod compiler;
// mod regalloc_debug;

pub mod goos;
mod val;
mod codegen;
