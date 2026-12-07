//! GOAL Internal Representation.
use crate::ee;

/// Virtual register ID used in the IR.
#[derive(Clone, Copy)]
pub struct VRegId(pub u32);

impl VRegId {
    pub fn index(&self) -> usize {
        self.0 as usize
    }
}

/// The register allocator handles only GPR/FPRs, and appears to
/// work over both of them at the same time.
#[derive(Clone, Copy, PartialEq)]
pub enum RegKind {
    Gpr,
    Fpr,
}

/// Definition of a virtual register.
pub struct VRegDef {
    pub kind: RegKind,
    /// by default, the allocator may assign different
    /// registers to the same vreg, but the user can
    /// disable this feature if desired.
    // pub single_web: bool,
    pub debug_name: String,
}

/// Register identifier for IR.
#[derive(Default)]
pub enum IrReg {
    VReg(VRegId),
    Hreg(ee::Register),
    #[default]
    None,
}