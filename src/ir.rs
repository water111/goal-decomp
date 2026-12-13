//! GOAL Internal Representation.
use crate::ee::{self, Gpr};
use crate::intern::SymId;

#[rustfmt::skip]
pub const ARG_REGS: [Gpr; 8] = [
    Gpr::A0, Gpr::A1, Gpr::A2, Gpr::A3, Gpr::T0, Gpr::T1, Gpr::T2, Gpr::T3,
];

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
    pub single_web: bool,
    pub debug_name: String,
}

/// Register identifier for IR.
#[derive(Default, Clone)]
pub enum IrReg {
    VReg(VRegId),
    Hreg(ee::Register),
    #[default]
    None,
}

#[derive(Default)]
pub struct Function {
    pub name: Option<SymId>,
    pub regs: Vec<VRegDef>,
    pub code: Vec<Ir>,
}

pub enum Ir {
    Copy(IrReg, IrReg),
    // TODO: consider moving integer generation into the frontend and use asm.
    Integer(VRegId, i16),
    Symbol(VRegId, SymId),
    LoadGlobal(VRegId, SymId),
    StoreGlobal(SymId, VRegId),
    FunctionHi(VRegId, usize),
    FunctionLo(VRegId, VRegId),
    // TODO: consider if this can be consolidated with other loads?
}
