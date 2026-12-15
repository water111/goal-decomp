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
    pub wide: bool,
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

#[derive(Clone, Copy)]
pub struct LabelId(usize);

pub enum BranchCondition {
    Always,
    Truthy(IrReg),
    Falsy(IrReg),
    Zero(VRegId),
    Nonzero(VRegId),
    Eq(VRegId, VRegId),
    Ne(VRegId, VRegId),
    GtZero(VRegId),
    GeZero(VRegId),
    LtZero(VRegId),
}

#[derive(Default)]
pub struct Function {
    pub segment: usize,
    pub name: Option<SymId>,
    pub regs: Vec<VRegDef>,
    pub code: Vec<Ir>,
    labels: Vec<Option<usize>>,
}

impl Function {
    pub fn new_label(&mut self) -> LabelId {
        let id = LabelId(self.labels.len());
        self.labels.push(None);
        id
    }

    pub fn bind_label(&mut self, label: LabelId) {
        self.bind_label_at(label, self.code.len());
    }

    pub fn bind_label_at(&mut self, label: LabelId, pos: usize) {
        assert!(self.labels[label.0].is_none());
        self.labels[label.0] = Some(pos);
    }

    pub fn label_pos(&self, label: LabelId) -> usize {
        self.labels[label.0].expect("unbound label")
    }
}

pub enum AsmOperand {
    VReg(VRegId),
    Ee(ee::Operand),
}

impl IrReg {
    pub fn operand(self) -> AsmOperand {
        match self {
            Self::VReg(reg) => AsmOperand::VReg(reg),
            Self::Hreg(reg) => AsmOperand::Ee(ee::Operand::Register(reg)),
            Self::None => unreachable!(),
        }
    }
}

pub fn gpr(reg: Gpr) -> AsmOperand {
    AsmOperand::Ee(ee::Operand::Register(ee::gprr(reg)))
}

#[derive(Clone, Copy)]
pub enum Address {
    Function(usize),
    Data(usize),
}

pub enum DataLink {
    Type(SymId, u8),
    Symbol(SymId),
    Pointer(Address),
}

pub struct StaticData {
    pub segment: usize,
    pub tag: u8,
    pub bytes: Vec<u8>,
    pub links: Vec<(u32, DataLink)>,
}

pub enum Ir {
    Align(u32),
    Copy(IrReg, IrReg),
    CopyNoCoalesce(IrReg, IrReg),
    Asm(ee::Opcode, Box<[AsmOperand]>),
    Branch {
        condition: BranchCondition,
        target: LabelId,
        likely: bool,
    },
    Call(u8),
    Integer(VRegId, i64),
    Float(VRegId, f32),
    Symbol(VRegId, SymId),
    Static(VRegId, usize),
    LoadGlobal(VRegId, SymId),
    StoreGlobal(SymId, IrReg),
    AddressHi(VRegId, Address),
    AddressLo(VRegId, VRegId),
    // TODO: consider if this can be consolidated with other loads?
}

impl Ir {
    pub fn forced_move(dst: VRegId, src: IrReg, wide: bool) -> Self {
        let op = if wide { ee::Opcode::Por } else { ee::Opcode::Or };
        Ir::Asm(op, [AsmOperand::VReg(dst), src.operand(), gpr(Gpr::R0)].into())
    }

    pub fn nop() -> Self {
        let zero = AsmOperand::Ee(ee::Operand::Immediate(ee::Immediate::ShiftAmount(0)));
        Ir::Asm(ee::Opcode::Sll, [gpr(Gpr::R0), gpr(Gpr::R0), zero].into())
    }
}
