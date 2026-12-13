//! Values produced by the GOAL frontend.
use crate::intern::SymId;
use crate::ir::VRegId;
use crate::scheme_object::{Object, Symbol};
use crate::type_system::TypeSpecId;

pub struct Val {
    pub ty: TypeSpecId,
    pub kind: ValKind,
}

pub enum ValKind {
    None,
    Constant(Constant),
    Reg { reg: VRegId, settable: bool },
    Symbol(SymId),
    Global(SymId),
    Lambda(Box<Lambda>),
    // Address, Deref, Bitfield, Static
}

pub enum Constant {
    Integer(i64),
    Unsigned(u64),
    Float(f32),
}

pub struct Lambda {
    pub name: Option<SymId>,
    pub params: Vec<(Symbol, Option<TypeSpecId>)>,
    pub body: Object,
}

impl Val {
    pub fn new(ty: TypeSpecId, kind: ValKind) -> Self {
        Self { ty, kind }
    }

    pub fn reg(ty: TypeSpecId, reg: VRegId, settable: bool) -> Self {
        Self {
            ty,
            kind: ValKind::Reg { reg, settable },
        }
    }

    pub fn is_settable(&self) -> bool {
        match self.kind {
            ValKind::Global(_) => true,
            ValKind::Reg { settable, .. } => settable,
            _ => false,
        }
    }
}
