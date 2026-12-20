//! Values produced by the GOAL frontend.
use crate::ee::Register;
use crate::intern::SymId;
use crate::ir::{IrReg, StackSlot, StaticData, VRegId};
use crate::scheme_object::{KeywordParam, Object, StringId, Symbol};
use crate::type_system::TypeSpecId;

pub struct Val {
    pub ty: TypeSpecId,
    pub kind: ValKind,
}

pub struct Index {
    pub value: Val,
    pub stride: i32,
    pub inline: bool,
}

pub enum ValKind {
    None,
    Constant(Constant),
    /// A lexical place, assignable with set!. A temporary is just a value.
    Local(VRegId),
    Stack { slot: StackSlot, element: TypeSpecId },
    Reg(VRegId),
    Hreg(Register),
    EmptyList,
    Symbol(SymId),
    String(StringId),
    Global(SymId),
    /// A lambda that has not been compiled yet: it is either applied in place or lowered.
    Lambda(Box<Lambda>),
    /// A compiled function, with the keyword parameters its callers need.
    Function {
        id: usize,
        keywords: Vec<KeywordParam>,
        inline: Option<Box<InlineFunction>>,
    },
    Method(Box<Val>, Vec<KeywordParam>),
    // base + sum(index * stride) + offset, in source order.
    Offset {
        base: Box<Val>,
        indices: Vec<Index>,
        // A field at offset zero still has a displacement. A bare index has none.
        offset: Option<i32>,
    },
    // The element type determines memory width. Val.ty is the type after loading.
    Deref { addr: Box<Val>, element: TypeSpecId },
    Static(Box<StaticData>),
    Quadword(u128),
}

/// A compile-time number. Integers are 64-bit patterns: the type says if they are signed.
#[derive(Clone, Copy)]
pub enum Constant {
    Int(i64),
    Float(f32),
}

#[derive(Default)]
pub struct LambdaParameters {
    /// All parameters in register order, including the trailing keyword parameters.
    pub all: Vec<(Symbol, Option<TypeSpecId>)>,
    pub keywords: Vec<KeywordParam>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum InlineMode {
    Preferred,
    Allowed,
}

#[derive(Clone)]
pub struct InlineFunction {
    pub mode: InlineMode,
    pub owner: Option<SymId>,
    pub ty: TypeSpecId,
    pub params: Vec<Symbol>,
    pub body: Object,
}

#[derive(Default)]
pub struct LambdaDeclarations {
    pub segment: usize,
    pub inline: Option<InlineMode>,
    pub asm_func: bool,
    pub no_gp: bool,
    pub stack_reg: bool,
}

pub struct Lambda {
    pub declarations: LambdaDeclarations,
    pub name: Option<SymId>,
    pub behavior: Option<SymId>,
    pub method_type: Option<SymId>,
    pub params: LambdaParameters,
    pub body: Object,
}

impl Val {
    pub fn new(ty: TypeSpecId, kind: ValKind) -> Self {
        Self { ty, kind }
    }

    pub fn reg(ty: TypeSpecId, reg: VRegId) -> Self {
        Self::new(ty, ValKind::Reg(reg))
    }

    pub fn is_settable(&self) -> bool {
        matches!(
            self.kind,
            ValKind::Local(_)
                | ValKind::Stack { .. }
                | ValKind::Hreg(_)
                | ValKind::Global(_)
                | ValKind::Deref { .. }
        )
    }

    pub fn in_reg(ty: TypeSpecId, reg: IrReg) -> Self {
        match reg {
            IrReg::VReg(reg) => Self::reg(ty, reg),
            IrReg::Hreg(reg) => Self::new(ty, ValKind::Hreg(reg)),
            IrReg::None => unreachable!(),
        }
    }

    pub fn indexed(mut self, index: Index) -> ValKind {
        if let ValKind::Offset { indices, .. } = &mut self.kind {
            indices.push(index);
            return self.kind;
        }
        ValKind::Offset {
            base: Box::new(self),
            indices: vec![index],
            offset: None,
        }
    }

    pub fn displaced(mut self, delta: i32) -> ValKind {
        if let ValKind::Offset { offset, .. } = &mut self.kind
            && let Some(sum) = offset.unwrap_or(0).checked_add(delta)
        {
            *offset = Some(sum);
            return self.kind;
        }
        ValKind::Offset {
            base: Box::new(self),
            indices: Vec::new(),
            offset: Some(delta),
        }
    }

    pub fn integer(&self) -> Option<i64> {
        match self.kind {
            ValKind::Constant(Constant::Int(n)) => Some(n),
            _ => None,
        }
    }
}
