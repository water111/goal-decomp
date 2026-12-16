//! Values produced by the GOAL frontend.
use crate::ee::Register;
use crate::intern::SymId;
use crate::ir::{StaticData, VRegId};
use crate::scheme_object::{KeywordParam, Object, StringId, Symbol};
use crate::type_system::TypeSpecId;

pub struct Val {
    pub ty: TypeSpecId,
    pub kind: ValKind,
}

pub enum ValKind {
    None,
    Constant(Constant),
    Reg { reg: VRegId, settable: bool },
    Hreg(Register),
    EmptyList,
    Symbol(SymId),
    String(StringId),
    Global(SymId),
    Lambda(Box<Lambda>),
    Method(Box<Val>, Vec<KeywordParam>),
    Offset {
        base: Option<Box<Val>>,
        index: Option<Box<Val>>,
        scale: i32,
        offset: i32,
    },
    // The element type determines memory width. Val.ty is the type after loading.
    Deref { addr: Box<Val>, element: TypeSpecId },
    Static(Box<StaticData>),
    Quadword(u128),
}

pub enum Constant {
    Integer(i64),
    Unsigned(u64),
    Float(f32),
}

#[derive(Default)]
pub struct LambdaParameters {
    /// All parameters in register order, including the trailing keyword parameters.
    pub all: Vec<(Symbol, Option<TypeSpecId>)>,
    pub keywords: Vec<KeywordParam>,
}

#[derive(Default)]
pub struct LambdaDeclarations {
    pub segment: usize,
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

    pub fn reg(ty: TypeSpecId, reg: VRegId, settable: bool) -> Self {
        Self {
            ty,
            kind: ValKind::Reg { reg, settable },
        }
    }

    pub fn scaled(mut self, factor: i32) -> ValKind {
        if let ValKind::Offset { base, index, scale, offset } = &mut self.kind
            && (base.is_none() || index.is_none())
            && let Some(product) = scale.checked_mul(factor)
            && let Some(delta) = offset.checked_mul(factor)
        {
            if base.is_some() {
                *index = base.take();
            }
            *scale = product;
            *offset = delta;
            return self.kind;
        }
        ValKind::Offset {
            base: None,
            index: Some(Box::new(self)),
            scale: factor,
            offset: 0,
        }
    }

    pub fn indexed(mut self, index: Val, scale: i32, offset: i32) -> ValKind {
        if let ValKind::Offset {
            index: slot @ None,
            scale: stride,
            offset: displacement,
            ..
        } = &mut self.kind
            && let Some(sum) = displacement.checked_add(offset)
        {
            *slot = Some(Box::new(index));
            *stride = scale;
            *displacement = sum;
            return self.kind;
        }
        ValKind::Offset {
            base: Some(Box::new(self)),
            index: Some(Box::new(index)),
            scale,
            offset,
        }
    }

    pub fn displaced(mut self, delta: i32) -> ValKind {
        if let ValKind::Offset { offset, .. } = &mut self.kind
            && let Some(sum) = offset.checked_add(delta)
        {
            *offset = sum;
            return self.kind;
        }
        ValKind::Offset {
            base: Some(Box::new(self)),
            index: None,
            scale: 1,
            offset: delta,
        }
    }

    pub fn integer(&self) -> Option<i64> {
        match self.kind {
            ValKind::Constant(Constant::Integer(n)) => Some(n),
            ValKind::Constant(Constant::Unsigned(n)) => Some(n as i64),
            _ => None,
        }
    }

    pub fn is_settable(&self) -> bool {
        match self.kind {
            ValKind::Global(_) | ValKind::Deref { .. } => true,
            ValKind::Reg { settable, .. } => settable,
            _ => false,
        }
    }
}
