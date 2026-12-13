//! This file implements the compiler's frontend, the framework used to compile functions.

use crate::codegen::Codegen;
use crate::definition::{DefKey, DefinitionContext};
use crate::ee::{Gpr, Immediate, Opcode, Operand, gprr};
use crate::goos::Goos;
use crate::intern::{SymId, sym};
use crate::ir::AsmOperand::{Ee, VReg};
use crate::ir::{BranchCondition, Function, Ir, IrReg, RegKind, VRegDef, VRegId, gpr};
use crate::read::SpanRef;
use crate::scheme_object::{Error, ListIterator, Object, Symbol, Value, it};
use crate::type_system::{Array, TypeKind, TypeSpecId, TypeSpecTable};
use crate::val::{Constant, Lambda, Val, ValKind};
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq)]
enum MathOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Min,
    Max,
}

#[derive(Clone, Copy, PartialEq)]
enum MathMode {
    Float,
    Int,
    Uint,
}

impl MathMode {
    fn reg_kind(self) -> RegKind {
        match self {
            Self::Float => RegKind::Fpr,
            Self::Int | Self::Uint => RegKind::Gpr,
        }
    }
}

type Scope = BTreeMap<Symbol, (VRegId, TypeSpecId)>;

#[derive(Default)]
struct FunctionEnv {
    function: Function,
    scopes: Vec<Scope>,
}

pub(crate) struct FileCompiler<'a> {
    pub goos: &'a mut Goos,
    pub specs: &'a mut TypeSpecTable,
    pub defs: DefinitionContext<'a>,
    current: FunctionEnv,
    functions: Vec<Function>,
    emit_enabled: bool,
    depth: usize,
    macro_site: Option<SpanRef>,
}

impl<'a> FileCompiler<'a> {
    pub fn new(
        goos: &'a mut Goos,
        specs: &'a mut TypeSpecTable,
        defs: DefinitionContext<'a>,
    ) -> Self {
        Self {
            goos,
            specs,
            defs,
            current: FunctionEnv::default(),
            functions: Vec::new(),
            emit_enabled: true,
            depth: 0,
            macro_site: None,
        }
    }

    pub fn compile_file(
        &mut self,
        code: Object,
        name: &str,
        cg: &Codegen,
    ) -> Result<Vec<u8>, Error> {
        let result = self.compile_body(code, false)?;
        self.finish_function(result, code)?;
        cg.generate(name, &self.goos.st, &self.current.function, &self.functions)
            .map_err(|e| code.err(e))
    }

    fn simple_val(&mut self, ty: &str, kind: ValKind) -> Val {
        Val::new(self.specs.simple(self.goos.st.intern(ty)), kind)
    }

    fn none(&mut self) -> Val {
        self.simple_val("none", ValKind::None)
    }

    fn compile_body(&mut self, body: Object, statement_position: bool) -> Result<Val, Error> {
        let mut forms = it(body);
        let mut result = self.none();
        while let Some(form) = forms.next(&self.goos.heap) {
            result = self.compile_form(form?, statement_position || !forms.ended())?;
        }
        Ok(result)
    }

    fn compile_form(&mut self, mut form: Object, statement_position: bool) -> Result<Val, Error> {
        form.span = form.span.or(self.macro_site);
        if self.depth >= 64 {
            return Err(form.err("compilation depth limit exceeded"));
        }
        self.depth += 1;
        let result = match form.value {
            Value::SInteger(n) => {
                Ok(self.simple_val("int", ValKind::Constant(Constant::Integer(n))))
            }
            Value::UInteger(n) => {
                Ok(self.simple_val("uint", ValKind::Constant(Constant::Unsigned(n))))
            }
            Value::Float(n) => {
                Ok(self.simple_val("float", ValKind::Constant(Constant::Float(n as f32))))
            }
            Value::Symbol(sym) => self.compile_symbol(form, sym, statement_position),
            Value::Pair(_) => self.compile_pair(form, statement_position),
            _ => Err(form.err("unsupported form")),
        };
        self.depth -= 1;
        result
    }

    fn compile_quote(&mut self, mut args: ListIterator) -> Result<Val, Error> {
        let [name] = args.collect_exact(&self.goos.heap)?;
        Ok(self.simple_val("symbol", ValKind::Symbol(name.symi_e()?)))
    }

    fn compile_symbol(
        &mut self,
        form: Object,
        sym: Symbol,
        statement_position: bool,
    ) -> Result<Val, Error> {
        for scope in self.current.scopes.iter().rev() {
            if let Some(&(reg, ty)) = scope.get(&sym) {
                return Ok(Val::reg(ty, reg, true));
            }
        }
        let name = form.symi_e()?;
        if matches!(name, sym!("#t") | sym!("#f")) {
            return Ok(self.simple_val("symbol", ValKind::Symbol(name)));
        }
        let at = form.span_e()?;
        if let Some(value) = self.defs.try_lookup_constant(name, at) {
            return self.compile_form(value, statement_position);
        }
        let ty = self.defs.lookup_global(name, at)?;
        Ok(Val::new(ty, ValKind::Global(name)))
    }

    fn compile_pair(&mut self, form: Object, statement_position: bool) -> Result<Val, Error> {
        let mut args = it(form);
        let head = args.next_e(&self.goos.heap)?;
        if matches!(head.value, Value::Pair(_)) {
            let ValKind::Lambda(lambda) = self.compile_form(head, false)?.kind else {
                return Err(head.err("expected a lambda"));
            };
            return self.apply_lambda(*lambda, args, statement_position);
        }
        let op = head.symi_e()?;
        let at = head.span.or(form.span).ok_or("missing source location")?;
        if let Some(id) = self.defs.try_lookup_macro(op, at) {
            let site = form.span.unwrap_or(at);
            let previous = self.macro_site.replace(site);
            let result = self
                .goos
                .expand_macro(id, args.p)
                .and_then(|expanded| self.compile_form(expanded, statement_position));
            self.macro_site = previous;
            return result.map_err(|mut e| {
                e.err.push_str(&format!(
                    "\nwhile expanding {}\n{}",
                    self.goos.st.lookup(op),
                    self.goos.reader.format_err_span(&Some(site))
                ));
                e.loc = e.loc.or(Some(site));
                e
            });
        }
        match op {
            sym!("deftype") => self.deftype(args)?,
            sym!("deftype-extern") => self.deftype_extern(args)?,
            sym!("define-extern") => {
                let [name, spec] = args.collect_exact(&self.goos.heap)?;
                let ty = self.parse_typespec(spec)?;
                self.defs
                    .define_global(name.symi_e()?, ty, name.span.unwrap_or(at))?;
            }
            sym!("defenum") => self.defenum(args)?,
            sym!("defconstant") => {
                let [name, value] = args.collect_exact(&self.goos.heap)?;
                self.defs
                    .define_constant(name.symi_e()?, value, name.span.unwrap_or(at))?;
            }
            sym!("defmacro") => {
                let name = args.next_e(&self.goos.heap)?;
                let id = self.goos.make_macro(args.p)?;
                self.defs
                    .define_macro(name.symi_e()?, id, name.span.unwrap_or(at))?;
            }
            sym!("+") => return self.compile_math(MathOp::Add, form, args),
            sym!("-") => return self.compile_math(MathOp::Sub, form, args),
            sym!("*") => return self.compile_math(MathOp::Mul, form, args),
            sym!("/") => return self.compile_math(MathOp::Div, form, args),
            sym!("mod") | sym!("rem") => return self.compile_math(MathOp::Rem, form, args),
            sym!("min") => return self.compile_math(MathOp::Min, form, args),
            sym!("max") => return self.compile_math(MathOp::Max, form, args),
            sym!("logior") => return self.compile_log(Opcode::Or, form, args),
            sym!("logand") => return self.compile_log(Opcode::And, form, args),
            sym!("logxor") => return self.compile_log(Opcode::Xor, form, args),
            sym!("lognor") => {
                it(args.p).collect_exact::<2>(&self.goos.heap)?;
                return self.compile_log(Opcode::Nor, form, args);
            }
            sym!("lognot") => return self.compile_lognot(form, args),
            sym!("abs") => return self.compile_abs(form, args),
            sym!("ash") => return self.compile_ash(form, args),
            sym!("begin") => return self.compile_body(args.p, statement_position),
            sym!("quote") => return self.compile_quote(args),
            sym!("lambda") => return self.compile_lambda(args),
            sym!("define") => return self.compile_define(args, form, at, statement_position),
            sym!("size-of") => {
                let [name] = args.collect_exact(&self.goos.heap)?;
                let size = self
                    .defs
                    .lookup_type(name.symi_e()?, name.span.unwrap_or(at))?
                    .flag_size();
                return Ok(
                    self.simple_val("int", ValKind::Constant(Constant::Integer(size.into())))
                );
            }
            _ => {
                let ty = self.defs.try_lookup_global(op, at);
                let Some(ty) = ty.filter(|&ty| self.specs.get(ty).base == sym!("function")) else {
                    return self.compile_enum(head, op, at, args);
                };
                let func = self.copy_to_gpr(Val::new(ty, ValKind::Global(op)), head)?;
                let mut values = Vec::new();
                while let Some(arg) = args.next(&self.goos.heap) {
                    let arg = arg?;
                    let value = self.compile_form(arg, false)?;
                    values.push(self.copy_to_gpr(value, arg)?);
                }
                return self.call(func, &values, form, statement_position);
            }
        }
        Ok(self.none())
    }

    fn math_mode(&mut self, ty: TypeSpecId, form: Object) -> Result<MathMode, Error> {
        let name = self.specs.get(ty).base;
        let at = form
            .span
            .or(self.macro_site)
            .ok_or("missing source location")?;
        let value = self
            .defs
            .try_lookup_type_or_parent(name, at)?
            .and_then(|ty| ty.kind.value_type())
            .ok_or_else(|| form.err("expected a number"))?;
        if value.fpr {
            Ok(MathMode::Float)
        } else if !value.integer {
            Err(form.err("expected a number"))
        } else if value.sign_extend {
            Ok(MathMode::Int)
        } else {
            Ok(MathMode::Uint)
        }
    }

    // Read the first operand before compiling later arguments with side effects.
    fn first_math_arg(&mut self, form: Object) -> Result<(Val, MathMode), Error> {
        let val = self.compile_form(form, false)?;
        let mode = self.math_mode(val.ty, form)?;
        if matches!(val.kind, ValKind::Constant(_)) {
            return Ok((val, mode));
        }
        let ty = val.ty;
        let reg = self.to_reg_kind(val, mode.reg_kind(), form)?;
        Ok((Val::reg(ty, reg, false), mode))
    }

    fn fold_coerce(value: Constant, mode: MathMode, form: Object) -> Result<Constant, Error> {
        match (&value, mode) {
            (Constant::Integer(_), MathMode::Int)
            | (Constant::Unsigned(_), MathMode::Uint)
            | (Constant::Float(_), MathMode::Float) => Ok(value),
            _ => Err(form.err("constant numeric coercion is not implemented")),
        }
    }

    fn coerce_math(&mut self, val: Val, mode: MathMode, form: Object) -> Result<Val, Error> {
        if let ValKind::Constant(c) = val.kind {
            let c = Self::fold_coerce(c, mode, form)?;
            return Ok(Val::new(val.ty, ValKind::Constant(c)));
        }
        if self.math_mode(val.ty, form)? != mode {
            return Err(form.err("numeric coercion is not implemented"));
        }
        Ok(val)
    }

    fn fold_math(
        op: MathOp,
        form: Object,
        arg: Object,
        x: &Constant,
        y: &Constant,
    ) -> Result<Constant, Error> {
        let mul_overflow = || form.err("32-bit multiplication overflow");
        let div_overflow = || form.err("32-bit division overflow");
        let zero = || arg.err("division by zero");
        // MULTU and DIVU sign-extend the low word into the 64-bit result.
        let unsigned_result = |op: &str, n: u32| {
            if n > i32::MAX as u32 {
                return Err(form.err(format!("{op} result {n:#x} would be negative on the EE")));
            }
            Ok(u64::from(n))
        };
        let value = match (x, y) {
            (Constant::Integer(x), Constant::Integer(y)) => Constant::Integer(match op {
                MathOp::Min => (*x).min(*y),
                MathOp::Max => (*x).max(*y),
                MathOp::Add => x.wrapping_add(*y),
                MathOp::Sub => x.wrapping_sub(*y),
                MathOp::Mul => {
                    let x = i32::try_from(*x).map_err(|_| mul_overflow())?;
                    let y = i32::try_from(*y).map_err(|_| mul_overflow())?;
                    x.checked_mul(y).ok_or_else(mul_overflow)?.into()
                }
                MathOp::Div | MathOp::Rem => {
                    let x = i32::try_from(*x).map_err(|_| div_overflow())?;
                    let y = i32::try_from(*y).map_err(|_| div_overflow())?;
                    if y == 0 {
                        return Err(zero());
                    }
                    let result = if op == MathOp::Rem {
                        x.checked_rem(y)
                    } else {
                        x.checked_div(y)
                    };
                    result.ok_or_else(div_overflow)?.into()
                }
            }),
            (Constant::Unsigned(x), Constant::Unsigned(y)) => Constant::Unsigned(match op {
                MathOp::Min => (*x).min(*y),
                MathOp::Max => (*x).max(*y),
                MathOp::Add => x.wrapping_add(*y),
                MathOp::Sub => x.wrapping_sub(*y),
                MathOp::Mul => {
                    let x = u32::try_from(*x).map_err(|_| mul_overflow())?;
                    let y = u32::try_from(*y).map_err(|_| mul_overflow())?;
                    unsigned_result("multu", x.checked_mul(y).ok_or_else(mul_overflow)?)?
                }
                MathOp::Div | MathOp::Rem => {
                    let x = u32::try_from(*x).map_err(|_| div_overflow())?;
                    let y = u32::try_from(*y).map_err(|_| div_overflow())?;
                    let result = if op == MathOp::Rem {
                        x.checked_rem(y)
                    } else {
                        x.checked_div(y)
                    };
                    unsigned_result("divu", result.ok_or_else(zero)?)?
                }
            }),
            (Constant::Float(x), Constant::Float(y)) => Constant::Float(match op {
                MathOp::Min => x.min(*y),
                MathOp::Max => x.max(*y),
                MathOp::Add => x + y,
                MathOp::Sub => x - y,
                MathOp::Mul => x * y,
                MathOp::Rem => return Err(form.err("remainder requires integers")),
                MathOp::Div => {
                    if *y == 0.0 {
                        return Err(zero());
                    }
                    let result = x / y;
                    if !result.is_finite() {
                        return Err(div_overflow());
                    }
                    result
                }
            }),
            _ => return Err(arg.err("incompatible arithmetic operands")),
        };
        Ok(value)
    }

    fn compile_negate(&mut self, val: Val, mode: MathMode, form: Object) -> Result<Val, Error> {
        let ty = val.ty;
        if let ValKind::Constant(c) = val.kind {
            let value = match c {
                Constant::Integer(n) => Constant::Integer(n.wrapping_neg()),
                Constant::Unsigned(n) => Constant::Unsigned(n.wrapping_neg()),
                Constant::Float(n) => Constant::Float(-n),
            };
            return Ok(Val::new(ty, ValKind::Constant(value)));
        }
        let (src, _) = self.to_reg(val, form)?;
        let dst = self.new_reg(mode.reg_kind());
        let ir = match mode {
            MathMode::Float => Ir::Asm(Opcode::Negs, [VReg(dst), VReg(src)].into()),
            MathMode::Int | MathMode::Uint => Ir::Asm(
                Opcode::Dsubu,
                [VReg(dst), gpr(Gpr::R0), VReg(src)].into(),
            ),
        };
        self.emit(ir, form)?;
        Ok(Val::reg(ty, dst, false))
    }

    fn compile_math(
        &mut self,
        op: MathOp,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        if matches!(op, MathOp::Div | MathOp::Rem) {
            it(args.p).collect_exact::<2>(&self.goos.heap)?;
        }
        let first = args.next_e(&self.goos.heap)?;
        let (mut result, mode) = self.first_math_arg(first)?;
        if op == MathOp::Sub && args.ended() {
            return self.compile_negate(result, mode, form);
        }
        let ty = result.ty;
        let kind = mode.reg_kind();
        let opcode = match (op, mode) {
            (MathOp::Min, MathMode::Float) => Opcode::Mins,
            (MathOp::Max, MathMode::Float) => Opcode::Maxs,
            (MathOp::Min | MathOp::Max, MathMode::Int) => Opcode::Slt,
            (MathOp::Min | MathOp::Max, MathMode::Uint) => Opcode::Sltu,
            (MathOp::Add, MathMode::Float) => Opcode::Adds,
            (MathOp::Sub, MathMode::Float) => Opcode::Subs,
            (MathOp::Mul, MathMode::Float) => Opcode::Muls,
            (MathOp::Div, MathMode::Float) => Opcode::Divs,
            (MathOp::Add, _) => Opcode::Daddu,
            (MathOp::Sub, _) => Opcode::Dsubu,
            (MathOp::Mul, MathMode::Int) => Opcode::Mult,
            (MathOp::Mul, MathMode::Uint) => Opcode::Multu,
            (MathOp::Rem, MathMode::Float) => return Err(first.err("remainder requires integers")),
            (MathOp::Div | MathOp::Rem, MathMode::Int) => Opcode::Div,
            (MathOp::Div | MathOp::Rem, MathMode::Uint) => Opcode::Divu,
        };
        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            let rhs = self.compile_form(arg, false)?;
            let rhs = self.coerce_math(rhs, mode, arg)?;
            if let (ValKind::Constant(x), ValKind::Constant(y)) = (&result.kind, &rhs.kind) {
                let value = Self::fold_math(op, form, arg, x, y)?;
                result = Val::new(ty, ValKind::Constant(value));
                continue;
            }

            let lhs = self.to_reg_kind(result, kind, first)?;
            let rhs = self.to_reg_kind(rhs, kind, arg)?;
            let dst = self.new_reg(kind);
            if matches!(opcode, Opcode::Slt | Opcode::Sltu) {
                let other = self.new_gpr();
                let test = self.new_gpr();
                // Preserve the initialization of the conditional move's destination.
                self.emit(Ir::CopyNoCoalesce(IrReg::VReg(dst), IrReg::VReg(lhs)), form)?;
                self.copy_reg(other, rhs, form)?;
                self.emit(Ir::Asm(opcode, [VReg(test), VReg(dst), VReg(other)].into()), form)?;
                let mov = if op == MathOp::Min { Opcode::Movz } else { Opcode::Movn };
                self.emit(Ir::Asm(mov, [VReg(dst), VReg(other), VReg(test)].into()), form)?;
            } else if matches!(opcode, Opcode::Div | Opcode::Divu) {
                self.emit(Ir::Asm(opcode, [VReg(lhs), VReg(rhs)].into()), form)?;
                let mov = if op == MathOp::Rem { Opcode::Mfhi } else { Opcode::Mflo };
                self.emit(Ir::Asm(mov, [VReg(dst)].into()), form)?;
            } else {
                self.emit(Ir::Asm(opcode, [VReg(dst), VReg(lhs), VReg(rhs)].into()), form)?;
            }
            result = Val::reg(ty, dst, false);
        }
        Ok(result)
    }

    fn compile_lognot(&mut self, form: Object, mut args: ListIterator) -> Result<Val, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let (input, mode) = self.first_math_arg(arg)?;
        if mode == MathMode::Float {
            return Err(arg.err("expected an integer"));
        }
        let ty = input.ty;
        if let ValKind::Constant(c) = input.kind {
            let value = match c {
                Constant::Integer(n) => Constant::Integer(!n),
                Constant::Unsigned(n) => Constant::Unsigned(!n),
                Constant::Float(_) => unreachable!(),
            };
            return Ok(Val::new(ty, ValKind::Constant(value)));
        }
        let (src, _) = self.to_reg(input, arg)?;
        let dst = self.new_gpr();
        self.emit(Ir::Asm(Opcode::Nor, [VReg(dst), VReg(src), gpr(Gpr::R0)].into()), form)?;
        Ok(Val::reg(ty, dst, false))
    }

    fn compile_log(&mut self, op: Opcode, form: Object, mut args: ListIterator) -> Result<Val, Error> {
        let first = args.next_e(&self.goos.heap)?;
        let (mut result, mode) = self.first_math_arg(first)?;
        if mode == MathMode::Float {
            return Err(first.err("expected an integer"));
        }
        let ty = result.ty;
        let bits = |c: &Constant| match c {
            Constant::Integer(n) => *n as u64,
            Constant::Unsigned(n) => *n,
            Constant::Float(_) => unreachable!(),
        };

        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            let rhs = self.compile_form(arg, false)?;
            if self.math_mode(rhs.ty, arg)? == MathMode::Float {
                return Err(arg.err("expected an integer"));
            }
            if let (ValKind::Constant(x), ValKind::Constant(y)) = (&result.kind, &rhs.kind) {
                let n = match op {
                    Opcode::Or => bits(x) | bits(y),
                    Opcode::And => bits(x) & bits(y),
                    Opcode::Xor => bits(x) ^ bits(y),
                    Opcode::Nor => !(bits(x) | bits(y)),
                    _ => unreachable!(),
                };
                let value = match mode {
                    MathMode::Int => Constant::Integer(n as i64),
                    MathMode::Uint => Constant::Unsigned(n),
                    MathMode::Float => unreachable!(),
                };
                result = Val::new(ty, ValKind::Constant(value));
                continue;
            }
            let (lhs, _) = self.to_reg(result, first)?;
            let (rhs, _) = self.to_reg(rhs, arg)?;
            let dst = self.new_gpr();
            self.emit(Ir::Asm(op, [VReg(dst), VReg(lhs), VReg(rhs)].into()), form)?;
            result = Val::reg(ty, dst, false);
        }
        Ok(result)
    }

    fn compile_abs(&mut self, form: Object, mut args: ListIterator) -> Result<Val, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let (input, mode) = self.first_math_arg(arg)?;
        if mode != MathMode::Int {
            return Err(arg.err("abs requires a signed integer"));
        }
        let ty = input.ty;
        if let ValKind::Constant(Constant::Integer(n)) = input.kind {
            return Ok(Val::new(ty, ValKind::Constant(Constant::Integer(n.wrapping_abs()))));
        }

        let (src, _) = self.to_reg(input, arg)?;
        let dst = self.new_gpr();
        self.copy_reg(dst, src, form)?;
        let done = self.current.function.new_label();
        self.emit(
            Ir::Branch {
                condition: BranchCondition::LtZero(dst),
                target: done,
                likely: true,
            },
            form,
        )?;
        self.emit(
            Ir::Asm(
                Opcode::Dsubu,
                [VReg(dst), gpr(Gpr::R0), VReg(dst)].into(),
            ),
            form,
        )?;
        self.current.function.bind_label(done);
        Ok(Val::reg(ty, dst, false))
    }

    fn fixed_ash(&mut self, input: Val, mode: MathMode, count: i64, form: Object) -> Result<Val, Error> {
        let ty = input.ty;
        let right = count < 0;
        let amount = (count.unsigned_abs() & 63) as u8;
        if let ValKind::Constant(c) = input.kind {
            let result = match (c, right) {
                (Constant::Integer(x), false) => Constant::Integer(x << amount),
                (Constant::Integer(x), true) => Constant::Integer(x >> amount),
                (Constant::Unsigned(x), false) => Constant::Unsigned(x << amount),
                (Constant::Unsigned(x), true) => Constant::Unsigned(x >> amount),
                _ => unreachable!(),
            };
            return Ok(Val::new(ty, ValKind::Constant(result)));
        }

        let op = match (right, mode, amount >= 32) {
            (false, _, false) => Opcode::Dsll,
            (false, _, true) => Opcode::Dsll32,
            (true, MathMode::Int, false) => Opcode::Dsra,
            (true, MathMode::Int, true) => Opcode::Dsra32,
            (true, MathMode::Uint, false) => Opcode::Dsrl,
            (true, MathMode::Uint, true) => Opcode::Dsrl32,
            _ => unreachable!(),
        };
        let (src, _) = self.to_reg(input, form)?;
        let dst = self.new_gpr();
        let sa = Ee(Operand::Immediate(Immediate::ShiftAmount(amount & 31)));
        self.emit(Ir::Asm(op, [VReg(dst), VReg(src), sa].into()), form)?;
        Ok(Val::reg(ty, dst, false))
    }

    fn compile_ash(&mut self, form: Object, mut args: ListIterator) -> Result<Val, Error> {
        let [value, shift] = args.collect_exact(&self.goos.heap)?;
        let (input, mode) = self.first_math_arg(value)?;
        let ty = input.ty;
        let right = match mode {
            MathMode::Int => Opcode::Dsrav,
            MathMode::Uint => Opcode::Dsrlv,
            MathMode::Float => return Err(value.err("ash requires an integer")),
        };
        let count = self.compile_form(shift, false)?;
        if self.math_mode(count.ty, shift)? == MathMode::Float {
            return Err(shift.err("expected an integer shift count"));
        }

        if let ValKind::Constant(c) = count.kind {
            let n = match c {
                Constant::Integer(n) => n,
                Constant::Unsigned(n) => n as i64,
                Constant::Float(_) => unreachable!(),
            };
            return self.fixed_ash(input, mode, n, form);
        }

        let (src, _) = self.to_reg(input, value)?;
        let (amount, _) = self.to_reg(count, shift)?;
        let dst = self.new_gpr();
        self.copy_reg(dst, src, form)?;

        let done = self.current.function.new_label();
        self.emit(
            Ir::Branch {
                condition: BranchCondition::GeZero(amount),
                target: done,
                likely: true,
            },
            form,
        )?;
        self.emit(Ir::Asm(Opcode::Dsllv, [VReg(dst), VReg(dst), VReg(amount)].into()), form)?;

        let neg = self.new_gpr();
        self.emit(
            Ir::Asm(
                Opcode::Dsubu,
                [VReg(neg), gpr(Gpr::R0), VReg(amount)].into(),
            ),
            form,
        )?;
        self.emit(Ir::Asm(right, [VReg(dst), VReg(dst), VReg(neg)].into()), form)?;
        self.current.function.bind_label(done);
        Ok(Val::reg(ty, dst, false))
    }

    fn indexed_field(
        &mut self,
        base: Val,
        name: SymId,
        index: usize,
        form: Object,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let ty = self.defs.lookup_type(self.specs.get(base.ty).base, at)?;
        let TypeKind::Structure(s) = &ty.kind else {
            return Err(form.err("expected a structure"));
        };
        let field = s
            .fields
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| form.err(format!("missing field {}", self.goos.st.lookup(name))))?;
        if field.inline || field.array.is_none() {
            return Err(form.err("expected an array of non-inline elements"));
        }
        if matches!(field.array, Some(Array::Constant(n)) if index >= n as usize) {
            return Err(form.err("array index out of bounds"));
        }
        let element = field.ty;
        let offset = i64::from(field.offset) - i64::from(s.tag_offset);
        let stride = self.field_layout(element, false, form)?.stride;
        let offset = i16::try_from(offset + index as i64 * i64::from(stride))
            .map_err(|_| form.err("field offset out of range"))?;
        let base = self.to_reg_kind(base, RegKind::Gpr, form)?;
        Ok(Val::new(element, ValKind::Deref { base, offset }))
    }

    fn get_method_of_type(
        &mut self,
        name: SymId,
        method: SymId,
        form: Object,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let ty = self.defs.lookup_type(name, at)?;
        let (id, slot) = ty
            .methods
            .iter()
            .enumerate()
            .find(|(_, m)| m.name == method)
            .ok_or_else(|| form.err(format!("unknown method {}", self.goos.st.lookup(method))))?;
        let signature = self.specs.substitute_type(slot.ty, name);
        let global = Val::new(self.defs.lookup_global(name, at)?, ValKind::Global(name));
        let table = self.goos.st.intern("method-table");
        let mut value = self.indexed_field(global, table, id, form)?;
        if self.specs.get(value.ty).base != sym!("function") {
            return Err(form.err("expected an array of functions in method-table"));
        }
        value.ty = signature;
        Ok(value)
    }

    pub(crate) fn create_type(
        &mut self,
        name: SymId,
        parent: SymId,
        flags: u64,
        form: Object,
    ) -> Result<(), Error> {
        let method = self.goos.st.intern("new");
        let new = self.get_method_of_type(sym!("type"), method, form)?;
        let symbol = self.simple_val("symbol", ValKind::Symbol(name));
        let parent =
            Val::new(self.defs.lookup_global(parent, form.span_e()?)?, ValKind::Global(parent));
        let flags = self.simple_val("int", ValKind::Constant(Constant::Integer(flags as i64)));
        let target = self.copy_to_gpr(new, form)?;
        let args = [
            self.copy_to_gpr(symbol, form)?,
            self.copy_to_gpr(parent, form)?,
            self.copy_to_gpr(flags, form)?,
        ];
        self.call(target, &args, form, true)?;
        Ok(())
    }

    // Parameterized types and behaviors require an exact match for now.
    pub(crate) fn typespec_matches(
        &mut self,
        expected: TypeSpecId,
        actual: TypeSpecId,
        at: SpanRef,
    ) -> Result<bool, Error> {
        if expected == actual {
            return Ok(true);
        }
        let expected = self.specs.get(expected);
        if !expected.args.is_empty() || expected.behavior.is_some() {
            return Ok(false);
        }
        self.defs.is_subtype(self.specs.get(actual).base, expected.base, at)
    }

    fn check_argument(
        &mut self,
        index: usize,
        expected: TypeSpecId,
        actual: TypeSpecId,
        form: Object,
    ) -> Result<(), Error> {
        let at = form.span.or(self.macro_site).ok_or("missing source location")?;
        if !self.typespec_matches(expected, actual, at)? {
            return Err(form.err(format!(
                "argument {} expected {}, got {}",
                index + 1,
                self.specs.format(expected, &self.goos.st),
                self.specs.format(actual, &self.goos.st)
            )));
        }
        Ok(())
    }

    // Snapshot the value before a later argument can change it.
    fn copy_to_gpr(&mut self, value: Val, form: Object) -> Result<(VRegId, TypeSpecId), Error> {
        if matches!(value.kind, ValKind::Hreg(_)) {
            return self.to_reg(value, form);
        }
        let (src, ty) = self.to_reg(value, form)?;
        let dst = self.new_gpr();
        self.copy_reg(dst, src, form)?;
        Ok((dst, ty))
    }

    fn call(
        &mut self,
        (target, func_ty): (VRegId, TypeSpecId),
        args: &[(VRegId, TypeSpecId)],
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let spec = self.specs.get(func_ty);
        if spec.base != sym!("function") || spec.args.is_empty() {
            return Err(form.err("expected a function with a known signature"));
        }
        let (&ret, params) = spec.args.split_last().unwrap();
        if params.len() != args.len() {
            return Err(form.err(format!(
                "expected {} arguments, got {}",
                params.len(),
                args.len()
            )));
        }
        if args.len() > crate::ir::ARG_REGS.len() {
            return Err(form.err("too many function arguments"));
        }
        for (i, &(_, actual)) in args.iter().enumerate() {
            self.check_argument(i, self.specs.get(func_ty).args[i], actual, form)?;
        }

        self.emit(Ir::Copy(IrReg::Hreg(gprr(Gpr::T9)), IrReg::VReg(target)), form)?;
        for (&(src, _), reg) in args.iter().zip(crate::ir::ARG_REGS) {
            self.emit(Ir::Copy(IrReg::Hreg(gprr(reg)), IrReg::VReg(src)), form)?;
        }
        self.emit(Ir::Call(args.len() as u8), form)?;
        self.emit(
            Ir::Asm(
                Opcode::Sll,
                [
                    gpr(Gpr::V0),
                    gpr(Gpr::RA),
                    Ee(Operand::Immediate(Immediate::ShiftAmount(0))),
                ]
                .into(),
            ),
            form,
        )?;
        if statement_position || self.specs.get(ret).base == sym!("none") {
            return Ok(self.none());
        }
        Ok(Val::new(ret, ValKind::Hreg(Gpr::V0)))
    }

    fn compile_define(
        &mut self,
        mut args: ListIterator,
        form: Object,
        at: SpanRef,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let name = args.next_e(&self.goos.heap)?;
        let id = name.symi_e()?;
        let site = name.span.unwrap_or(at);
        let rhs = args.next_e(&self.goos.heap)?;
        let mut documentation = None;
        while let Some(key) = args.next(&self.goos.heap) {
            let key = key?;
            match key.symi_e()? {
                sym!(":documentation") => {
                    if documentation.is_some() {
                        return Err(key.err("duplicate :documentation"));
                    }
                    let value = args.next_e(&self.goos.heap)?;
                    documentation = Some(self.goos.heap.strings.get(value.str_e()?).to_owned());
                }
                _ => return Err(key.err("unsupported define option")),
            }
        }
        let val = self.compile_form(rhs, false)?;
        let function = matches!(val.kind, ValKind::Lambda(_));
        let (reg, ty) = self.to_reg(val, form)?;
        let key = if function {
            // TODO: store inline body and keyword argument here?
            self.defs.define_function(id, ty, None, site)?;
            DefKey::Function(id)
        } else {
            self.defs.define_global(id, ty, site)?;
            DefKey::Global(id)
        };
        if let Some(doc) = documentation {
            self.defs.document(key, doc);
        }
        let reg = self.move_reg(reg, RegKind::Gpr, form)?;
        self.emit(Ir::StoreGlobal(id, reg), form)?;
        if statement_position {
            Ok(self.none())
        } else {
            Ok(Val::reg(ty, reg, false))
        }
    }

    fn compile_enum(
        &mut self,
        head: Object,
        op: SymId,
        at: SpanRef,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let Some(ty) = self.defs.try_lookup_type(op, at) else {
            return Err(head.err("unsupported form"));
        };
        let TypeKind::Enum(e) = &ty.kind else {
            return Err(head.err("expected an enum"));
        };
        let member = |arg: Object| {
            e.entries
                .get(&arg.symi_e()?)
                .copied()
                .ok_or_else(|| arg.err("unknown enum member"))
        };
        let n = if e.bit_list {
            let mut mask = 0;
            while let Some(arg) = args.next(&self.goos.heap) {
                mask |= 1u64 << member(arg?)?;
            }
            if e.base.sign_extend {
                let shift = 64 - 8 * e.base.size;
                Constant::Integer(((mask << shift) as i64) >> shift)
            } else {
                Constant::Unsigned(mask)
            }
        } else {
            let [arg] = args.collect_exact(&self.goos.heap)?;
            let n = member(arg)?;
            if e.base.sign_extend {
                Constant::Integer(n as i64)
            } else {
                Constant::Unsigned(n)
            }
        };
        Ok(Val::new(self.specs.simple(op), ValKind::Constant(n)))
    }

    fn constant_integer<T: TryFrom<i64> + TryFrom<u64>>(
        &mut self,
        form: Object,
        expected: &str,
    ) -> Result<T, Error> {
        let prev = std::mem::replace(&mut self.emit_enabled, false);
        let result = self.compile_form(form, false);
        self.emit_enabled = prev;
        match result?.kind {
            ValKind::Constant(Constant::Integer(n)) => {
                T::try_from(n).map_err(|_| form.err(expected))
            }
            ValKind::Constant(Constant::Unsigned(n)) => {
                T::try_from(n).map_err(|_| form.err(expected))
            }
            _ => Err(form.err("expected a constant integer")),
        }
    }

    pub fn constant_i64(&mut self, form: Object) -> Result<i64, Error> {
        self.constant_integer(form, "expected a signed 64-bit integer")
    }

    pub fn constant_u64(&mut self, form: Object) -> Result<u64, Error> {
        self.constant_integer(form, "expected an unsigned 64-bit integer")
    }

    pub fn constant_u32(&mut self, form: Object) -> Result<u32, Error> {
        self.constant_u64(form)?
            .try_into()
            .map_err(|_| form.err("expected a nonnegative 32-bit integer"))
    }

    // Keep the body as source until we know if this is an immediate application.
    fn compile_lambda(&mut self, mut args: ListIterator) -> Result<Val, Error> {
        let mut name = None;
        let mut list = args.next_e(&self.goos.heap)?;
        if let Value::Pair(p) = list.value
            && self
                .goos
                .heap
                .pairs
                .get(p)
                .car
                .keyword(&self.goos.st)
                .is_some()
        {
            let mut options = it(list);
            while let Some(key) = options.next(&self.goos.heap) {
                let key = key?;
                match key.symi_e()? {
                    sym!(":name") if name.is_none() => {
                        name = Some(options.next_e(&self.goos.heap)?.symi_e()?);
                    }
                    sym!(":name") => return Err(key.err("duplicate :name")),
                    _ => return Err(key.err("unsupported lambda option")),
                }
            }
            list = args.next_e(&self.goos.heap)?;
        }
        let mut params = Vec::new();
        let mut iter = it(list);
        while let Some(param) = iter.next(&self.goos.heap) {
            let param = param?;
            let (var, ty) = if matches!(param.value, Value::Pair(_)) {
                let [var, ty] = it(param).collect_exact(&self.goos.heap)?;
                (var.sym_e()?, Some(self.parse_typespec(ty)?))
            } else {
                (param.sym_e()?, None)
            };
            if params.iter().any(|&(v, _)| v == var) {
                return Err(param.err("duplicate parameter"));
            }
            params.push((var, ty));
        }
        let lambda = Lambda {
            name,
            params,
            body: args.p,
        };
        Ok(self.simple_val("function", ValKind::Lambda(Box::new(lambda))))
    }

    fn apply_lambda(
        &mut self,
        lambda: Lambda,
        mut args: ListIterator,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let mut scope = Scope::new();
        for (i, (name, ty)) in lambda.params.into_iter().enumerate() {
            let arg = args.next_e(&self.goos.heap)?;
            let value = self.compile_form(arg, false)?;
            let (dst, arg_ty) = self.copy_to_gpr(value, arg)?;
            if let Some(expected) = ty {
                self.check_argument(i, expected, arg_ty, arg)?;
            }
            scope.insert(name, (dst, ty.unwrap_or(arg_ty)));
        }
        args.ended_e()?;
        self.current.scopes.push(scope);
        let result = self.compile_body(lambda.body, statement_position);
        self.current.scopes.pop();
        result
    }

    fn emit(&mut self, ir: Ir, form: Object) -> Result<(), Error> {
        if !self.emit_enabled {
            return Err(form.err("cannot emit code in a constant expression"));
        }
        self.current.function.code.push(ir);
        Ok(())
    }

    fn new_gpr(&mut self) -> VRegId {
        self.new_reg(RegKind::Gpr)
    }

    fn new_reg(&mut self, kind: RegKind) -> VRegId {
        let regs = &mut self.current.function.regs;
        let id = VRegId(regs.len() as u32);
        regs.push(VRegDef {
            kind,
            single_web: false,
            debug_name: String::new(),
        });
        id
    }

    fn copy_reg(&mut self, dst: VRegId, src: VRegId, form: Object) -> Result<(), Error> {
        self.emit(Ir::Copy(IrReg::VReg(dst), IrReg::VReg(src)), form)
    }

    fn move_reg(&mut self, src: VRegId, kind: RegKind, form: Object) -> Result<VRegId, Error> {
        if self.current.function.regs[src.index()].kind == kind {
            return Ok(src);
        }
        let dst = self.new_reg(kind);
        self.copy_reg(dst, src, form)?;
        Ok(dst)
    }

    fn to_reg_kind(&mut self, val: Val, kind: RegKind, form: Object) -> Result<VRegId, Error> {
        let (src, _) = self.to_reg(val, form)?;
        self.move_reg(src, kind, form)
    }

    fn load_integer(&mut self, dst: VRegId, n: i64, form: Object) -> Result<(), Error> {
        let imm = |x| Ee(Operand::Immediate(x));
        let zero = gpr(Gpr::R0);
        let ir = if let Ok(x) = i16::try_from(n) {
            Ir::Asm(Opcode::Addiu, [VReg(dst), zero, imm(Immediate::I16(x))].into())
        } else if let Ok(x) = u16::try_from(n) {
            Ir::Asm(Opcode::Ori, [VReg(dst), zero, imm(Immediate::U16(x))].into())
        } else if let Ok(x) = i32::try_from(n) {
            let hi = imm(Immediate::I16((x >> 16) as i16));
            let lui = Ir::Asm(Opcode::Lui, [VReg(dst), hi].into());
            if x as u16 == 0 {
                return self.emit(lui, form);
            }
            self.emit(lui, form)?;
            let lo = imm(Immediate::U16(x as u16));
            Ir::Asm(Opcode::Ori, [VReg(dst), VReg(dst), lo].into())
        } else if u32::try_from(n).is_ok() && n as u16 == 0 {
            // LUI would sign-extend bit 31.
            let hi = imm(Immediate::U16((n >> 16) as u16));
            self.emit(Ir::Asm(Opcode::Ori, [VReg(dst), zero, hi].into()), form)?;
            let shift = imm(Immediate::ShiftAmount(16));
            Ir::Asm(Opcode::Dsll, [VReg(dst), VReg(dst), shift].into())
        } else if n as u32 == 0 && i16::try_from(n >> 32).is_ok() {
            let hi = imm(Immediate::I16((n >> 32) as i16));
            self.emit(Ir::Asm(Opcode::Addiu, [VReg(dst), zero, hi].into()), form)?;
            let shift = imm(Immediate::ShiftAmount(0));
            Ir::Asm(Opcode::Dsll32, [VReg(dst), VReg(dst), shift].into())
        } else {
            Ir::Integer(dst, n)
        };
        self.emit(ir, form)
    }

    fn to_reg(&mut self, val: Val, form: Object) -> Result<(VRegId, TypeSpecId), Error> {
        let mut ty = val.ty;
        let dst;
        let ir = match val.kind {
            ValKind::Reg { reg, .. } => return Ok((reg, ty)),
            ValKind::Hreg(reg) => {
                dst = self.new_gpr();
                Ir::CopyNoCoalesce(IrReg::VReg(dst), IrReg::Hreg(gprr(reg)))
            }
            ValKind::None => return Err(form.err("expected a value")),
            ValKind::Constant(c) => {
                let n = match c {
                    Constant::Integer(n) => n,
                    Constant::Unsigned(n) => n as i64,
                    Constant::Float(n) => {
                        let reg = self.new_reg(RegKind::Fpr);
                        self.emit(Ir::Float(reg, n), form)?;
                        return Ok((reg, ty));
                    }
                };
                dst = self.new_gpr();
                self.load_integer(dst, n, form)?;
                return Ok((dst, ty));
            }
            ValKind::Symbol(sym!("#f")) => {
                dst = self.new_gpr();
                Ir::Copy(IrReg::VReg(dst), IrReg::Hreg(gprr(Gpr::S7)))
            }
            ValKind::Symbol(name) => {
                dst = self.new_gpr();
                Ir::Symbol(dst, name)
            }
            ValKind::Deref { base, offset } => {
                let info = self
                    .defs
                    .lookup_type(self.specs.get(ty).base, form.span_e()?)?;
                let (op, kind) = match info.kind.value_type() {
                    None => (Opcode::Lwu, RegKind::Gpr),
                    Some(v) if v.fpr => (Opcode::Lwc1, RegKind::Fpr),
                    Some(v) => {
                        let op = match (v.size, v.sign_extend) {
                            (1, true) => Opcode::Lb,
                            (1, false) => Opcode::Lbu,
                            (2, true) => Opcode::Lh,
                            (2, false) => Opcode::Lhu,
                            (4, true) => Opcode::Lw,
                            (4, false) => Opcode::Lwu,
                            (8, _) => Opcode::Ld,
                            _ => return Err(form.err("unsupported load size")),
                        };
                        (op, RegKind::Gpr)
                    }
                };
                dst = self.new_reg(kind);
                let offset = Ee(Operand::Immediate(Immediate::AddrOffsetI16(offset)));
                Ir::Asm(op, [VReg(dst), offset, VReg(base)].into())
            }
            ValKind::Global(name) => {
                dst = self.new_gpr();
                Ir::LoadGlobal(dst, name)
            }
            ValKind::Lambda(lambda) => {
                dst = self.new_gpr();
                let caller = std::mem::take(&mut self.current);
                let result = self.compile_function(*lambda, form);
                let function = std::mem::replace(&mut self.current, caller).function;
                ty = result?;
                let id = self.functions.len();
                self.functions.push(function);
                self.emit(Ir::FunctionHi(dst, id), form)?;
                Ir::FunctionLo(dst, dst)
            }
        };
        self.emit(ir, form)?;
        Ok((dst, ty))
    }

    fn compile_function(&mut self, lambda: Lambda, form: Object) -> Result<TypeSpecId, Error> {
        let args = crate::ir::ARG_REGS;
        if lambda.params.len() > args.len() {
            return Err(form.err("too many function arguments"));
        }
        self.current.function.name = lambda.name;
        let mut scope = Scope::new();
        let mut types = Vec::new();
        for ((name, ty), arg) in lambda.params.into_iter().zip(args) {
            let ty = ty.unwrap_or_else(|| self.specs.simple(self.goos.st.intern("object")));
            let reg = self.new_gpr();
            self.emit(Ir::Copy(IrReg::VReg(reg), IrReg::Hreg(gprr(arg))), form)?;
            scope.insert(name, (reg, ty));
            types.push(ty);
        }
        self.current.scopes.push(scope);
        let value = self.compile_body(lambda.body, false)?;
        types.push(self.finish_function(value, form)?);
        Ok(self
            .specs
            .intern(self.goos.st.intern("function"), &types, None))
    }

    fn finish_function(&mut self, result: Val, form: Object) -> Result<TypeSpecId, Error> {
        let (src, ty) = match result.kind {
            ValKind::None => (IrReg::Hreg(gprr(Gpr::R0)), result.ty),
            ValKind::Hreg(Gpr::V0) => return Ok(result.ty),
            _ => {
                let (reg, ty) = self.to_reg(result, form)?;
                (IrReg::VReg(reg), ty)
            }
        };
        self.emit(Ir::Copy(IrReg::Hreg(gprr(Gpr::V0)), src), form)?;
        Ok(ty)
    }
}
