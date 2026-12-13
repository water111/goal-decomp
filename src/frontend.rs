//! This file implements the compiler's frontend, the framework used to compile functions.

use crate::codegen::Codegen;
use crate::definition::{DefKey, DefinitionContext};
use crate::ee::{Gpr, gprr};
use crate::goos::Goos;
use crate::intern::{SymId, sym};
use crate::ir::{Function, Ir, IrReg, RegKind, VRegDef, VRegId};
use crate::read::SpanRef;
use crate::scheme_object::{Error, ListIterator, Object, Symbol, Value, it};
use crate::type_system::{TypeKind, TypeSpecId, TypeSpecTable};
use crate::val::{Constant, Lambda, Val, ValKind};
use std::collections::BTreeMap;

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
            _ => return self.compile_enum(head, op, at, args),
        }
        Ok(self.none())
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
        for (name, ty) in lambda.params {
            let arg = args.next_e(&self.goos.heap)?;
            let value = self.compile_form(arg, false)?;
            let (src, arg_ty) = self.to_reg(value, arg)?;
            let dst = self.new_gpr();
            self.emit(Ir::Copy(IrReg::VReg(dst), IrReg::VReg(src)), arg)?;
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
        let regs = &mut self.current.function.regs;
        let id = VRegId(regs.len() as u32);
        regs.push(VRegDef {
            kind: RegKind::Gpr,
            single_web: false,
            debug_name: String::new(),
        });
        id
    }

    fn to_reg(&mut self, val: Val, form: Object) -> Result<(VRegId, TypeSpecId), Error> {
        if let ValKind::Reg { reg, .. } = val.kind {
            return Ok((reg, val.ty));
        }
        let mut ty = val.ty;
        let dst = self.new_gpr();
        let ir = match val.kind {
            ValKind::Reg { .. } => unreachable!(),
            ValKind::None => return Err(form.err("expected a value")),
            ValKind::Constant(c) => {
                let imm = match c {
                    Constant::Integer(n) => i16::try_from(n),
                    Constant::Unsigned(n) => i16::try_from(n),
                    Constant::Float(_) => {
                        return Err(form.err("float registers are not implemented"));
                    }
                }
                .map_err(|_| form.err("loading large integers is not implemented"))?;
                Ir::Integer(dst, imm)
            }
            ValKind::Symbol(name) => Ir::Symbol(dst, name),
            ValKind::Global(name) => Ir::LoadGlobal(dst, name),
            ValKind::Lambda(lambda) => {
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
        // TODO: check this with allocator doc.
        let (src, ty) = if matches!(result.kind, ValKind::None) {
            (IrReg::Hreg(gprr(Gpr::R0)), result.ty)
        } else {
            let (reg, ty) = self.to_reg(result, form)?;
            (IrReg::VReg(reg), ty)
        };
        self.emit(Ir::Copy(IrReg::Hreg(gprr(Gpr::V0)), src), form)?;
        Ok(ty)
    }
}
