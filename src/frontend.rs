//! This file implements the compiler's frontend, the framework used to compile functions.

mod asm;
mod constant;
mod static_data;

use crate::codegen::Codegen;
use crate::definition::{DefKey, DefinitionContext};
use crate::ee::{Gpr, Immediate, Opcode, Operand, Register, gprr};
use crate::goos::Goos;
use crate::intern::{SymId, sym};
use crate::ir::AsmOperand::{self, Ee, VReg};
use crate::ir::{
    Address, BranchCondition, Function, Ir, IrReg, LabelId, MovePolicy, MoveWidth, RegKind,
    STACK_HEADER_SIZE, StaticData, VRegDef, VRegId, gpr,
};
use crate::objectfile::{MAIN_SEGMENT, TOP_LEVEL_SEGMENT, segment_idx_from_nickname};
use crate::read::SpanRef;
use crate::scheme_object::{
    ClosureId, Error, KeywordParam, ListIterator, Object, Symbol, Value, it,
};
use crate::type_system::{
    Array, BitField, POINTER_SIZE, STRUCTURE_ALIGNMENT, TypeKind, TypeSpecId, TypeSpecTable, ValueType,
};
use crate::val::{Constant, Lambda, LambdaDeclarations, LambdaParameters, Val, ValKind};
use constant::Arithmetic;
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

// Short-circuit forms forward ordinary values, branch on unary tests,
// and materialize binary comparisons as GOAL booleans.
enum Test {
    Value(Val),
    Predicate(BranchCondition),
    Comparison(BranchCondition),
}

struct StackSlot {
    offset: i32,
    pointer: TypeSpecId,
}

impl StackSlot {
    fn address(&self) -> Val {
        let sp = Val::new(self.pointer, ValKind::Hreg(gprr(Gpr::SP)));
        Val::new(self.pointer, sp.displaced(self.offset))
    }
}

enum Binding {
    Register(IrReg),
    Stack(StackSlot),
}

type Scope = BTreeMap<Symbol, (Binding, TypeSpecId)>;

struct BlockFrame {
    name: Symbol,
    end: LabelId,
    result: Option<(VRegId, TypeSpecId)>,
}

#[derive(Default)]
struct LabelScope {
    definitions: BTreeMap<Symbol, usize>,
    references: Vec<(Symbol, LabelId, SpanRef)>,
}

#[derive(Default)]
struct FunctionEnv {
    function: Function,
    behavior: Option<SymId>,
    scopes: Vec<Scope>,
    params: Vec<(VRegId, TypeSpecId)>,
    blocks: Vec<BlockFrame>,
    labels: Vec<LabelScope>,
}

pub(crate) struct FileCompiler<'a> {
    pub goos: &'a mut Goos,
    pub specs: &'a mut TypeSpecTable,
    pub defs: DefinitionContext<'a>,
    current: FunctionEnv,
    functions: Vec<Function>,
    objects: Vec<StaticData>,
    strings: BTreeMap<(usize, String), usize>,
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
            objects: Vec::new(),
            strings: BTreeMap::new(),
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
        self.current.function.segment = TOP_LEVEL_SEGMENT;
        let result = self.compile_block(Symbol::Interned(sym!("#f")), code, code)?;
        self.finish_function(result, code)?;
        self.functions
            .push(std::mem::take(&mut self.current.function));
        cg.generate(name, &self.goos.st, &mut self.functions, &self.objects)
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

    fn compile_form(&mut self, form: Object, statement_position: bool) -> Result<Val, Error> {
        self.with_expanded_form(form, |this, form| match form.value {
            Value::String(id) => Ok(this.simple_val("string", ValKind::String(id))),
            Value::Symbol(sym) => this.compile_symbol(form, sym, statement_position),
            Value::Pair(_) => this.compile_pair(form, statement_position),
            _ => this
                .numeric_literal(form)
                .map(|c| c.into_val())
                .ok_or_else(|| form.err("unsupported form")),
        })
    }

    fn quoted_symbol(&self, form: Object) -> Option<SymId> {
        let [op, value] = it(form).collect_exact(&self.goos.heap).ok()?;
        if op.symi_e().ok()? == sym!("quote") {
            value.symi_e().ok()
        } else {
            None
        }
    }

    fn new_args(&self, args: &mut ListIterator) -> Result<(Object, Object, SymId), Error> {
        let heap = args.next_e(&self.goos.heap)?;
        if !matches!(
            self.quoted_symbol(heap),
            Some(sym!("static") | sym!("global") | sym!("process") | sym!("stack") | sym!("debug"))
        ) {
            return Err(heap.err("expected 'static, 'global, 'process, 'stack or 'debug"));
        }
        let spec = args.next_e(&self.goos.heap)?;
        let name = self
            .quoted_symbol(spec)
            .ok_or_else(|| spec.err("expected a quoted type"))?;
        Ok((heap, spec, name))
    }

    fn new_inline_array(
        &mut self,
        heap: Object,
        element: Object,
        count: Object,
        form: Object,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let name = self
            .quoted_symbol(element)
            .ok_or_else(|| element.err("expected a quoted type"))?;
        let ty = self.specs.simple(name);
        let inline = self.value_type(ty, form)?.is_none();
        let stride = self.field_layout(ty, inline, form)?.stride;
        let array = self.specs.intern(sym!("inline-array"), &[ty], None);
        if self.quoted_symbol(heap) == Some(sym!("stack")) {
            let bytes = self
                .constant_u32(count)?
                .checked_mul(stride)
                .ok_or_else(|| count.err("array size overflow"))?;
            let offset = self.reserve_stack(bytes, STRUCTURE_ALIGNMENT.into(), form)?;
            let sp = self.simple_val("pointer", ValKind::Hreg(gprr(Gpr::SP)));
            return Ok(Val::new(array, sp.displaced(offset)));
        }
        let size = if stride == 1 {
            count
        } else {
            let mul = Object::make_symbol(self.goos.st.intern("*"), at);
            let scale = Object::make_sinteger(stride.into(), Some(at));
            self.goos.heap.alloc_list(&[mul, count, scale], at)
        };
        let malloc = Object::make_symbol(self.goos.st.intern("malloc"), at);
        let call = self.goos.heap.alloc_list(&[malloc, heap, size], at);
        let mut result = self.compile_form(call, false)?;
        result.ty = array;
        Ok(result)
    }

    fn compile_quote(&mut self, mut args: ListIterator) -> Result<Val, Error> {
        let [name] = args.collect_exact(&self.goos.heap)?;
        self.quoted_value(name, 0)
    }

    fn lookup_local(&mut self, name: Symbol) -> Option<Val> {
        let (reg, ty) = self
            .current
            .scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(&name))?;
        Some(match reg {
            Binding::Stack(slot) => self.dereference(slot.address()),
            Binding::Register(IrReg::VReg(reg)) => Val::reg(*ty, *reg, true),
            Binding::Register(IrReg::Hreg(reg)) => Val::new(*ty, ValKind::Hreg(reg.clone())),
            _ => unreachable!(),
        })
    }

    fn compile_symbol(
        &mut self,
        form: Object,
        sym: Symbol,
        statement_position: bool,
    ) -> Result<Val, Error> {
        if let Some(local) = self.lookup_local(sym) {
            return Ok(local);
        }
        let name = form.symi_e()?;
        if let Some(value) = self.special_symbol(name) {
            return Ok(value);
        }
        let at = form.span_e()?;
        if let Some(value) = self.defs.try_lookup_constant(name, at) {
            return self.compile_form(value, statement_position);
        }
        let ty = self.defs.lookup_global(&self.goos.st, name, at)?;
        Ok(Val::new(ty, ValKind::Global(name)))
    }

    fn special_symbol(&mut self, name: SymId) -> Option<Val> {
        if name == sym!("pp") {
            return Some(self.simple_val("process", ValKind::Hreg(gprr(Gpr::S6))));
        }
        let text = self.goos.st.lookup(name);
        if let Some(reg) = asm::gpr_by_name(text) {
            let ty = if reg == Gpr::SP { "pointer" } else { "uint" };
            return Some(self.simple_val(ty, ValKind::Hreg(gprr(reg))));
        }
        if let Some(reg) = asm::fpr_by_name(text) {
            return Some(self.simple_val("float", ValKind::Hreg(Register::Fpr(reg))));
        }
        if name == sym!("self")
            && let Some(owner) = self.current.behavior
        {
            return Some(Val::new(self.specs.simple(owner), ValKind::Hreg(gprr(Gpr::S6))));
        }
        if matches!(name, sym!("#t") | sym!("#f")) {
            return Some(self.simple_val("symbol", ValKind::Symbol(name)));
        }
        None
    }

    /// Expand leading macros and keep their call sites in scope for diagnostics.
    fn with_expanded_form<T>(
        &mut self,
        mut form: Object,
        compile: impl FnOnce(&mut Self, Object) -> Result<T, Error>,
    ) -> Result<T, Error> {
        form.span = form.span.or(self.macro_site);
        if self.depth >= 64 {
            return Err(form.err("compilation depth limit exceeded"));
        }
        self.depth += 1;
        let result = if let Value::Pair(pair) = form.value
            && let pair = self.goos.heap.pairs.get(pair)
            && let Value::Symbol(Symbol::Interned(op)) = pair.car.value
            && let Some(at) = pair.car.span.or(form.span)
            && let Some(id) = self.defs.try_lookup_macro(op, at)
        {
            self.compile_macro(id, op, pair.cdr, form.span.unwrap_or(at), compile)
        } else {
            compile(self, form)
        };
        self.depth -= 1;
        result
    }

    fn compile_macro<T>(
        &mut self,
        id: ClosureId,
        op: SymId,
        args: Object,
        site: SpanRef,
        compile: impl FnOnce(&mut Self, Object) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let previous = self.macro_site.replace(site);
        let result = self
            .goos
            .expand_macro(id, args)
            .and_then(|expanded| self.with_expanded_form(expanded, compile));
        self.macro_site = previous;
        result.map_err(|mut e| {
            if let Some(loc) = e.loc.replace(site)
                && loc != site
            {
                e.err.push('\n');
                e.err
                    .push_str(&self.goos.reader.format_err_span(&Some(loc)));
            }
            e.err
                .push_str(&format!("\nwhile expanding {}", self.goos.st.lookup(op)));
            e
        })
    }

    fn compile_pair(&mut self, form: Object, statement_position: bool) -> Result<Val, Error> {
        let mut args = it(form);
        let head = args.next_e(&self.goos.heap)?;
        if matches!(head.value, Value::Pair(_)) {
            let value = self.compile_form(head, false)?;
            if let ValKind::Lambda(lambda) = value.kind {
                return self.apply_lambda(*lambda, args, form);
            }
            let args = self.bind_keywords(&value, args, 0, form)?;
            let func = self.copy_to_gpr(value, head)?;
            return self.call_with_args(func, Vec::new(), args, form, statement_position);
        }
        let op = head.symi_e()?;
        let at = head.span.or(form.span).ok_or("missing source location")?;
        if let Some(op) = Arithmetic::lookup(op) {
            return self.compile_arithmetic(op, form, args);
        }
        match op {
            sym!("deftype") => self.deftype(args)?,
            sym!("deftype-extern") => self.deftype_extern(args)?,
            sym!("defun-extern") => self.defun_extern(args)?,
            sym!("defmethod") => self.defmethod(args, form, MAIN_SEGMENT)?,
            sym!("current-function-param") => {
                let [index] = args.collect_exact(&self.goos.heap)?;
                let n = self.constant_u32(index)? as usize;
                let &(reg, ty) = self
                    .current
                    .params
                    .get(n)
                    .ok_or_else(|| index.err("function parameter index out of bounds"))?;
                return Ok(Val::reg(ty, reg, true));
            }
            sym!("method") => {
                let [owner, name] = args.collect_exact(&self.goos.heap)?;
                let method = name.symi_e()?;
                let value = self.compile_form(owner, false)?;
                if let ValKind::Global(id) = value.kind
                    && self.specs.get(value.ty).base == sym!("type")
                    && self.defs.try_lookup_type(id, at).is_some()
                {
                    return self.get_method_of_type(id, method, form);
                }
                let base = self.specs.get(value.ty).base;
                let ty = self.runtime_type(value, form)?;
                return self.method_from_type(ty, base, method, form);
            }
            sym!("type-of") => {
                let [arg] = args.collect_exact(&self.goos.heap)?;
                let value = self.compile_form(arg, false)?;
                return self.runtime_type(value, form);
            }
            sym!("the") => {
                let [spec, expr] = args.collect_exact(&self.goos.heap)?;
                let ty = self.parse_typespec(spec)?;
                let value = self.compile_form(expr, false)?;
                if ty == value.ty {
                    return Ok(value);
                }
                if self.value_type(ty, form)?.is_some_and(|v| v.fpr)
                    || self.value_type(value.ty, form)?.is_some_and(|v| v.fpr)
                {
                    let to_float = self.math_mode(ty, form)? == MathMode::Float;
                    self.math_mode(value.ty, expr)?;
                    let op = if to_float {
                        Opcode::Cvtsw
                    } else {
                        Opcode::Cvtws
                    };
                    let src = self.to_reg_kind(value, RegKind::Fpr, expr)?;
                    let dst = self.new_reg(RegKind::Fpr);
                    self.emit(Ir::Asm(op, [VReg(dst), VReg(src)].into()), form)?;
                    let reg = if to_float {
                        dst
                    } else {
                        self.move_reg(dst, RegKind::Gpr, form)?
                    };
                    return Ok(Val::reg(ty, reg, false));
                }
                let shift = self.cast_shift(value.ty, ty, form)?;
                if shift != 0 {
                    let mut result = self.fixed_ash(value, MathMode::Int, shift, form)?;
                    result.ty = ty;
                    return Ok(result);
                }
                if matches!(
                    value.kind,
                    ValKind::Constant(_)
                        | ValKind::Hreg(_)
                        | ValKind::Global(_)
                        | ValKind::Offset { .. }
                        | ValKind::Symbol(_)
                        | ValKind::Static(_)
                        | ValKind::String(_)
                        | ValKind::Quadword(_)
                ) {
                    return Ok(Val::new(ty, value.kind));
                }
                // Load fields using the original type's width and signedness.
                let (reg, _) = self.to_reg(value, expr)?;
                return Ok(Val::reg(ty, reg, false));
            }
            sym!("&") => {
                let [place] = args.collect_exact(&self.goos.heap)?;
                return self.address_of(place);
            }
            sym!("->") => return self.compile_deref(args),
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
            sym!("&+") => return self.compile_pointer_add(form, args),
            sym!("lognot") => return self.compile_lognot(form, args),
            sym!("abs") => return self.compile_abs(form, args),
            sym!("ash") => return self.compile_ash(form, args),
            sym!("begin") => return self.compile_begin(args.p, statement_position),
            sym!("block") => {
                let name = args.next_e(&self.goos.heap)?.sym_e()?;
                return self.compile_block(name, args.p, form);
            }
            sym!("return-from") => return self.compile_return_from(args, form),
            sym!("cond") => return self.compile_cond(args, form),
            sym!("and") | sym!("or") => {
                if let Ok([arg]) = it(args.p).collect_exact(&self.goos.heap) {
                    return self.compile_form(arg, statement_position);
                }
                return self.compile_and_or(op == sym!("and"), args, form);
            }
            sym!("zero?") | sym!("nonzero?") => {
                // A value-producing zero test initializes its result before evaluating the operand.
                let dst = self.new_gpr();
                self.emit(Self::load_true(dst), form)?;
                let test = self.zero_condition(op, args)?;
                return self.finish_zero_test(dst, test, form);
            }
            sym!("eq?")
            | sym!("=")
            | sym!("!=")
            | sym!("<")
            | sym!(">=")
            | sym!("<=")
            | sym!(">")
            | sym!("not") => {
                let condition = self.compile_condition(form, false)?;
                return self.comparison_value(condition, form);
            }
            sym!("aop-align") => {
                let [arg] = args.collect_exact(&self.goos.heap)?;
                let bits = self.constant_u32(arg)?;
                if !matches!(bits, 32 | 64 | 128) {
                    return Err(arg.err("expected 32, 64 or 128 bits"));
                }
                self.emit(Ir::Align(bits / 32), form)?;
            }
            sym!("rlet") => return self.compile_rlet(args, statement_position),
            sym!("none") => args.ended_e()?,
            sym!("nop!") | sym!("nop") => {
                args.ended_e()?;
                self.emit(Ir::nop(), form)?;
            }
            sym!("car") | sym!("cdr") => {
                let [arg] = args.collect_exact(&self.goos.heap)?;
                let value = self.compile_form(arg, false)?;
                let pair = self.specs.simple(self.goos.st.intern("pair"));
                if value.ty != self.specs.simple(self.goos.st.intern("object"))
                    && !self.typespec_matches(pair, value.ty, at)?
                {
                    return Err(arg.err("expected a pair or object"));
                }
                let base = self.to_reg_kind(value, RegKind::Gpr, arg)?;
                return self.field_value(Val::reg(pair, base, false), op, &mut args, form);
            }
            sym!("set!") => return self.compile_set(args, form),
            sym!("label") => {
                let [name] = args.collect_exact(&self.goos.heap)?;
                let pos = self.current.function.code.len();
                let scope = self.current.labels.last_mut().unwrap();
                if scope.definitions.insert(name.sym_e()?, pos).is_some() {
                    return Err(name.err("duplicate label"));
                }
            }
            sym!("goto") | sym!("branch") => {
                let condition = if op == sym!("goto") {
                    BranchCondition::Always
                } else {
                    let test = args.next_e(&self.goos.heap)?;
                    self.compile_branch_condition(test, false)?
                };
                let [name] = args.collect_exact(&self.goos.heap)?;
                let target = self.label_reference(name, at)?;
                self.branch(condition, target, None, form)?;
                if op == sym!("branch") {
                    let dst = self.new_gpr();
                    self.emit(Ir::copy(IrReg::VReg(dst), IrReg::Hreg(gprr(Gpr::S7))), form)?;
                    let ty = self.specs.simple(self.goos.st.intern("symbol"));
                    return Ok(Val::reg(ty, dst, false));
                }
            }
            sym!("quote") => return self.compile_quote(args),
            sym!("lambda") => return self.compile_lambda(args),
            sym!("define") => return self.compile_define(args, form, at, statement_position),
            sym!("element-psize-of") | sym!("size-of") => {
                return Ok(self.type_size(op, args, form)?.into_val());
            }
            sym!("new") => {
                let (heap, spec, name) = self.new_args(&mut args)?;
                if self.quoted_symbol(heap) == Some(sym!("static")) {
                    return self.new_static(name, args, form);
                }
                if name == sym!("inline-array") {
                    let [element, count] = args.collect_exact(&self.goos.heap)?;
                    return self.new_inline_array(heap, element, count, form);
                }
                let new = self.get_method_of_type(name, op, form)?;
                let args = self.bind_keywords(&new, args, 2, form)?;
                let func = self.copy_to_gpr(new, form)?;
                let heap_val = if self.quoted_symbol(heap) == Some(sym!("stack")) {
                    let size = self.defs.lookup_type(&self.goos.st, name, at)?.flag_size();
                    let offset = self.reserve_stack(size, STRUCTURE_ALIGNMENT.into(), form)?;
                    let sp = self.simple_val("pointer", ValKind::Hreg(gprr(Gpr::SP)));
                    self.simple_val("symbol", sp.displaced(offset))
                } else {
                    self.compile_form(heap, false)?
                };
                let ty = self.simple_val("type", ValKind::Global(name));
                let values = vec![
                    self.copy_to_gpr(heap_val, heap)?,
                    self.copy_to_gpr(ty, spec)?,
                ];
                return self.call_with_args(func, values, args, form, statement_position);
            }
            _ => {
                if let Some(op) = asm::Asm::lookup(op) {
                    return self.compile_asm(op, args, form);
                }
                let target = if let Some(local) = self.lookup_local(Symbol::Interned(op)) {
                    local
                } else if let Some(ty) = self.global_function(op, at) {
                    Val::new(ty, ValKind::Global(op))
                } else if let Some(value) = self.try_compile_enum(op, at, it(args.p))? {
                    return Ok(value.into_val());
                } else {
                    return self.call_method(head, args, form);
                };
                let args = self.bind_keywords(&target, args, 0, form)?;
                let func = self.copy_to_gpr(target, head)?;
                return self.call_with_args(func, Vec::new(), args, form, statement_position);
            }
        }
        Ok(self.none())
    }

    fn global_function(&mut self, op: SymId, at: SpanRef) -> Option<TypeSpecId> {
        let ty = self.defs.try_lookup_global(op, at)?;
        if self.specs.get(ty).base != sym!("function") {
            return None;
        }
        Some(ty)
    }

    fn call_method(
        &mut self,
        head: Object,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let Some(receiver) = args.next(&self.goos.heap).transpose()? else {
            return Err(head.err("expected a function or a method receiver"));
        };
        let value = self.compile_form(receiver, false)?;
        let base = self.specs.get(value.ty).base;

        let (reg, ty) = self.copy_to_gpr(value, receiver)?;
        let dispatch = Val::reg(ty, reg, false);
        let owner = self.runtime_type(dispatch, form)?;
        let method = self.method_from_type(owner, base, head.symi_e()?, form)?;
        let args = self.bind_keywords(&method, args, 1, form)?;
        let func = self.copy_to_gpr(method, head)?;
        let result = self.call_with_args(func, vec![(reg, ty)], args, form, false)?;
        if self.current.function.asm {
            return Ok(result);
        }
        let (reg, ty) = self.copy_to_gpr(result, form)?;
        Ok(Val::reg(ty, reg, false))
    }

    // Fill argument slots with source forms before evaluating them in parameter order.
    fn bind_keywords(
        &mut self,
        target: &Val,
        mut args: ListIterator,
        implicit: usize,
        form: Object,
    ) -> Result<ListIterator, Error> {
        let keywords = match &target.kind {
            ValKind::Global(name) => {
                let Some(f) = self.defs.try_lookup_function(*name, form.span_e()?) else {
                    return Ok(args);
                };
                &f.keywords
            }
            ValKind::Method(_, keywords) => keywords,
            _ => return Ok(args),
        };
        if keywords.is_empty() {
            return Ok(args);
        }

        // Exclude the return type and any arguments already supplied by method dispatch.
        let count = self.specs.get(target.ty).args.len();
        let plain = count
            .checked_sub(1 + implicit + keywords.len())
            .ok_or_else(|| form.err("invalid keyword signature"))?;
        let mut forms = Vec::with_capacity(plain + keywords.len());
        let mut supplied = vec![None; keywords.len()];
        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            if let Some(key) = arg.keyword(&self.goos.st) {
                let name = Symbol::Interned(SymId::new(key));
                let Some(i) = keywords.iter().position(|k| k.name == name) else {
                    return Err(arg.err(format!("unknown keyword argument :{key}")));
                };
                if supplied[i].is_some() {
                    return Err(arg.err(format!("duplicate keyword argument :{key}")));
                }
                let value = args.next(&self.goos.heap).transpose()?;
                if value.is_none_or(|v| v.keyword(&self.goos.st).is_some()) {
                    return Err(arg.err(format!("missing value for :{key}")));
                }
                supplied[i] = value;
            } else if forms.len() < plain {
                forms.push(arg);
            } else {
                return Err(arg.err(format!("expected {plain} positional arguments")));
            }
        }
        if forms.len() != plain {
            return Err(
                form.err(format!("expected {plain} positional arguments, got {}", forms.len()))
            );
        }
        for (key, value) in keywords.iter().zip(supplied) {
            let Some(value) = value.or(key.default_value) else {
                return Err(form.err(format!(
                    "missing keyword argument :{}",
                    key.name.to_string(&self.goos.st)
                )));
            };
            forms.push(value);
        }
        Ok(it(self.goos.heap.alloc_list(&forms, form.span_e()?)))
    }

    fn call_with_args(
        &mut self,
        func: (VRegId, TypeSpecId),
        mut values: Vec<(VRegId, TypeSpecId)>,
        mut args: ListIterator,
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            let value = self.compile_form(arg, false)?;
            values.push(self.copy_to_gpr(value, arg)?);
        }
        self.call(func, &values, form, statement_position)
    }

    fn compile_block(&mut self, name: Symbol, body: Object, form: Object) -> Result<Val, Error> {
        let end = self.current.function.new_label();
        self.current.blocks.push(BlockFrame {
            name,
            end,
            result: None,
        });
        let value = self.compile_begin(body, false)?;
        let block = self.current.blocks.pop().unwrap();

        let result = if let Some((reg, ty)) = block.result {
            let last = self.move_to(IrReg::VReg(reg), value, MovePolicy::Coalesce, form)?;
            let ty = self.common_type(ty, last, form.span_e()?)?;
            let ty = self.register_type(ty);
            self.current.function.regs[reg.index()].wide = self.is_quadword(ty, form)?;
            Val::reg(ty, reg, false)
        } else if matches!(value.kind, ValKind::None) || self.current.function.asm {
            value
        } else {
            let (reg, ty) = self.copy_to_gpr(value, form)?;
            Val::reg(ty, reg, false)
        };

        self.current.function.bind_label(end);
        Ok(result)
    }

    fn compile_return_from(&mut self, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        let [name, expr] = args.collect_exact(&self.goos.heap)?;
        let symbol = name.sym_e()?;
        let i = self
            .current
            .blocks
            .iter()
            .rposition(|b| b.name == symbol)
            .ok_or_else(|| name.err("no enclosing block with this name"))?;
        let value = self.compile_form(expr, false)?;
        let previous = self.current.blocks[i].result;
        let dst = if let Some((reg, _)) = previous {
            reg
        } else {
            let reg = self.new_gpr();
            self.current.function.regs[reg.index()].single_web = true;
            reg
        };
        let mut ty = self.move_to(IrReg::VReg(dst), value, MovePolicy::Keep, form)?;
        if let Some((_, prev)) = previous {
            ty = self.common_type(prev, ty, form.span_e()?)?;
        }
        self.current.blocks[i].result = Some((dst, ty));
        self.branch(BranchCondition::Always, self.current.blocks[i].end, None, form)?;
        Ok(self.simple_val("int", ValKind::Hreg(gprr(Gpr::R0))))
    }

    fn label_reference(&mut self, name: Object, at: SpanRef) -> Result<LabelId, Error> {
        let target = self.current.function.new_label();
        let scope = self.current.labels.last_mut().unwrap();
        scope
            .references
            .push((name.sym_e()?, target, name.span.unwrap_or(at)));
        Ok(target)
    }

    fn compile_begin(&mut self, body: Object, statement_position: bool) -> Result<Val, Error> {
        self.current.labels.push(LabelScope::default());
        let value = self.compile_body(body, statement_position);
        let scope = self.current.labels.pop().unwrap();
        let value = value?;

        // A later local definition can shadow an outer label.
        for (sym, target, at) in scope.references {
            if let Some(&pos) = scope.definitions.get(&sym) {
                self.current.function.bind_label_at(target, pos);
            } else if let Some(parent) = self.current.labels.last_mut() {
                parent.references.push((sym, target, at));
            } else {
                return Err(at.err(format!("unknown label {}", sym.to_string(&self.goos.st))));
            }
        }
        Ok(value)
    }

    fn branch(
        &mut self,
        condition: BranchCondition,
        target: LabelId,
        slot: Option<Ir>,
        form: Object,
    ) -> Result<(), Error> {
        self.emit(
            Ir::Branch {
                condition,
                target,
                likely: false,
            },
            form,
        )?;
        self.emit(slot.unwrap_or_else(Ir::nop), form)
    }

    fn comparison_operand(&mut self, arg: Object) -> Result<VRegId, Error> {
        let value = self.compile_form(arg, false)?;
        if self.value_type(value.ty, arg)?.is_some_and(|v| v.fpr) {
            return Err(arg.err("floating-point comparisons are not implemented"));
        }
        self.to_reg_kind(value, RegKind::Gpr, arg)
    }

    fn zero_condition(
        &mut self,
        op: SymId,
        mut args: ListIterator,
    ) -> Result<BranchCondition, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let reg = IrReg::VReg(self.comparison_operand(arg)?);
        Ok(if op == sym!("zero?") {
            BranchCondition::Zero(reg)
        } else {
            BranchCondition::Nonzero(reg)
        })
    }

    fn comparison(
        &mut self,
        op: SymId,
        mut args: ListIterator,
        branch: bool,
    ) -> Result<Test, Error> {
        let [a, b] = args.collect_exact(&self.goos.heap)?;
        // Branches load the right operand first. Value comparisons do the reverse.
        let (lhs, rhs) = if branch {
            let rhs = self.comparison_operand(b)?;
            (self.comparison_operand(a)?, rhs)
        } else {
            (self.comparison_operand(a)?, self.comparison_operand(b)?)
        };
        Ok(Test::Comparison(if op == sym!("!=") {
            BranchCondition::Ne(lhs, rhs)
        } else {
            BranchCondition::Eq(lhs, rhs)
        }))
    }

    fn load_true(dst: VRegId) -> Ir {
        let offset = Ee(Operand::Immediate(Immediate::I16(8)));
        Ir::Asm(Opcode::Daddiu, [VReg(dst), gpr(Gpr::S7), offset].into())
    }

    fn comparison_value(&mut self, test: Test, form: Object) -> Result<Val, Error> {
        let condition = match test {
            Test::Value(value) => return Ok(value),
            Test::Predicate(c) | Test::Comparison(c) => c,
        };
        let test = match condition {
            BranchCondition::Truthy(_) | BranchCondition::Falsy(_) | BranchCondition::Cop1(_) => {
                let dst = self.new_gpr();
                let end = self.current.function.new_label();
                self.branch(condition, end, Some(Self::load_true(dst)), form)?;
                self.emit(Ir::copy(IrReg::VReg(dst), IrReg::Hreg(gprr(Gpr::S7))), form)?;
                self.current.function.bind_label(end);
                return Ok(Val::reg(self.specs.simple(sym!("symbol")), dst, false));
            }
            BranchCondition::Zero(_) | BranchCondition::Nonzero(_) => condition,
            BranchCondition::Eq(lhs, rhs) | BranchCondition::Ne(lhs, rhs) => {
                let equal = matches!(condition, BranchCondition::Eq(..));
                let diff = self.new_gpr();
                self.emit(Ir::Asm(Opcode::Dsubu, [VReg(diff), VReg(lhs), VReg(rhs)].into()), form)?;
                if equal {
                    BranchCondition::Zero(IrReg::VReg(diff))
                } else {
                    BranchCondition::Nonzero(IrReg::VReg(diff))
                }
            }
            _ => unreachable!(),
        };
        let dst = self.new_gpr();
        self.emit(Self::load_true(dst), form)?;
        self.finish_zero_test(dst, test, form)
    }

    fn finish_zero_test(
        &mut self,
        dst: VRegId,
        test: BranchCondition,
        form: Object,
    ) -> Result<Val, Error> {
        let (reg, op) = match test {
            BranchCondition::Zero(reg) => (reg, Opcode::Movn),
            BranchCondition::Nonzero(reg) => (reg, Opcode::Movz),
            _ => unreachable!(),
        };
        self.emit(Ir::Asm(op, [VReg(dst), gpr(Gpr::S7), reg.operand()].into()), form)?;
        Ok(Val::reg(self.specs.simple(sym!("symbol")), dst, false))
    }

    fn invert_condition(condition: BranchCondition) -> BranchCondition {
        use BranchCondition::*;
        match condition {
            Truthy(reg) => Falsy(reg),
            Falsy(reg) => Truthy(reg),
            Zero(reg) => Nonzero(reg),
            Nonzero(reg) => Zero(reg),
            Eq(a, b) => Ne(a, b),
            Ne(a, b) => Eq(a, b),
            Cop1(test) => Cop1(!test),
            _ => unreachable!(),
        }
    }

    fn to_gpr(&mut self, value: Val, form: Object) -> Result<(IrReg, TypeSpecId), Error> {
        if let ValKind::Hreg(reg @ Register::Gpr(_)) = value.kind {
            return Ok((IrReg::Hreg(reg), value.ty));
        }
        let (reg, ty) = self.to_reg(value, form)?;
        Ok((IrReg::VReg(self.move_reg(reg, RegKind::Gpr, form)?), ty))
    }

    fn missing_operand_value(&self, arg: Object, and: bool, position: usize) -> Error {
        let op = if and { "and" } else { "or" };
        let mut error = arg.err(format!("operand {position} of `{op}` must produce a value"));
        if let Value::Pair(id) = arg.value {
            let head = self.goos.heap.pairs.get(id).car;
            if let Ok(name) = head.symi_e() {
                error
                    .err
                    .push_str(&format!(", but `{}` returns none", self.goos.st.lookup(name)));
                error.loc = head.span.or(arg.span);
            }
        }
        error
    }

    fn compile_and_or(
        &mut self,
        and: bool,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        if args.ended() {
            return Err(form.err("and/or requires at least one argument"));
        }
        let dst = self.new_gpr();
        let end = self.current.function.new_label();
        let mut ty = self.specs.simple(self.goos.st.intern("symbol"));
        let mut position = 0;
        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            position += 1;
            let last = args.ended();
            let test = if last {
                Test::Value(self.compile_form(arg, false)?)
            } else {
                self.compile_condition(arg, false)?
            };
            let (condition, slot) = match test {
                Test::Predicate(c) if !last => {
                    let slot = if and {
                        Ir::copy(IrReg::VReg(dst), IrReg::Hreg(gprr(Gpr::S7)))
                    } else {
                        Self::load_true(dst)
                    };
                    (c, slot)
                }
                test => {
                    let value = self.comparison_value(test, arg)?;
                    if matches!(value.kind, ValKind::None) {
                        return Err(self.missing_operand_value(arg, and, position));
                    }
                    if last {
                        let actual =
                            self.move_to(IrReg::VReg(dst), value, MovePolicy::Coalesce, form)?;
                        ty = self.common_type(ty, actual, form.span_e()?)?;
                        break;
                    }
                    let (src, actual) = self.to_gpr(value, arg)?;
                    ty = self.common_type(ty, actual, form.span_e()?)?;
                    (BranchCondition::Truthy(src.clone()), Ir::copy(IrReg::VReg(dst), src))
                }
            };
            let condition = if and {
                Self::invert_condition(condition)
            } else {
                condition
            };
            self.emit(
                Ir::Branch {
                    condition,
                    target: end,
                    likely: true,
                },
                form,
            )?;
            self.emit(slot, form)?;
        }
        self.current.function.bind_label(end);
        Ok(Val::reg(ty, dst, false))
    }

    fn compile_branch_condition(
        &mut self,
        test: Object,
        invert: bool,
    ) -> Result<BranchCondition, Error> {
        let condition = match self.compile_condition(test, true)? {
            Test::Value(value) => BranchCondition::Truthy(self.to_gpr(value, test)?.0),
            Test::Predicate(c) | Test::Comparison(c) => c,
        };
        Ok(if invert {
            Self::invert_condition(condition)
        } else {
            condition
        })
    }

    fn compile_condition(&mut self, test: Object, branch: bool) -> Result<Test, Error> {
        self.with_expanded_form(test, |this, test| this.condition(test, branch))
    }

    fn condition(&mut self, test: Object, branch: bool) -> Result<Test, Error> {
        if let Value::Pair(id) = test.value {
            let pair = self.goos.heap.pairs.get(id);
            match pair.car.value {
                Value::Symbol(Symbol::Interned(sym!("and") | sym!("or"))) => {
                    if let Ok([arg]) = it(pair.cdr).collect_exact(&self.goos.heap) {
                        return self.compile_condition(arg, branch);
                    }
                }
                Value::Symbol(Symbol::Interned(sym!("not"))) => {
                    let [inner] = it(pair.cdr).collect_exact(&self.goos.heap)?;
                    return Ok(match self.compile_condition(inner, branch)? {
                        Test::Value(value) => {
                            Test::Predicate(BranchCondition::Falsy(self.to_gpr(value, inner)?.0))
                        }
                        Test::Predicate(c) => Test::Predicate(Self::invert_condition(c)),
                        Test::Comparison(c) => Test::Comparison(Self::invert_condition(c)),
                    });
                }
                Value::Symbol(Symbol::Interned(
                    op @ (sym!("<") | sym!(">") | sym!("<=") | sym!(">=")),
                )) => {
                    let [a, b] = it(pair.cdr).collect_exact(&self.goos.heap)?;
                    let (a, b, op) = if op == sym!(">") {
                        (b, a, sym!("<"))
                    } else {
                        (a, b, op)
                    };
                    let lhs = self.compile_form(a, false)?;
                    let address = self.is_address(lhs.ty, a)?;
                    let mode = if address {
                        MathMode::Uint
                    } else {
                        self.math_mode(lhs.ty, a)?
                    };
                    let opcode = match mode {
                        MathMode::Int => Opcode::Slt,
                        MathMode::Uint => Opcode::Sltu,
                        MathMode::Float => {
                            let lhs = self.to_reg_kind(lhs, RegKind::Fpr, a)?;
                            let rhs = self.compile_form(b, false)?;
                            let rhs = self.coerce_math(rhs, mode, b)?;
                            let rhs = self.to_reg_kind(rhs, RegKind::Fpr, b)?;
                            let (x, y) = if op == sym!(">=") {
                                (rhs, lhs)
                            } else {
                                (lhs, rhs)
                            };
                            let cmp = if op == sym!("<") {
                                Opcode::Clts
                            } else {
                                Opcode::Cles
                            };
                            self.emit(Ir::Asm(cmp, [VReg(x), VReg(y)].into()), test)?;
                            return Ok(Test::Comparison(BranchCondition::Cop1(true)));
                        }
                    };
                    let lhs = self.gpr_source(lhs, a)?.0.operand();
                    let rhs = self.compile_form(b, false)?;
                    let rhs = if address {
                        if !self.is_address(rhs.ty, b)? {
                            return Err(b.err("expected an address"));
                        }
                        rhs
                    } else {
                        self.coerce_math(rhs, mode, b)?
                    };
                    let invert = matches!(op, sym!("<=") | sym!(">="));
                    let (opcode, lhs, rhs) = if op == sym!("<=") {
                        (opcode, self.gpr_source(rhs, b)?.0.operand(), lhs)
                    } else if let Some(n) = rhs.integer().and_then(|n| i16::try_from(n).ok())
                        && n != 0
                    {
                        let op = if mode == MathMode::Uint {
                            Opcode::Sltiu
                        } else {
                            Opcode::Slti
                        };
                        (op, lhs, Ee(Operand::Immediate(Immediate::I16(n))))
                    } else {
                        (opcode, lhs, self.gpr_source(rhs, b)?.0.operand())
                    };
                    let dst = self.new_gpr();
                    self.emit(Ir::Asm(opcode, [VReg(dst), lhs, rhs].into()), test)?;
                    return Ok(Test::Comparison(if invert {
                        BranchCondition::Zero(IrReg::VReg(dst))
                    } else {
                        BranchCondition::Nonzero(IrReg::VReg(dst))
                    }));
                }
                Value::Symbol(Symbol::Interned(op @ (sym!("zero?") | sym!("nonzero?")))) => {
                    return Ok(Test::Predicate(self.zero_condition(op, it(pair.cdr))?));
                }
                Value::Symbol(Symbol::Interned(op @ (sym!("eq?") | sym!("=") | sym!("!=")))) => {
                    return self.comparison(op, it(pair.cdr), branch);
                }
                _ => (),
            }
        }
        Ok(Test::Value(self.compile_form(test, false)?))
    }

    fn compile_cond(&mut self, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        let end = self.current.function.new_label();
        // Allocate the result after all clauses, keeping the moves in source order.
        let mut moves = Vec::new();
        let mut slots = Vec::new();
        let mut ty = None;
        let mut has_else = false;
        while let Some(clause) = args.next(&self.goos.heap) {
            let mut body = it(clause?);
            let test = body.next_e(&self.goos.heap)?;
            let last = args.ended();
            let next = if last {
                end
            } else {
                self.current.function.new_label()
            };
            if matches!(test.value, Value::Symbol(Symbol::Interned(sym!("else")))) {
                has_else = true;
                if !last {
                    return Err(test.err("else must be the last cond clause"));
                }
            } else {
                let condition = self.compile_branch_condition(test, true)?;
                self.branch(condition, next, None, form)?;
                slots.push(self.current.function.code.len() - 1);
            }
            let value = if body.ended() {
                self.simple_val("symbol", ValKind::Symbol(sym!("#f")))
            } else {
                self.compile_body(body.p, false)?
            };
            let actual = self.move_to(IrReg::None, value, MovePolicy::Coalesce, form)?;
            ty = Some(match ty {
                None => actual,
                Some(prev) => self.common_type(prev, actual, form.span_e()?)?,
            });
            moves.push(self.current.function.code.len() - 1);
            if !last {
                self.branch(BranchCondition::Always, end, None, form)?;
                self.current.function.bind_label(next);
            }
        }
        self.current.function.bind_label(end);
        let Some(ty) = ty else {
            return Ok(self.none());
        };
        let ty = if !has_else && self.specs.get(ty).base == sym!("none") {
            self.specs.simple(self.goos.st.intern("object"))
        } else {
            self.register_type(ty)
        };
        let dst = self.new_gpr_for_type(ty, form)?;
        if !has_else {
            for i in slots {
                self.current.function.code[i] =
                    Ir::copy(IrReg::VReg(dst), IrReg::Hreg(gprr(Gpr::S7)));
            }
        }
        for i in moves {
            match &mut self.current.function.code[i] {
                Ir::Move { dst: target, .. } => *target = IrReg::VReg(dst),
                _ => unreachable!(),
            }
        }
        Ok(Val::reg(ty, dst, false))
    }

    fn compile_set(&mut self, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        enum Place {
            Local(VRegId),
            Global(SymId),
            Memory(Val, TypeSpecId),
        }

        let [place, expr] = args.collect_exact(&self.goos.heap)?;
        let dest = self.compile_form(place, false)?;
        if let ValKind::Hreg(reg) = &dest.kind {
            let value = self.compile_form(expr, false)?;
            self.move_to(IrReg::Hreg(reg.clone()), value, MovePolicy::Coalesce, expr)?;
            return Ok(dest);
        }
        let target = match dest.kind {
            ValKind::Reg {
                reg,
                settable: true,
            } => Place::Local(reg),
            ValKind::Global(name) => Place::Global(name),
            ValKind::Deref { addr, element } => Place::Memory(*addr, element),
            _ => return Err(place.err("expected a settable local, global, or field")),
        };
        let mut value = self.compile_form(expr, false)?;
        if matches!(value.kind, ValKind::Lambda(_)) {
            let (reg, ty) = self.to_reg(value, expr)?;
            value = Val::reg(ty, reg, false);
        }
        let at = form.span_e()?;
        let null = matches!(value.kind, ValKind::Symbol(sym!("#f")))
            && (self.value_type(dest.ty, form)?.is_none() || self.is_address(dest.ty, form)?);
        if !null && !self.assignment_matches(dest.ty, value.ty, at)? {
            return Err(expr.err(format!(
                "cannot assign {} to {}",
                self.specs.format(value.ty, &self.goos.st),
                self.specs.format(dest.ty, &self.goos.st)
            )));
        }
        match target {
            Place::Local(reg) => {
                self.move_to(IrReg::VReg(reg), value, MovePolicy::Coalesce, form)?;
                Ok(Val::reg(dest.ty, reg, false))
            }
            Place::Global(name) => {
                let mut result = self.store_global(name, value, form)?;
                result.ty = dest.ty;
                Ok(result)
            }
            Place::Memory(addr, element) => self.store_memory(addr, element, value, form),
        }
    }

    fn store_memory(
        &mut self,
        addr: Val,
        ty: TypeSpecId,
        value: Val,
        form: Object,
    ) -> Result<Val, Error> {
        let layout = self.value_type(ty, form)?;
        let (op, src) = if layout.is_some_and(|v| v.fpr) {
            (Opcode::Swc1, self.to_fpr(value, form)?)
        } else {
            let op = match layout.map_or(POINTER_SIZE, |v| v.size) {
                1 => Opcode::Sb,
                2 => Opcode::Sh,
                4 => Opcode::Sw,
                8 => Opcode::Sd,
                16 => Opcode::Sq,
                _ => return Err(form.err("unsupported store size")),
            };
            (op, self.gpr_source(value, form)?.0)
        };
        let (base, offset) = self.memory_address(addr, form)?;
        let offset = Ee(Operand::Immediate(Immediate::AddrOffsetI16(offset)));
        self.emit(Ir::Asm(op, [src.clone().operand(), offset, base.operand()].into()), form)?;
        let ty = self.register_type(ty);
        Ok(match src {
            IrReg::VReg(reg) => Val::reg(ty, reg, false),
            IrReg::Hreg(reg) => Val::new(ty, ValKind::Hreg(reg)),
            _ => unreachable!(),
        })
    }

    fn to_fpr(&mut self, value: Val, form: Object) -> Result<IrReg, Error> {
        if let ValKind::Hreg(reg @ Register::Fpr(_)) = value.kind {
            return Ok(IrReg::Hreg(reg));
        }
        Ok(IrReg::VReg(self.to_reg_kind(value, RegKind::Fpr, form)?))
    }

    fn gpr_source(&mut self, value: Val, form: Object) -> Result<(IrReg, TypeSpecId), Error> {
        let reg = match value.kind {
            ValKind::Symbol(sym!("#f")) => Gpr::S7,
            _ if value.integer() == Some(0) => Gpr::R0,
            _ => return self.to_gpr(value, form),
        };
        Ok((IrReg::Hreg(gprr(reg)), value.ty))
    }

    fn store_global(&mut self, name: SymId, value: Val, form: Object) -> Result<Val, Error> {
        let (src, ty) = self.gpr_source(value, form)?;
        self.emit(Ir::StoreGlobal(name, src.clone()), form)?;
        Ok(match src {
            IrReg::VReg(reg) => Val::reg(ty, reg, false),
            IrReg::Hreg(reg) => Val::new(ty, ValKind::Hreg(reg)),
            _ => unreachable!(),
        })
    }

    fn value_type(&mut self, ty: TypeSpecId, form: Object) -> Result<Option<ValueType>, Error> {
        let at = form
            .span
            .or(self.macro_site)
            .ok_or("missing source location")?;
        Ok(self
            .defs
            .try_lookup_type_or_parent(self.specs.get(ty).base, at)?
            .and_then(|t| t.kind.value_type()))
    }

    fn math_mode(&mut self, ty: TypeSpecId, form: Object) -> Result<MathMode, Error> {
        let value = self
            .value_type(ty, form)?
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

    // Keep constants and offsets available for folding.
    fn first_math_arg(&mut self, form: Object) -> Result<(Val, MathMode), Error> {
        let val = self.compile_form(form, false)?;
        let mode = self.math_mode(val.ty, form)?;
        if let ValKind::Constant(c) = val.kind {
            let c = Self::fold_coerce(c, mode, form)?;
            return Ok((Val::new(val.ty, ValKind::Constant(c)), mode));
        }
        if matches!(val.kind, ValKind::Offset { .. } | ValKind::Hreg(_)) {
            return Ok((val, mode));
        }
        let ty = val.ty;
        let reg = self.to_reg_kind(val, mode.reg_kind(), form)?;
        Ok((Val::reg(ty, reg, false), mode))
    }

    fn coerce_math(&mut self, val: Val, mode: MathMode, form: Object) -> Result<Val, Error> {
        if let ValKind::Constant(c) = val.kind {
            let c = Self::fold_coerce(c, mode, form)?;
            return Ok(Val::new(val.ty, ValKind::Constant(c)));
        }
        // Signed and unsigned integers share the same register representation.
        // Keep the source type for loads so they extend with the right sign.
        if self.math_mode(val.ty, form)?.reg_kind() != mode.reg_kind() {
            return Err(form.err("numeric coercion is not implemented"));
        }
        Ok(val)
    }

    fn compile_negate(&mut self, val: Val, mode: MathMode, form: Object) -> Result<Val, Error> {
        let ty = val.ty;
        if let ValKind::Constant(c) = val.kind {
            return Ok(Val::new(ty, ValKind::Constant(Self::negate(c))));
        }
        let (src, _) = self.to_reg(val, form)?;
        let dst = self.new_reg(mode.reg_kind());
        let ir = match mode {
            MathMode::Float => Ir::Asm(Opcode::Negs, [VReg(dst), VReg(src)].into()),
            MathMode::Int | MathMode::Uint => {
                Ir::Asm(Opcode::Dsubu, [VReg(dst), gpr(Gpr::R0), VReg(src)].into())
            }
        };
        self.emit(ir, form)?;
        Ok(Val::reg(ty, dst, false))
    }

    fn is_address(&mut self, ty: TypeSpecId, form: Object) -> Result<bool, Error> {
        let name = self.specs.get(ty).base;
        let at = form
            .span
            .or(self.macro_site)
            .ok_or("missing source location")?;
        Ok(self.defs.is_subtype(name, sym!("pointer"), at)?
            || self.defs.is_subtype(name, sym!("structure"), at)?)
    }

    fn is_offset(&mut self, ty: TypeSpecId, form: Object) -> Result<bool, Error> {
        Ok(self
            .value_type(ty, form)?
            .is_some_and(|v| v.integer && v.size <= 8))
    }

    fn byte_offset(&mut self, arg: Object) -> Result<Val, Error> {
        let value = self.compile_form(arg, false)?;
        if !self.is_offset(value.ty, arg)? {
            return Err(arg.err("expected an integer byte offset"));
        }
        Ok(value)
    }

    fn fold_byte_offsets(
        &mut self,
        args: ListIterator,
        form: Object,
    ) -> Result<Option<Val>, Error> {
        let add = Arithmetic::Math(MathOp::Add);
        let Some(fold) = self.fold_args(add, args)? else {
            return Ok(None);
        };
        let first = fold.constants[0].0;
        for (arg, c) in &fold.constants {
            if !self.is_offset(c.ty, *arg)? {
                return Err(arg.err("expected an integer byte offset"));
            }
        }
        let delta = Self::combine_constants(add, form, MathMode::Int, fold.constants, false)?;
        let mut sum = self.simple_val("int", ValKind::Constant(delta));
        for arg in fold.remaining {
            let rhs = self.byte_offset(arg)?;
            sum = self.math_step(MathOp::Add, form, first, sum, arg, rhs)?;
        }
        Ok(Some(sum))
    }

    fn compile_pointer_add(&mut self, form: Object, mut args: ListIterator) -> Result<Val, Error> {
        let first = args.next_e(&self.goos.heap)?;
        if args.ended() {
            return Err(form.err("expected a byte offset"));
        }

        // Fold the offsets as a sum, keeping the pointer out of integer arithmetic.
        let offset = self.fold_byte_offsets(it(args.p), form)?;
        let mut base = self.compile_form(first, false)?;
        let ty = base.ty;
        if !self.is_address(ty, first)? {
            return Err(first.err("expected a pointer or structure"));
        }
        if let Some(offset) = offset {
            if let Some(delta) = offset.integer().and_then(|n| i32::try_from(n).ok()) {
                return Ok(Val::new(ty, base.displaced(delta)));
            }
            let offset = self.to_gpr(offset, form)?.0;
            let ptr = self.gpr_source(base, first)?.0;
            let dst = self.add_gpr(offset.operand(), ptr.operand(), form)?;
            return Ok(Val::reg(ty, dst, false));
        }

        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            let offset = self.byte_offset(arg)?;
            if matches!(base.kind, ValKind::Offset { .. }) {
                base = Val::new(ty, base.indexed(offset, 1, 0));
            } else {
                let ptr = self.gpr_source(base, first)?.0;
                let offset = self.to_gpr(offset, arg)?.0;
                let dst = self.add_gpr(ptr.operand(), offset.operand(), form)?;
                base = Val::reg(ty, dst, false);
            }
        }
        Ok(base)
    }

    fn compile_arithmetic(
        &mut self,
        op: Arithmetic,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        if let Some(fold) = self.fold_args(op, it(args.p))? {
            return self.compile_folded(op, form, fold);
        }
        let first = args.next_e(&self.goos.heap)?;
        let sub = matches!(op, Arithmetic::Math(MathOp::Sub));
        let (mut result, mode) = self.first_math_arg(first)?;
        if sub && args.ended() {
            return self.compile_negate(result, mode, form);
        }
        if matches!(op, Arithmetic::Log(_)) && mode == MathMode::Float {
            return Err(first.err("expected an integer"));
        }
        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            let rhs = self.compile_form(arg, false)?;
            result = self.arithmetic_step(op, form, first, result, arg, rhs)?;
        }
        Ok(result)
    }

    fn compile_folded(
        &mut self,
        op: Arithmetic,
        form: Object,
        mut fold: constant::Folded,
    ) -> Result<Val, Error> {
        let sub = matches!(op, Arithmetic::Math(MathOp::Sub));
        let negate = sub
            && (!fold.first_constant || (fold.constants.len() == 1 && fold.remaining.is_empty()));
        let (first, c) = &fold.constants[0];
        let first = *first;
        // (- a b 4) starts at -4, subtracts b and finally adds a.
        let base = if !sub || fold.first_constant {
            None
        } else {
            fold.remaining.pop()
        };

        let ty = c.ty;
        let mode = self.math_mode(ty, first)?;
        let value = Self::combine_constants(op, form, mode, fold.constants, negate)?;
        let mut result = Val::new(ty, ValKind::Constant(value));
        if base.is_none() && fold.remaining.is_empty() {
            return Ok(result);
        }

        // Materialize non-immediate literals before lowering the other operands.
        if mode == MathMode::Float
            || matches!(op, Arithmetic::Math(MathOp::Add | MathOp::Sub))
                && !result.integer().is_some_and(|n| i32::try_from(n).is_ok())
            || matches!(op, Arithmetic::Log(_))
                && !result.integer().is_some_and(|n| u16::try_from(n).is_ok())
        {
            let reg = self.to_reg_kind(result, mode.reg_kind(), first)?;
            result = Val::reg(ty, reg, false);
        }
        for arg in fold.remaining {
            let rhs = self.compile_form(arg, false)?;
            result = self.arithmetic_step(op, form, first, result, arg, rhs)?;
        }
        if let Some(arg) = base {
            let rhs = self.compile_form(arg, false)?;
            let op = Arithmetic::Math(MathOp::Add);
            result = self.arithmetic_step(op, form, first, result, arg, rhs)?;
        }
        Ok(result)
    }

    fn arithmetic_step(
        &mut self,
        op: Arithmetic,
        form: Object,
        first: Object,
        result: Val,
        arg: Object,
        rhs: Val,
    ) -> Result<Val, Error> {
        match op {
            Arithmetic::Log(op) => self.log_step(op, form, first, result, arg, rhs),
            Arithmetic::Math(op) => self.math_step(op, form, first, result, arg, rhs),
        }
    }

    fn math_step(
        &mut self,
        op: MathOp,
        form: Object,
        first: Object,
        mut result: Val,
        arg: Object,
        rhs: Val,
    ) -> Result<Val, Error> {
        let ty = result.ty;
        let mode = self.math_mode(ty, first)?;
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
        let rhs = self.coerce_math(rhs, mode, arg)?;
        if let (ValKind::Constant(x), ValKind::Constant(y)) = (&result.kind, &rhs.kind) {
            let value = Self::fold_math(op, form, arg, x, y)?;
            return Ok(Val::new(ty, ValKind::Constant(value)));
        }

        // DSRA rounds negative dividends down, unlike DIV which truncates toward zero.
        if op == MathOp::Div
            && mode != MathMode::Float
            && let Some(n) = rhs.integer()
            && n > 0
            && (n as u64).is_power_of_two()
        {
            if n == 1 {
                let (reg, ty) = self.to_reg(result, first)?;
                return Ok(Val::reg(ty, reg, false));
            }
            return self.fixed_ash(result, mode, -i64::from(n.trailing_zeros()), form);
        }

        if kind == RegKind::Gpr && matches!(op, MathOp::Add | MathOp::Sub | MathOp::Mul) {
            let constant = match op {
                MathOp::Sub => rhs.integer().and_then(i64::checked_neg),
                _ => rhs.integer().or_else(|| result.integer()),
            };
            if let Some(n) = constant {
                if let Ok(n) = i32::try_from(n) {
                    let value = if rhs.integer().is_some() { result } else { rhs };
                    let kind = if op == MathOp::Mul {
                        value.scaled(n)
                    } else {
                        value.displaced(n)
                    };
                    return Ok(Val::new(ty, kind));
                }
                if op == MathOp::Mul && (n as u64).is_power_of_two() {
                    let value = if rhs.integer().is_some() { result } else { rhs };
                    result = self.fixed_ash(value, mode, i64::from(n.trailing_zeros()), form)?;
                    result.ty = ty;
                    return Ok(result);
                }
            }
        }

        let lhs = self.to_reg_kind(result, kind, first)?;
        let rhs = match rhs.kind {
            ValKind::Hreg(reg) if kind.matches(&reg) => IrReg::Hreg(reg),
            _ => IrReg::VReg(self.to_reg_kind(rhs, kind, arg)?),
        };
        let dst = self.new_reg(kind);
        if matches!(opcode, Opcode::Slt | Opcode::Sltu) {
            let other = self.new_gpr();
            let test = self.new_gpr();
            // Preserve the initialization of the conditional move's destination.
            self.emit(
                Ir::Move {
                    dst: IrReg::VReg(dst),
                    src: IrReg::VReg(lhs),
                    width: MoveWidth::Infer,
                    policy: MovePolicy::NoCoalesce,
                },
                form,
            )?;
            self.emit(Ir::copy(IrReg::VReg(other), rhs), form)?;
            self.emit(Ir::Asm(opcode, [VReg(test), VReg(dst), VReg(other)].into()), form)?;
            let mov = if op == MathOp::Min {
                Opcode::Movz
            } else {
                Opcode::Movn
            };
            self.emit(Ir::Asm(mov, [VReg(dst), VReg(other), VReg(test)].into()), form)?;
        } else if matches!(opcode, Opcode::Div | Opcode::Divu) {
            self.emit(Ir::Asm(opcode, [VReg(lhs), rhs.operand()].into()), form)?;
            let mov = if op == MathOp::Rem {
                Opcode::Mfhi
            } else {
                Opcode::Mflo
            };
            self.emit(Ir::Asm(mov, [VReg(dst)].into()), form)?;
        } else {
            self.emit(Ir::Asm(opcode, [VReg(dst), VReg(lhs), rhs.operand()].into()), form)?;
        }
        Ok(Val::reg(ty, dst, false))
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

    fn log_step(
        &mut self,
        op: Opcode,
        form: Object,
        first: Object,
        result: Val,
        arg: Object,
        rhs: Val,
    ) -> Result<Val, Error> {
        let ty = result.ty;
        let mode = self.math_mode(ty, first)?;
        if self.math_mode(rhs.ty, arg)? == MathMode::Float {
            return Err(arg.err("expected an integer"));
        }
        if let (ValKind::Constant(x), ValKind::Constant(y)) = (&result.kind, &rhs.kind) {
            let value = Self::fold_log(op, mode, x, y);
            return Ok(Val::new(ty, ValKind::Constant(value)));
        }
        let (result_lhs, rhs) = if result.integer().is_some_and(|n| u16::try_from(n).is_ok()) {
            (rhs, result)
        } else {
            (result, rhs)
        };
        let (lhs, _) = self.to_reg(result_lhs, first)?;
        let (opcode, operand) = match (op, rhs.integer().and_then(|n| u16::try_from(n).ok())) {
            (Opcode::And, Some(n)) => (Opcode::Andi, Ee(Operand::Immediate(Immediate::U16(n)))),
            (Opcode::Or, Some(n)) => (Opcode::Ori, Ee(Operand::Immediate(Immediate::U16(n)))),
            (Opcode::Xor, Some(n)) => (Opcode::Xori, Ee(Operand::Immediate(Immediate::U16(n)))),
            _ => (op, VReg(self.to_reg(rhs, arg)?.0)),
        };
        let dst = self.new_gpr();
        self.emit(Ir::Asm(opcode, [VReg(dst), VReg(lhs), operand].into()), form)?;
        Ok(Val::reg(ty, dst, false))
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
                condition: BranchCondition::LtZero(IrReg::VReg(dst)),
                target: done,
                likely: true,
            },
            form,
        )?;
        self.emit(Ir::Asm(Opcode::Dsubu, [VReg(dst), gpr(Gpr::R0), VReg(dst)].into()), form)?;
        self.current.function.bind_label(done);
        Ok(Val::reg(ty, dst, false))
    }

    fn fixed_ash(
        &mut self,
        input: Val,
        mode: MathMode,
        count: i64,
        form: Object,
    ) -> Result<Val, Error> {
        let ty = input.ty;
        let right = count < 0;
        let amount = (count.unsigned_abs() & 63) as u8;
        if let ValKind::Constant(c) = input.kind {
            let result = Self::fold_shift(c, count);
            return Ok(Val::new(ty, ValKind::Constant(result)));
        }

        let (src, _) = self.to_reg(input, form)?;
        let op = if !right {
            Opcode::Dsll
        } else if mode == MathMode::Int {
            Opcode::Dsra
        } else {
            Opcode::Dsrl
        };
        let dst = self.shift_gpr(src, op, amount, form)?;
        Ok(Val::reg(ty, dst, false))
    }

    fn shift_gpr(
        &mut self,
        src: VRegId,
        op: Opcode,
        amount: u8,
        form: Object,
    ) -> Result<VRegId, Error> {
        let op = match (op, amount) {
            (_, 0..=31) => op,
            (Opcode::Dsll, 32..=63) => Opcode::Dsll32,
            (Opcode::Dsra, 32..=63) => Opcode::Dsra32,
            (Opcode::Dsrl, 32..=63) => Opcode::Dsrl32,
            _ => unreachable!(),
        };
        let dst = self.new_gpr();
        let sa = Ee(Operand::Immediate(Immediate::ShiftAmount(amount & 31)));
        self.emit(Ir::Asm(op, [VReg(dst), VReg(src), sa].into()), form)?;
        Ok(dst)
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
                condition: BranchCondition::GeZero(IrReg::VReg(amount)),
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

    fn address_of(&mut self, place: Object) -> Result<Val, Error> {
        let value = self.compile_form(place, false)?;
        match value.kind {
            ValKind::Deref { addr, .. } => Ok(*addr),
            ValKind::Offset { .. }
                if matches!(self.specs.get(value.ty).base, sym!("pointer") | sym!("inline-array")) =>
            {
                Ok(value)
            }
            _ => Err(place.err("expected an addressable place")),
        }
    }

    fn deref_at_offset(&mut self, element: TypeSpecId, kind: ValKind) -> Val {
        let ty = self.specs.intern(sym!("pointer"), &[element], None);
        self.dereference(Val::new(ty, kind))
    }

    fn dereference(&mut self, addr: Val) -> Val {
        let element = self.specs.get(addr.ty).args[0];
        let addr = Box::new(addr);
        Val::new(self.register_type(element), ValKind::Deref { addr, element })
    }

    fn has_field(&mut self, ty: TypeSpecId, name: SymId, at: SpanRef) -> bool {
        let Some(ty) = self.defs.try_lookup_type(self.specs.get(ty).base, at) else {
            return false;
        };
        match &ty.kind {
            TypeKind::Structure(s) => s.fields.iter().any(|f| f.name == name),
            TypeKind::BitField(b) => b.fields.iter().any(|f| f.name == name),
            _ => false,
        }
    }

    fn compile_deref(&mut self, mut args: ListIterator) -> Result<Val, Error> {
        let base = args.next_e(&self.goos.heap)?;
        let mut value = self.compile_form(base, false)?;
        if args.ended() {
            let spec = self.specs.get(value.ty);
            if spec.base != sym!("pointer") || spec.args.len() != 1 {
                return Err(base.err("expected a typed pointer"));
            }
            return Ok(self.dereference(value));
        }
        while let Some(field) = args.next(&self.goos.heap) {
            let mut field = field?;
            field.span = field.span.or(self.macro_site);
            let spec = self.specs.get(value.ty);
            if matches!(spec.base, sym!("pointer") | sym!("inline-array")) && spec.args.len() == 1 {
                let element = spec.args[0];
                let pointer = spec.base == sym!("pointer");
                // A field name takes precedence over an index variable, e.g. (-> brother brother).
                if pointer
                    && let Ok(name) = field.symi_e()
                    && self.has_field(element, name, field.span_e()?)
                {
                    let target = self.dereference(value);
                    value = self.field_value(target, name, &mut args, field)?;
                    continue;
                }
                let inline = !pointer && self.value_type(element, field)?.is_none();
                value = self.index_value(value, element, 0, None, inline, field)?;
            } else if spec.base == sym!("array") && spec.args.len() == 1 {
                let element = spec.args[0];
                let ty = self.defs.lookup_type(&self.goos.st, spec.base, field.span_e()?)?;
                let TypeKind::Structure(s) = &ty.kind else {
                    return Err(field.err("expected an array structure"));
                };
                if let Ok(name) = field.symi_e()
                    && s.fields.iter().any(|f| f.name == name)
                {
                    value = self.field_value(value, name, &mut args, field)?;
                } else {
                    let data = s
                        .fields
                        .iter()
                        .find(|f| f.name == sym!("data"))
                        .ok_or_else(|| field.err("array has no data field"))?;
                    let offset = i64::from(data.offset) - i64::from(s.tag_offset);
                    value = self.index_value(
                        value,
                        element,
                        offset,
                        Some(Array::Dynamic),
                        false,
                        field,
                    )?;
                }
            } else {
                value = self.field_value(value, field.symi_e()?, &mut args, field)?;
            }
        }
        Ok(value)
    }

    fn index_value(
        &mut self,
        base: Val,
        element: TypeSpecId,
        mut offset: i64,
        array: Option<Array>,
        inline: bool,
        arg: Object,
    ) -> Result<Val, Error> {
        let stride = self.field_layout(element, inline, arg)?.stride;
        let index = self.compile_form(arg, false)?;
        if !self.is_offset(index.ty, arg)? {
            return Err(arg.err("expected an integer index"));
        }
        let addr = if let Some(n) = index.integer() {
            if (array.is_some() && n < 0)
                || matches!(array, Some(Array::Constant(size)) if n >= i64::from(size))
            {
                return Err(arg.err("array index out of bounds"));
            }
            offset = n
                .checked_mul(i64::from(stride))
                .and_then(|n| offset.checked_add(n))
                .ok_or_else(|| arg.err("array offset out of range"))?;
            let offset = i32::try_from(offset).map_err(|_| arg.err("array offset out of range"))?;
            base.displaced(offset)
        } else {
            let scale = i32::try_from(stride).map_err(|_| arg.err("array stride out of range"))?;
            let offset = i32::try_from(offset).map_err(|_| arg.err("array offset out of range"))?;
            base.indexed(index, scale, offset)
        };
        if inline {
            Ok(Val::new(element, addr))
        } else {
            Ok(self.deref_at_offset(element, addr))
        }
    }

    fn field_value(
        &mut self,
        base: Val,
        name: SymId,
        args: &mut ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let ty = self.defs.lookup_type(&self.goos.st, self.specs.get(base.ty).base, at)?;
        if let TypeKind::BitField(bits) = &ty.kind {
            let member = bits
                .fields
                .iter()
                .find(|f| f.name == name)
                .ok_or_else(|| form.err("unknown bit-field"))?
                .clone();
            let src = self.to_reg_kind(base, RegKind::Gpr, form)?;
            return self.extract_bits(src, &member, form);
        }
        let TypeKind::Structure(s) = &ty.kind else {
            return Err(form.err("expected a structure or bit-field type"));
        };
        let field = s
            .fields
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| form.err(format!("missing field {}", self.goos.st.lookup(name))))?;
        let mut element = field.ty;
        let mut offset = i64::from(field.offset) - i64::from(s.tag_offset);
        let inline = field.inline;
        let array = field.array;
        if inline {
            let inner = self.defs.lookup_type(&self.goos.st, self.specs.get(element).base, at)?;
            if let TypeKind::Structure(s) = &inner.kind {
                offset += i64::from(s.tag_offset);
            }
        }
        if let Some(count) = array {
            if !args.ended() {
                let mut arg = args.next_e(&self.goos.heap)?;
                arg.span = arg.span.or(form.span);
                return self.index_value(base, element, offset, Some(count), inline, arg);
            }
            let pointer = if inline { "inline-array" } else { "pointer" };
            element = self
                .specs
                .intern(self.goos.st.intern(pointer), &[element], None);
        }
        let offset = i32::try_from(offset).map_err(|_| form.err("field offset out of range"))?;
        let kind = base.displaced(offset);
        if inline || array.is_some() {
            Ok(Val::new(element, kind))
        } else {
            Ok(self.deref_at_offset(element, kind))
        }
    }

    fn extract_bits(
        &mut self,
        mut src: VRegId,
        field: &BitField,
        form: Object,
    ) -> Result<Val, Error> {
        let offset = field.offset % 64;
        if offset + field.size > 64 {
            return Err(form.err("bit-field crosses a 64-bit boundary"));
        }
        if field.offset >= 64 {
            let upper = self.new_gpr();
            self.emit(
                Ir::Asm(Opcode::Pcpyud, [VReg(upper), VReg(src), gpr(Gpr::R0)].into()),
                form,
            )?;
            src = upper;
        }
        let ty = self
            .defs
            .lookup_type(&self.goos.st, self.specs.get(field.ty).base, form.span_e()?)?;
        let signed = ty.kind.value_type().is_some_and(|v| v.sign_extend || v.fpr);
        let reg = if signed && offset == 0 && field.size == 32 {
            let dst = self.new_gpr();
            self.emit(Ir::Asm(Opcode::Sllv, [VReg(dst), VReg(src), gpr(Gpr::R0)].into()), form)?;
            dst
        } else {
            let left = 64 - field.size - offset;
            let right = 64 - field.size;
            if left != 0 {
                src = self.shift_gpr(src, Opcode::Dsll, left as u8, form)?;
            }
            if right != 0 {
                let op = if signed { Opcode::Dsra } else { Opcode::Dsrl };
                src = self.shift_gpr(src, op, right as u8, form)?;
            }
            src
        };
        Ok(Val::reg(field.ty, reg, false))
    }

    fn method_signature(
        &mut self,
        name: SymId,
        method: SymId,
        form: Object,
    ) -> Result<(usize, TypeSpecId, Vec<KeywordParam>), Error> {
        let at = form.span_e()?;
        let ty = self.defs.lookup_type(&self.goos.st, name, at)?;
        let (id, slot) = ty
            .methods
            .iter()
            .enumerate()
            .find(|(_, m)| m.name == method)
            .ok_or_else(|| form.err(format!("unknown method {}", self.goos.st.lookup(method))))?;
        let signature = self.specs.substitute_type(slot.ty, name);
        Ok((id, signature, slot.keywords.clone()))
    }

    fn runtime_type(&mut self, value: Val, form: Object) -> Result<Val, Error> {
        let base = self.specs.get(value.ty).base;
        let at = form.span_e()?;
        let ty = self.specs.simple(self.goos.st.intern("type"));
        if base != sym!("object") {
            if self.defs.is_subtype(base, sym!("basic"), at)? {
                let mut empty = it(Object::empty_list());
                return self.field_value(value, sym!("type"), &mut empty, form);
            }
            self.defs.lookup_type(&self.goos.st, base, at)?;
            return Ok(Val::new(ty, ValKind::Global(base)));
        }

        // The low three bits are zero for bintegers, positive for pairs
        // and negative for basics when shifted into the sign position.
        let src = self.to_reg_kind(value, RegKind::Gpr, form)?;
        let tag = self.shift_gpr(src, Opcode::Dsll, 61, form)?;
        let dst = self.new_gpr();
        let end = self.current.function.new_label();
        for (condition, name) in [
            (BranchCondition::Zero(IrReg::VReg(tag)), "binteger"),
            (BranchCondition::GtZero(IrReg::VReg(tag)), "pair"),
        ] {
            let name = self.goos.st.intern(name);
            self.defs.lookup_global(&self.goos.st, name, at)?;
            self.emit(
                Ir::Branch {
                    condition,
                    target: end,
                    likely: true,
                },
                form,
            )?;
            self.emit(Ir::LoadGlobal(IrReg::VReg(dst), name), form)?;
        }
        let offset = -i16::from(crate::type_system::BASIC_TAG_OFFSET);
        let imm = Ee(Operand::Immediate(Immediate::AddrOffsetI16(offset)));
        self.emit(Ir::Asm(Opcode::Lwu, [VReg(dst), imm, VReg(src)].into()), form)?;
        self.current.function.bind_label(end);
        Ok(Val::reg(ty, dst, false))
    }

    fn get_method_of_type(
        &mut self,
        name: SymId,
        method: SymId,
        form: Object,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let global = Val::new(self.defs.lookup_global(&self.goos.st, name, at)?, ValKind::Global(name));
        self.method_from_type(global, name, method, form)
    }

    fn method_from_type(
        &mut self,
        global: Val,
        name: SymId,
        method: SymId,
        form: Object,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let (id, signature, keywords) = self.method_signature(name, method, form)?;
        let table = self.goos.st.intern("method-table");
        let index = Object::make_sinteger(id as i64, Some(at));
        let mut args = it(self.goos.heap.alloc_list(&[index], at));
        let mut value = self.field_value(global, table, &mut args, form)?;
        args.ended_e()?;
        if self.specs.get(value.ty).base != sym!("function") {
            return Err(form.err("expected an array of functions in method-table"));
        }
        value.ty = signature;
        if keywords.is_empty() {
            Ok(value)
        } else {
            Ok(Val::new(signature, ValKind::Method(Box::new(value), keywords)))
        }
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
            Val::new(self.defs.lookup_global(&self.goos.st, parent, form.span_e()?)?, ValKind::Global(parent));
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

    fn common_type(
        &mut self,
        a: TypeSpecId,
        b: TypeSpecId,
        at: SpanRef,
    ) -> Result<TypeSpecId, Error> {
        if a == b {
            return Ok(a);
        }
        let lhs = self.specs.get(a);
        let rhs = self.specs.get(b);
        let base = self
            .defs
            .common_ancestor(lhs.base, rhs.base, at)?
            .unwrap_or_else(|| self.goos.st.intern("object"));
        let behavior = if lhs.behavior == rhs.behavior {
            lhs.behavior
        } else {
            None
        };
        let mut args = Vec::new();
        if lhs.args.len() == rhs.args.len() {
            for i in 0..lhs.args.len() {
                let l = self.specs.get(a).args[i];
                let r = self.specs.get(b).args[i];
                args.push(self.common_type(l, r, at)?);
            }
        }
        Ok(self.specs.intern(base, &args, behavior))
    }

    fn register_type(&mut self, ty: TypeSpecId) -> TypeSpecId {
        let spec = self.specs.get(ty);
        if !spec.args.is_empty() {
            return ty;
        }
        let name = match spec.base {
            sym!("object64") => "object",
            sym!("int8")
            | sym!("int16")
            | sym!("int32")
            | sym!("int64")
            | sym!("sinteger")
            | sym!("integer") => "int",
            sym!("uint8") | sym!("uint16") | sym!("uint32") | sym!("uint64") | sym!("uinteger") => {
                "uint"
            }
            _ => return ty,
        };
        self.specs.simple(self.goos.st.intern(name))
    }

    fn assignment_matches(
        &mut self,
        expected: TypeSpecId,
        actual: TypeSpecId,
        at: SpanRef,
    ) -> Result<bool, Error> {
        if self.typespec_matches(expected, actual, at)? {
            return Ok(true);
        }
        let dst = self.register_type(expected);
        let src = self.register_type(actual);
        if dst == src {
            return Ok(true);
        }
        let is_integer = |ty| {
            matches!(
                self.specs.get(ty).base,
                sym!("int") | sym!("uint") | sym!("int128") | sym!("uint128")
            )
        };
        Ok(is_integer(dst) && is_integer(src))
    }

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
        let source = self.specs.get(actual);
        if expected.base == sym!("function")
            && source.base == sym!("function")
            && expected.args.len() == source.args.len()
            && expected.behavior == source.behavior
        {
            // this check is slightly wrong, it allows functions taking more
            // specific arguments as a more-specific type.
            let params = expected.args.clone();
            let args = source.args.clone();
            for (parent, child) in params.into_iter().zip(args) {
                if !self.typespec_matches(parent, child, at)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if expected.base == sym!("pointer")
            && source.base == sym!("pointer")
            && let ([parent], [child]) = (expected.args.as_ref(), source.args.as_ref())
        {
            return self.typespec_matches(*parent, *child, at);
        }
        if !expected.args.is_empty() || expected.behavior.is_some() {
            return Ok(false);
        }
        self.defs
            .is_subtype(self.specs.get(actual).base, expected.base, at)
    }

    fn check_argument(
        &mut self,
        index: usize,
        expected: TypeSpecId,
        actual: TypeSpecId,
        form: Object,
    ) -> Result<(), Error> {
        let at = form
            .span
            .or(self.macro_site)
            .ok_or("missing source location")?;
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
        if matches!(value.kind, ValKind::None) {
            return Err(form.err("expected a value"));
        }
        let dst = self.new_gpr_for_type(value.ty, form)?;
        let ty = self.move_to(IrReg::VReg(dst), value, MovePolicy::Coalesce, form)?;
        Ok((dst, ty))
    }

    fn call(
        &mut self,
        (target, func_ty): (VRegId, TypeSpecId),
        args: &[(VRegId, TypeSpecId)],
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let object = self.specs.simple(sym!("object"));
        let spec = self.specs.get(func_ty);
        if spec.base != sym!("function") {
            return Err(form.err("expected a function"));
        }
        let (&ret, params) = spec.args.split_last().unwrap_or((&object, &[]));
        if !spec.args.is_empty() && args.len() != params.len() {
            return Err(form.err(format!(
                "expected {} arguments, got {}",
                params.len(),
                args.len()
            )));
        }
        if args.len() > crate::ir::ARG_REGS.len() {
            return Err(form.err("too many function arguments"));
        }
        for (i, &(_, actual)) in args.iter().take(params.len()).enumerate() {
            self.check_argument(i, self.specs.get(func_ty).args[i], actual, form)?;
        }

        self.emit(Ir::copy(IrReg::Hreg(gprr(Gpr::T9)), IrReg::VReg(target)), form)?;
        for (&(src, _), reg) in args.iter().zip(crate::ir::ARG_REGS) {
            self.emit(Ir::copy(IrReg::Hreg(gprr(reg)), IrReg::VReg(src)), form)?;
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
        if statement_position {
            return Ok(self.none());
        }
        let reg = self.new_gpr_for_type(ret, form)?;
        self.emit(Ir::copy(IrReg::VReg(reg), IrReg::Hreg(gprr(Gpr::V0))), form)?;
        Ok(Val::reg(ret, reg, false))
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
        let mut val = self.compile_form(rhs, false)?;
        let keywords = match &mut val.kind {
            ValKind::Lambda(lambda) => Some(std::mem::take(&mut lambda.params.keywords)),
            _ => None,
        };
        let result = self.store_global(id, val, form)?;
        let ty = result.ty;
        let key = if let Some(keywords) = keywords {
            self.defs.define_function(id, ty, keywords, false, None, site)?;
            DefKey::Function(id)
        } else {
            self.defs.define_global(id, ty, site)?;
            DefKey::Global(id)
        };
        if let Some(doc) = documentation {
            self.defs.document(key, doc);
        }
        Ok(if statement_position { self.none() } else { result })
    }

    pub(crate) fn parse_parameters(&mut self, list: Object) -> Result<LambdaParameters, Error> {
        let mut params = LambdaParameters::default();
        let mut keyword = false;
        let mut iter = it(list);
        while let Some(param) = iter.next(&self.goos.heap) {
            let param = param?;
            if matches!(param.value, Value::Symbol(Symbol::Interned(sym!("&key")))) {
                if keyword {
                    return Err(param.err("duplicate &key"));
                }
                if iter.ended() {
                    return Err(param.err("expected a parameter after &key"));
                }
                keyword = true;
                continue;
            }
            let mut ty = None;
            let mut default_value = None;
            let var = if matches!(param.value, Value::Pair(_)) {
                let mut args = it(param);
                let var = args.next_e(&self.goos.heap)?;
                ty = Some(self.parse_typespec(args.next_e(&self.goos.heap)?)?);
                if keyword {
                    default_value = args.next(&self.goos.heap).transpose()?;
                }
                args.ended_e()?;
                var
            } else {
                param
            };
            let name = var.sym_e()?;
            if params.all.iter().any(|&(v, _)| v == name) {
                return Err(var.err("duplicate parameter"));
            }
            if keyword {
                var.symi_e()?;
                if ty.is_none() {
                    ty = Some(self.specs.simple(self.goos.st.intern("object")));
                }
                params.keywords.push(KeywordParam {
                    name,
                    default_value,
                });
            }
            params.all.push((name, ty));
        }
        Ok(params)
    }

    fn defun_extern(&mut self, mut args: ListIterator) -> Result<(), Error> {
        let [name, list, ret] = args.collect_exact(&self.goos.heap)?;
        let params = self.parse_parameters(list)?;
        let mut types = Vec::new();
        for (_, ty) in params.all {
            types.push(ty.unwrap_or_else(|| self.specs.simple(self.goos.st.intern("object"))));
        }
        types.push(self.parse_typespec(ret)?);
        let ty = self
            .specs
            .intern(self.goos.st.intern("function"), &types, None);
        if params.keywords.is_empty() {
            self.defs.define_global(name.symi_e()?, ty, name.span_e()?)
        } else {
            self.defs.define_function(name.symi_e()?, ty, params.keywords, true, None, name.span_e()?)
        }
    }

    pub(crate) fn defmethod(
        &mut self,
        mut args: ListIterator,
        form: Object,
        segment: usize,
    ) -> Result<(), Error> {
        let name = args.next_e(&self.goos.heap)?;
        let method = name.symi_e()?;
        let mut list = args.next_e(&self.goos.heap)?;
        let mut owner = None;
        if let Value::Symbol(_) = list.value {
            owner = Some(list.symi_e()?);
            list = args.next_e(&self.goos.heap)?;
        }
        let mut params = self.parse_parameters(list)?;
        let owner = match (owner, params.all.first()) {
            (Some(owner), _) => owner,
            (None, Some((_, Some(ty)))) => self.specs.get(*ty).base,
            _ => return Err(name.err("method needs a type or a typed first parameter")),
        };
        let (slot, signature, keywords) = self.method_signature(owner, method, name)?;
        if !KeywordParam::equal(&params.keywords, &keywords, &self.goos.heap) {
            return Err(list.err("method keywords and defaults must match the deftype declaration"));
        }
        let spec = self.specs.get(signature);
        let Some((&ret, expected)) = spec.args.split_last() else {
            return Err(name.err("missing method signature"));
        };
        if params.all.len() != expected.len() {
            return Err(name.err(format!(
                "expected {} method parameters, got {}",
                expected.len(),
                params.all.len()
            )));
        }
        for (i, (_, ty)) in params.all.iter_mut().enumerate() {
            let expected = self.specs.get(signature).args[i];
            if let Some(actual) = ty
                && self.specs.substitute_type(*actual, owner) != expected
            {
                return Err(list.err(format!(
                    "method parameter {} must be {}",
                    i + 1,
                    self.specs.format(expected, &self.goos.st)
                )));
            }
            *ty = Some(expected);
        }
        if let Value::Pair(p) = args.p.value {
            let body = self.goos.heap.pairs.get(p);
            if matches!(body.car.value, Value::String(_))
                && matches!(body.cdr.value, Value::Pair(_))
            {
                args.p = body.cdr;
            }
        }
        let declarations = self.declarations(&mut args, segment)?;
        let lambda = Lambda {
            declarations,
            name: Some(method),
            behavior: None,
            method_type: Some(owner),
            params,
            body: args.p,
        };
        let implementation = self.simple_val("function", ValKind::Lambda(Box::new(lambda)));
        let at = name.span_e()?;
        let setter = self.goos.st.intern("method-set!");
        let target = Val::new(self.defs.lookup_global(&self.goos.st, setter, at)?, ValKind::Global(setter));
        let owner = Val::new(self.defs.lookup_global(&self.goos.st, owner, at)?, ValKind::Global(owner));
        let slot = self.simple_val("int", ValKind::Constant(Constant::Integer(slot as i64)));
        let target = self.copy_to_gpr(target, form)?;
        let owner = self.copy_to_gpr(owner, form)?;
        let slot = self.copy_to_gpr(slot, form)?;
        let implementation = self.copy_to_gpr(implementation, form)?;
        let result = *self.specs.get(implementation.1).args.last().unwrap();
        // allow sloppy int/uint return types.
        let int = self.specs.simple(self.goos.st.intern("int"));
        let uint = self.specs.simple(self.goos.st.intern("uint"));
        let result = self.register_type(result);
        let integer_return = (ret == int && result == uint) || (ret == uint && result == int);
        // A method declared none may leave an unused value in v0.
        if self.specs.get(ret).base != sym!("none")
            && !integer_return
            && !self.typespec_matches(ret, result, at)?
        {
            return Err(name.err(format!(
                "method should return {}, got {}",
                self.specs.format(ret, &self.goos.st),
                self.specs.format(result, &self.goos.st)
            )));
        }
        self.call(target, &[owner, slot, implementation], form, true)?;
        Ok(())
    }

    fn declarations(
        &self,
        args: &mut ListIterator,
        segment: usize,
    ) -> Result<LambdaDeclarations, Error> {
        let mut declarations = LambdaDeclarations {
            segment,
            ..Default::default()
        };
        let heap = &self.goos.heap;
        while let Value::Pair(body) = args.p.value
            && let Value::Pair(first) = heap.pairs.get(body).car.value
            && heap.pairs.get(first).car.symi_e().ok() == Some(sym!("declare"))
        {
            args.next_e(heap)?;
            let mut options = it(heap.pairs.get(first).cdr);
            while let Some(option) = options.next(heap) {
                let mut parts = it(option?);
                let key = parts.next_e(heap)?;
                let flag = match key.symi_e()? {
                    sym!("segment") => {
                        let [name] = parts.collect_exact(heap)?;
                        let segment = self.goos.st.lookup(name.symi_e()?);
                        declarations.segment = segment_idx_from_nickname(segment)
                            .ok_or_else(|| name.err("unknown segment"))?;
                        continue;
                    }
                    sym!("asm-func") => &mut declarations.asm_func,
                    sym!("no-gp") => &mut declarations.no_gp,
                    sym!("stack-reg") => &mut declarations.stack_reg,
                    _ => return Err(key.err("unsupported declaration")),
                };
                parts.ended_e()?;
                if *flag {
                    return Err(key.err("duplicate lambda declaration"));
                }
                *flag = true;
            }
        }
        Ok(declarations)
    }

    // Keep the body as source until we know if this is an immediate application.
    fn compile_lambda(&mut self, mut args: ListIterator) -> Result<Val, Error> {
        let mut behavior = None;
        let mut class = None;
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
                    sym!(":class") => class = Some(options.next_e(&self.goos.heap)?.symi_e()?),
                    sym!(":type") => behavior = Some(options.next_e(&self.goos.heap)?.symi_e()?),
                    _ => return Err(key.err("unsupported lambda option")),
                }
            }
            list = args.next_e(&self.goos.heap)?;
        }
        if class == Some(sym!("behavior")) {
            if behavior.is_none() {
                return Err(list.err("behavior requires :type"));
            }
        } else if class.is_some() || behavior.is_some() {
            return Err(list.err("unsupported lambda class or type"));
        }
        let params = self.parse_parameters(list)?;
        let declarations = self.declarations(&mut args, MAIN_SEGMENT)?;
        let lambda = Lambda {
            declarations,
            behavior,
            method_type: None,
            name,
            params,
            body: args.p,
        };
        Ok(self.simple_val("function", ValKind::Lambda(Box::new(lambda))))
    }

    fn reserve_stack(&mut self, bytes: u32, align: u32, form: Object) -> Result<i32, Error> {
        if self.current.function.asm {
            return Err(form.err("asm-func manages its own stack frame"));
        }
        let used = &mut self.current.function.local_bytes;
        let start = used.next_multiple_of(align);
        *used = start
            .checked_add(bytes)
            .filter(|&n| n <= i16::MAX as u32 - STACK_HEADER_SIZE)
            .ok_or_else(|| form.err("stack frame too large"))?;
        Ok((STACK_HEADER_SIZE + start) as i32)
    }

    fn bind_stack(&mut self, ty: TypeSpecId, value: Val, form: Object) -> Result<Binding, Error> {
        let layout = self.field_layout(ty, false, form)?;
        let offset = self.reserve_stack(layout.size, layout.align.into(), form)?;
        let pointer = self.specs.intern(sym!("pointer"), &[ty], None);
        let slot = StackSlot { offset, pointer };
        self.store_memory(slot.address(), ty, value, form)?;
        Ok(Binding::Stack(slot))
    }

    fn apply_lambda(
        &mut self,
        lambda: Lambda,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        if !lambda.params.keywords.is_empty() {
            return Err(form.err("immediately applied lambdas do not support &key"));
        }
        if lambda.declarations.asm_func || lambda.declarations.no_gp {
            return Err(form.err("unexpected function declaration in let"));
        }
        let stack = lambda.declarations.stack_reg;
        let mut scope = Scope::new();
        for (i, (name, ty)) in lambda.params.all.into_iter().enumerate() {
            let arg = args.next_e(&self.goos.heap)?;
            let value = self.compile_form(arg, false)?;
            let (dst, arg_ty) = if stack {
                self.to_reg(value, arg)?
            } else if self.value_type(value.ty, arg)?.is_some_and(|v| v.fpr) {
                let dst = self.new_reg(RegKind::Fpr);
                let ty = self.move_to(IrReg::VReg(dst), value, MovePolicy::Coalesce, arg)?;
                (dst, ty)
            } else {
                self.copy_to_gpr(value, arg)?
            };
            if let Some(expected) = ty {
                self.check_argument(i, expected, arg_ty, arg)?;
            }
            let ty = ty.unwrap_or(arg_ty);
            let binding = if stack {
                self.bind_stack(ty, Val::reg(arg_ty, dst, false), arg)?
            } else {
                Binding::Register(IrReg::VReg(dst))
            };
            scope.insert(name, (binding, ty));
        }
        args.ended_e()?;
        self.current.scopes.push(scope);
        let result = self.compile_body(lambda.body, false);
        self.current.scopes.pop();
        let value = result?;
        if matches!(value.kind, ValKind::None) {
            return Ok(value);
        }
        let (reg, ty) = self.copy_to_gpr(value, form)?;
        Ok(Val::reg(ty, reg, false))
    }

    fn emit(&mut self, ir: Ir, form: Object) -> Result<(), Error> {
        if !self.emit_enabled {
            return Err(form.err("cannot emit code in a constant expression"));
        }
        self.current.function.code.push(ir);
        Ok(())
    }

    fn is_quadword(&mut self, ty: TypeSpecId, form: Object) -> Result<bool, Error> {
        Ok(self.value_type(ty, form)?.is_some_and(|v| v.size == 16))
    }

    fn new_gpr_for_type(&mut self, ty: TypeSpecId, form: Object) -> Result<VRegId, Error> {
        let wide = self.is_quadword(ty, form)?;
        let reg = self.new_gpr();
        self.current.function.regs[reg.index()].wide = wide;
        Ok(reg)
    }

    fn new_gpr(&mut self) -> VRegId {
        self.new_reg(RegKind::Gpr)
    }

    fn new_reg(&mut self, kind: RegKind) -> VRegId {
        let regs = &mut self.current.function.regs;
        let id = VRegId(regs.len() as u32);
        regs.push(VRegDef {
            kind,
            wide: false,
            single_web: false,
            debug_name: String::new(),
        });
        id
    }

    fn move_to(
        &mut self,
        dst: IrReg,
        value: Val,
        policy: MovePolicy,
        form: Object,
    ) -> Result<TypeSpecId, Error> {
        // A load into a hardware register must stand on its own in a jump delay slot.
        if let IrReg::Hreg(reg) = &dst {
            match value.kind {
                ValKind::Global(name) if matches!(reg, Register::Gpr(_)) => {
                    self.emit(Ir::LoadGlobal(dst, name), form)?;
                    return Ok(value.ty);
                }
                ValKind::Deref { addr, element }
                    if let (op, kind) = self.load_op(element, form)?
                        && kind.matches(reg) =>
                {
                    self.load_memory(dst, op, *addr, form)?;
                    return Ok(value.ty);
                }
                _ => (),
            }
        }
        // A pending cond destination still needs a patchable copy.
        if let IrReg::VReg(reg) = dst {
            if let Some(n) = value.integer() {
                self.load_integer(reg, n, form)?;
                return Ok(value.ty);
            }
            if let ValKind::Constant(Constant::Float(n)) = value.kind {
                self.emit(Ir::Float(reg, n), form)?;
                return Ok(value.ty);
            }
        }
        let (src, ty) = match value.kind {
            ValKind::None => (IrReg::Hreg(gprr(Gpr::R0)), value.ty),
            ValKind::Symbol(sym!("#f")) => (IrReg::Hreg(gprr(Gpr::S7)), value.ty),
            ValKind::Hreg(reg) => (IrReg::Hreg(reg), value.ty),
            _ => {
                let (reg, ty) = self.to_reg(value, form)?;
                (IrReg::VReg(reg), ty)
            }
        };
        self.emit(
            Ir::Move {
                dst,
                src,
                width: MoveWidth::Infer,
                policy,
            },
            form,
        )?;
        Ok(ty)
    }

    fn copy_reg(&mut self, dst: VRegId, src: VRegId, form: Object) -> Result<(), Error> {
        self.emit(Ir::copy(IrReg::VReg(dst), IrReg::VReg(src)), form)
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

    fn add_gpr(&mut self, a: AsmOperand, b: AsmOperand, form: Object) -> Result<VRegId, Error> {
        let dst = self.new_gpr();
        self.emit(Ir::Asm(Opcode::Daddu, [VReg(dst), a, b].into()), form)?;
        Ok(dst)
    }

    fn add_displacement(
        &mut self,
        base: AsmOperand,
        offset: i32,
        form: Object,
    ) -> Result<VRegId, Error> {
        if offset == 0 {
            return self.add_gpr(gpr(Gpr::R0), base, form);
        }
        if let Ok(n) = i16::try_from(offset) {
            let dst = self.new_gpr();
            let imm = Ee(Operand::Immediate(Immediate::I16(n)));
            self.emit(Ir::Asm(Opcode::Daddiu, [VReg(dst), base, imm].into()), form)?;
            return Ok(dst);
        }
        let reg = self.new_gpr();
        self.load_integer(reg, i64::from(offset), form)?;
        self.add_gpr(VReg(reg), base, form)
    }

    fn scaled_index(&mut self, index: Val, scale: i32, form: Object) -> Result<VRegId, Error> {
        let ty = index.ty;

        if scale == 1 {
            return self.to_reg_kind(index, RegKind::Gpr, form);
        }
        if (scale as u64).is_power_of_two() {
            let reg = self.to_reg_kind(index, RegKind::Gpr, form)?;
            return self.shift_gpr(reg, Opcode::Dsll, scale.trailing_zeros() as u8, form);
        }
        let op = match self.math_mode(ty, form)? {
            MathMode::Int => Opcode::Mult,
            MathMode::Uint => Opcode::Multu,
            MathMode::Float => unreachable!(),
        };
        let factor = self.new_gpr();
        self.load_integer(factor, i64::from(scale), form)?;
        let reg = self.to_reg_kind(index, RegKind::Gpr, form)?;
        let product = self.new_gpr();
        self.emit(Ir::Asm(op, [VReg(product), VReg(factor), VReg(reg)].into()), form)?;
        Ok(product)
    }

    fn load_memory(
        &mut self,
        dst: IrReg,
        op: Opcode,
        addr: Val,
        form: Object,
    ) -> Result<(), Error> {
        let (base, offset) = self.memory_address(addr, form)?;
        let offset = Ee(Operand::Immediate(Immediate::AddrOffsetI16(offset)));
        self.emit(Ir::Asm(op, [dst.operand(), offset, base.operand()].into()), form)
    }

    fn load_op(&mut self, ty: TypeSpecId, form: Object) -> Result<(Opcode, RegKind), Error> {
        Ok(match self.value_type(ty, form)? {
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
                    (16, _) => Opcode::Lq,
                    _ => return Err(form.err("unsupported load size")),
                };
                (op, RegKind::Gpr)
            }
        })
    }

    fn memory_address(&mut self, addr: Val, form: Object) -> Result<(IrReg, i16), Error> {
        if let ValKind::Offset {
            base: Some(base),
            index,
            scale,
            offset: offset @ -32768..=32767,
        } = addr.kind
        {
            let pointer = self.specs.get(base.ty).base == sym!("pointer");
            let mut reg = self.to_gpr(*base, form)?.0;
            if let Some(index) = index {
                let i = self.scaled_index(*index, scale, form)?;
                reg = IrReg::VReg(if pointer || !(scale as u32).is_power_of_two() {
                    self.add_gpr(reg.operand(), VReg(i), form)?
                } else {
                    self.add_gpr(VReg(i), reg.operand(), form)?
                });
            }
            return Ok((reg, offset as i16));
        }
        Ok((self.to_gpr(addr, form)?.0, 0))
    }

    fn to_reg(&mut self, val: Val, form: Object) -> Result<(VRegId, TypeSpecId), Error> {
        let mut ty = val.ty;
        let dst;
        let ir = match val.kind {
            ValKind::Reg { reg, .. } => return Ok((reg, ty)),
            ValKind::None => return Err(form.err("expected a value")),
            ValKind::Hreg(_) | ValKind::Constant(_) => {
                dst = match val.kind {
                    ValKind::Constant(Constant::Float(_)) | ValKind::Hreg(Register::Fpr(_)) => {
                        self.new_reg(RegKind::Fpr)
                    }
                    ValKind::Hreg(_) => self.new_gpr_for_type(ty, form)?,
                    _ => self.new_gpr(),
                };
                self.move_to(IrReg::VReg(dst), val, MovePolicy::Coalesce, form)?;
                return Ok((dst, ty));
            }
            ValKind::String(_) | ValKind::Static(_) => {
                let id = self.static_id(val, form)?;
                dst = self.new_gpr();
                if self.objects[id].segment == self.current.function.segment {
                    Ir::Static(dst, Address::Data(id))
                } else {
                    self.emit(Ir::AddressHi(dst, Address::Data(id)), form)?;
                    Ir::AddressLo(dst, dst)
                }
            }
            ValKind::Quadword(bits) => {
                let reg = self.pack_quadword(bits, [None, None], form)?;
                return Ok((reg, ty));
            }
            ValKind::EmptyList => {
                dst = self.new_gpr();
                let offset = Ee(Operand::Immediate(Immediate::I16(-10)));
                Ir::Asm(Opcode::Daddiu, [VReg(dst), gpr(Gpr::S7), offset].into())
            }
            ValKind::Symbol(sym!("#f")) => {
                dst = self.new_gpr();
                Ir::copy(IrReg::VReg(dst), IrReg::Hreg(gprr(Gpr::S7)))
            }
            ValKind::Symbol(name) => {
                dst = self.new_gpr();
                Ir::Symbol(dst, name)
            }
            ValKind::Offset {
                base,
                index,
                scale,
                offset,
            } => {
                let base = base
                    .map(|b| self.gpr_source(*b, form).map(|r| r.0.operand()))
                    .transpose()?;
                let address = match (base, index) {
                    // MATCH -- this is bogus
                    (Some(base), Some(index))
                        if matches!(base, Ee(_)) || self.is_offset(ty, form)? =>
                    {
                        let base = self.add_displacement(base, offset, form)?;
                        let index = self.scaled_index(*index, scale, form)?;
                        self.add_gpr(VReg(base), VReg(index), form)?
                    }
                    (Some(base), Some(index)) => {
                        let index = self.scaled_index(*index, scale, form)?;
                        let delta = self.add_displacement(VReg(index), offset, form)?;
                        self.add_gpr(VReg(delta), base, form)?
                    }
                    (Some(base), None) => self.add_displacement(base, offset, form)?,
                    (None, Some(index)) => {
                        let index = self.scaled_index(*index, scale, form)?;
                        if offset == 0 {
                            index
                        } else {
                            self.add_displacement(VReg(index), offset, form)?
                        }
                    }
                    (None, None) => {
                        let reg = self.new_gpr();
                        self.load_integer(reg, i64::from(offset), form)?;
                        reg
                    }
                };
                return Ok((address, ty));
            }
            ValKind::Deref { addr, element } => {
                let (op, kind) = self.load_op(element, form)?;
                dst = self.new_reg(kind);
                self.current.function.regs[dst.index()].wide = matches!(op, Opcode::Lq);
                self.load_memory(IrReg::VReg(dst), op, *addr, form)?;
                return Ok((dst, ty));
            }
            ValKind::Global(name) => {
                dst = self.new_gpr();
                Ir::LoadGlobal(IrReg::VReg(dst), name)
            }
            ValKind::Method(value, _) => return self.to_reg(*value, form),
            ValKind::Lambda(lambda) => {
                dst = self.new_gpr();
                let (id, signature) = self.lower_lambda(*lambda, form)?;
                ty = signature;
                if self.functions[id].segment == self.current.function.segment {
                    Ir::Static(dst, Address::Function(id))
                } else {
                    self.emit(Ir::AddressHi(dst, Address::Function(id)), form)?;
                    Ir::AddressLo(dst, dst)
                }
            }
        };
        self.emit(ir, form)?;
        Ok((dst, ty))
    }

    fn lower_lambda(&mut self, lambda: Lambda, form: Object) -> Result<(usize, TypeSpecId), Error> {
        let caller = std::mem::take(&mut self.current);
        let method = lambda.method_type.zip(lambda.name);
        let previous = std::mem::replace(&mut self.goos.current_method, method);
        let enabled = std::mem::replace(&mut self.emit_enabled, true);
        let result = self.compile_function(lambda, form);
        self.emit_enabled = enabled;
        self.goos.current_method = previous;
        let function = std::mem::replace(&mut self.current, caller).function;
        let ty = result?;
        let id = self.functions.len();
        self.functions.push(function);
        Ok((id, ty))
    }

    fn compile_function(&mut self, lambda: Lambda, form: Object) -> Result<TypeSpecId, Error> {
        let args = crate::ir::ARG_REGS;
        if lambda.params.all.len() > args.len() {
            return Err(form.err("too many function arguments"));
        }
        if lambda.declarations.stack_reg {
            return Err(form.err("stack-reg requires a let binding"));
        }
        self.current.function.asm = lambda.declarations.asm_func;
        self.current.function.no_gp = lambda.declarations.no_gp;
        self.current.function.segment = lambda.declarations.segment;
        self.current.function.name = lambda.name;
        self.current.behavior = lambda.behavior;
        let mut scope = Scope::new();
        let mut types = Vec::new();
        for ((name, ty), arg) in lambda.params.all.into_iter().zip(args) {
            let ty = ty.unwrap_or_else(|| self.specs.simple(self.goos.st.intern("object")));
            let reg = self.new_gpr_for_type(ty, form)?;
            self.emit(Ir::copy(IrReg::VReg(reg), IrReg::Hreg(gprr(arg))), form)?;
            self.current.params.push((reg, ty));
            scope.insert(name, (Binding::Register(IrReg::VReg(reg)), ty));
            types.push(ty);
        }
        self.current.scopes.push(scope);
        let value = self.compile_block(Symbol::Interned(sym!("#f")), lambda.body, form)?;
        types.push(if self.current.function.asm {
            self.specs.simple(sym!("object"))
        } else {
            self.finish_function(value, form)?
        });
        Ok(self
            .specs
            .intern(self.goos.st.intern("function"), &types, lambda.behavior))
    }

    fn finish_function(&mut self, result: Val, form: Object) -> Result<TypeSpecId, Error> {
        self.move_to(IrReg::Hreg(gprr(Gpr::V0)), result, MovePolicy::Coalesce, form)
    }
}
