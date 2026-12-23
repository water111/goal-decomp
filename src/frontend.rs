//! This file implements the compiler's frontend, the framework used to compile functions.

mod arithmetic;
mod asm;
mod constant;
mod inline;
mod registers;
mod state;
mod static_data;
mod vu_micromode;

use crate::codegen::Codegen;
use crate::definition::{DefKey, DefinitionContext};
use crate::ee::{Gpr, Immediate, Opcode, Operand, Register, gprr};
use crate::goos::Goos;
use crate::intern::{SymId, sym};
use crate::ir::AsmOperand::{self, Ee, VReg};
use crate::ir::{
    Address, BranchCondition, Constant, Function, Ir, IrReg, LabelId, LoadKind, MemoryLayout, MovePolicy,
    MoveWidth, RegKind, StackSlot, StaticData, VRegDef, VRegId, gpr, imm,
};
use crate::objectfile::{MAIN_SEGMENT, TOP_LEVEL_SEGMENT, segment_idx_from_nickname};
use crate::project::CompilerSettings;
use crate::read::SpanRef;
use crate::scheme_object::{
    ClosureId, Error, KeywordParam, ListIterator, Object, Pair, Symbol, Value, it,
};
use crate::type_system::{
    Array, BitField, POINTER_SIZE, STRUCTURE_ALIGNMENT, Type, TypeKind, TypeSpecId, TypeSpecTable, ValueType,
};
use crate::val::{
    InlineFunction, InlineMode, Lambda, LambdaDeclarations, LambdaParameters, Val, ValKind,
};
use constant::Arithmetic;
use registers::Access;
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
    Bint,
}

impl MathMode {
    fn is_signed(self) -> bool {
        matches!(self, Self::Int | Self::Bint)
    }

    /// Check whether an implicit coercion can leave the value's bits unchanged.
    fn check_implicit_noop_coercion(self, target: Self, form: Object) -> Result<(), Error> {
        match (self, target) {
            (from, to) if from == to => Ok(()),
            (Self::Int, Self::Uint) | (Self::Uint, Self::Int) => Ok(()),
            _ => Err(form.err("numeric coercion is not implemented")),
        }
    }

    fn reg_kind(self) -> RegKind {
        match self {
            Self::Float => RegKind::Fpr,
            Self::Int | Self::Uint | Self::Bint => RegKind::Gpr,
        }
    }
}

struct BoundArg {
    form: Object,
    method_default: bool,
}

impl BoundArg {
    fn explicit(form: Object) -> Self {
        Self {
            form,
            method_default: false,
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

enum Binding {
    Register(IrReg),
    Stack(StackSlot),
}

type Scope = BTreeMap<Symbol, (Binding, TypeSpecId)>;

/// A typed place at a byte offset from a base: a structure field or an array element.
struct Slot {
    ty: TypeSpecId,
    offset: i64,
    inline: bool,
    array: Option<Array>,
}

enum Member {
    Bits(BitField),
    Slot(Slot),
}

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
    extern_labels: bool,
}

// Stop the Scheme printer early, even for a large generated form.
struct FormPreview(String);

impl std::fmt::Write for FormPreview {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        let remaining = 240 - self.0.len();
        if text.len() > remaining {
            self.0.push_str(&text[..text.floor_char_boundary(remaining)]);
            return Err(std::fmt::Error);
        }
        self.0.push_str(text);
        Ok(())
    }
}

pub(crate) struct FileCompiler<'a> {
    pub goos: &'a mut Goos,
    pub specs: &'a mut TypeSpecTable,
    pub defs: DefinitionContext<'a>,
    settings: &'a CompilerSettings,
    codegen: &'a Codegen,
    default_segment: usize,
    current: FunctionEnv,
    functions: Vec<Function>,
    objects: Vec<StaticData>,
    strings: BTreeMap<(usize, String), usize>,
    /// False while compiling static data, which must not need code to compute.
    emit_enabled: bool,
    depth: usize,
    macro_site: Option<SpanRef>,
    reported_form: bool,
    inline_preference: Option<bool>,
    inlining: Vec<(Option<SymId>, SymId)>,
}

impl<'a> FileCompiler<'a> {
    pub fn new(
        goos: &'a mut Goos,
        specs: &'a mut TypeSpecTable,
        defs: DefinitionContext<'a>,
        settings: &'a CompilerSettings,
        codegen: &'a Codegen,
    ) -> Self {
        Self {
            goos,
            specs,
            defs,
            settings,
            codegen,
            default_segment: MAIN_SEGMENT,
            current: FunctionEnv::default(),
            functions: Vec::new(),
            objects: Vec::new(),
            strings: BTreeMap::new(),
            emit_enabled: true,
            depth: 0,
            macro_site: None,
            reported_form: false,
            inline_preference: None,
            inlining: Vec::new(),
        }
    }

    pub fn compile_file(&mut self, code: Object, name: &str) -> Result<Vec<u8>, Error> {
        self.current.function.segment = TOP_LEVEL_SEGMENT;
        let mut body = it(code);
        let mut debug_load = true;
        for option in self.declaration_options(&mut body)? {
            let mut parts = it(option);
            let key = parts.next_e(&self.goos.heap)?;
            match key.symi_e()? {
                sym!("segment") => self.default_segment = self.declared_segment(parts)?,
                sym!("debug-load") => {
                    let [value] = parts.collect_exact(&self.goos.heap)?;
                    debug_load = value.bool_e()?;
                }
                _ => return Err(key.err("only segment and debug-load can be declared at file scope")),
            }
        }

        let mut forms = body.p;
        if !debug_load {
            // Guard initialization with (cond (*debug-segment* ...)).
            let at = code.span_e()?;
            let debug = Object::make_symbol(self.goos.st.intern("*debug-segment*"), at);
            let cond = Object::make_symbol(sym!("cond"), at);
            let heap = &mut self.goos.heap;
            let clause = heap.alloc_pair_obj(debug, forms, Some(at));
            let guard = heap.alloc_list(&[cond, clause], at);
            forms = heap.alloc_list(&[guard], at);
        }
        let result = self.compile_block(Symbol::Interned(sym!("#f")), forms, code)?;
        self.move_to(IrReg::Hreg(gprr(Gpr::V0)), &result, MovePolicy::Coalesce, code)?;
        self.functions
            .push(std::mem::take(&mut self.current.function));
        self.codegen.generate(name, &self.goos.st, &mut self.functions, &self.objects)
            .map_err(|e| code.err(e))
    }

    fn ty(&mut self, name: &str) -> TypeSpecId {
        self.specs.simple(self.goos.st.intern(name))
    }

    fn simple_val(&mut self, ty: &str, kind: ValKind) -> Val {
        Val::new(self.ty(ty), kind)
    }

    fn asm<const N: usize>(
        &mut self,
        op: Opcode,
        operands: [AsmOperand; N],
        form: Object,
    ) -> Result<(), Error> {
        self.emit(Ir::Asm(op, operands.into()), form)
    }

    fn none(&mut self) -> Val {
        self.simple_val("none", ValKind::None)
    }

    fn compile_body(&mut self, body: Object, statement_position: bool) -> Result<Val, Error> {
        let mut forms = it(body);
        while let Some(form) = forms.next(&self.goos.heap) {
            let form = form?;
            let discard = statement_position || !forms.ended();
            let result = self.compile_form(form, discard)?;
            if !discard {
                return Ok(result);
            }
            if !matches!(result.kind, ValKind::None | ValKind::Hreg(_)) {
                self.to_reg(&result, form)?;
            }
        }
        Ok(self.none())
    }

    /// Compile a form: constants are folded, and anything else is compiled from its expansion.
    fn compile_form(&mut self, form: Object, statement_position: bool) -> Result<Val, Error> {
        self.with_expanded_form(form, |this, form| match this.fold_expanded(form)? {
            (_, Some(c)) => Ok(c.into_val()),
            (form, None) => match form.value {
                Value::String(id) => Ok(this.simple_val("string", ValKind::String(id))),
                Value::Symbol(sym) => this.compile_symbol(form, sym),
                Value::Pair(_) => this.compile_pair(form, statement_position),
                _ => Err(form.err("unsupported form")),
            },
        })
    }

    pub(crate) fn quoted_symbol(&self, form: Object) -> Option<SymId> {
        let [op, value] = it(form).collect_exact(&self.goos.heap).ok()?;
        if op.symi_e().ok()? == sym!("quote") {
            value.symi_e().ok()
        } else {
            None
        }
    }

    fn new_args(&self, args: &mut ListIterator) -> Result<(Object, Object, SymId), Error> {
        let heap = args.next_e(&self.goos.heap)?;
        let spec = args.next_e(&self.goos.heap)?;
        let name = self
            .quoted_symbol(spec)
            .ok_or_else(|| spec.err("expected a quoted type"))?;
        Ok((heap, spec, name))
    }

    fn new_inline_array(
        &mut self,
        heap: Object,
        on_stack: bool,
        element: Object,
        count: Object,
        form: Object,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let name = self
            .quoted_symbol(element)
            .ok_or_else(|| element.err("expected a quoted type"))?;
        let ty = self.specs.simple(name);
        let inline = self.value_type(ty)?.is_none();
        let stride = self.field_layout(ty, inline, form)?.stride;
        let array = self.specs.intern(sym!("inline-array"), &[ty], None);
        if on_stack {
            let length = self.constant_u32(count)?;
            let bytes = length
                .checked_mul(stride)
                .ok_or_else(|| count.err("array size overflow"))?;
            let base = self.stack_address(array, bytes, form)?;
            if !inline || bytes == 0 || self.quoted_symbol(heap) == Some(sym!("stack-no-clear")) {
                return Ok(base);
            }

            let base = self.to_reg(&base, form)?;
            let init = self.inline_constructor(name, form)?;
            for i in 0..length {
                let element = Val::reg(ty, base);
                let addr = if i == 0 { element.kind } else { element.displaced((i * stride) as i64) };
                if let Some(f) = &init {
                    let args = it(Object::empty_list());
                    self.call_inline_constructor(f.clone(), Val::new(ty, addr), args, form)?;
                } else {
                    let new = self.get_method_of_type(name, sym!("new"), form)?;
                    let allocation = self.simple_val("symbol", addr);
                    let runtime_type = self.simple_val("type", ValKind::Global(name));
                    self.call_values(new, vec![allocation, runtime_type], form, true)?;
                }
            }
            return Ok(Val::reg(array, base));
        }
        let malloc = self.goos.st.intern("malloc");
        let malloc = self.global(malloc, at)?;
        let heap = self.compile_form(heap, false)?;
        let size = self.compile_form(count, false)?;
        if self.math_mode(size.ty, count)? == MathMode::Float {
            return Err(count.err("expected an integer count"));
        }
        let int = self.ty("int");
        let size = match size.integer() {
            _ if stride == 1 => size,
            Some(n) => {
                let bytes = n.checked_mul(stride.into()).ok_or_else(|| count.err("array size overflow"))?;
                Val::new(int, ValKind::Constant(Constant::Int(bytes)))
            }
            None => {
                let scale = i32::try_from(stride).map_err(|_| count.err("array stride out of range"))?;
                Val::reg(int, self.scaled_index(&size, scale, form)?)
            }
        };
        let mut result = self.call_values(malloc, vec![heap, size], form, false)?;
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
            Binding::Stack(slot) => {
                let kind = ValKind::Stack { slot: *slot, element: *ty };
                Val::new(self.register_type(*ty), kind)
            }
            Binding::Register(IrReg::VReg(reg)) => Val::new(*ty, ValKind::Local(*reg)),
            Binding::Register(IrReg::Hreg(reg)) => Val::new(*ty, ValKind::Hreg(reg.clone())),
            _ => unreachable!(),
        })
    }

    fn compile_symbol(&mut self, form: Object, sym: Symbol) -> Result<Val, Error> {
        if let Some(value) = self.symbol_value(sym) {
            return Ok(value);
        }
        self.global(form.symi_e()?, form.span_e()?)
    }

    fn global(&mut self, name: SymId, at: SpanRef) -> Result<Val, Error> {
        Ok(Val::new(self.defs.lookup_global(&self.goos.st, name, at)?, ValKind::Global(name)))
    }

    /// A local variable or special symbol. These shadow constants and globals.
    fn symbol_value(&mut self, sym: Symbol) -> Option<Val> {
        match sym {
            _ if let Some(local) = self.lookup_local(sym) => Some(local),
            Symbol::Interned(name) => self.special_symbol(name),
            _ => None,
        }
    }

    fn special_symbol(&mut self, name: SymId) -> Option<Val> {
        if name == sym!("hi") {
            return Some(self.simple_val("int", ValKind::Hreg(Register::Hi)));
        }
        if name == sym!("lo") {
            return Some(self.simple_val("int", ValKind::Hreg(Register::Lo)));
        }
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
        if let Some(reg) = asm::vu_register(text) {
            let ty = if matches!(reg, Register::Vf(_)) { "uint128" } else { "uint" };
            return Some(self.simple_val(ty, ValKind::Hreg(reg)));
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

    /// Expand macros and symbol macros (defconstant) at the point of use.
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
        } else if let Value::Symbol(sym @ Symbol::Interned(name)) = form.value
            && let Some(at) = form.span
            && self.symbol_value(sym).is_none()
            && let Some(value) = self.defs.try_lookup_constant(name, at)
        {
            self.with_expanded_form(value, compile)
        } else {
            compile(self, form).map_err(|mut e| {
                // Only the innermost failing expression is useful as macros unwind.
                if self.macro_site.is_some()
                    && !self.reported_form
                    && matches!(form.value, Value::Pair(_))
                {
                    self.reported_form = true;
                    let mut preview = FormPreview(String::new());
                    if form.write(&self.goos.heap, &self.goos.st, &mut preview).is_err() {
                        preview.0.push_str("...");
                    }
                    e.err.push_str("\nwhile compiling:\n  ");
                    e.err.push_str(&preview.0);
                }
                e
            })
        };
        self.depth -= 1;
        result
    }

    /// Objects created by a macro expansion take the location of the macro call,
    /// so the expanded code can be compiled outside of the expansion.
    fn stamp(&mut self, mut obj: Object, site: SpanRef) -> Object {
        if obj.span.is_some() {
            return obj;
        }
        obj.span = Some(site);
        if let Value::Pair(id) = obj.value {
            let Pair { car, cdr } = self.goos.heap.pairs.get(id);
            let (car, cdr) = (*car, *cdr);
            let car = self.stamp(car, site);
            let cdr = self.stamp(cdr, site);
            *self.goos.heap.pairs.get_mut(id) = Pair { car, cdr };
        }
        obj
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
            .map(|expanded| self.stamp(expanded, site))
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
            return self.compile_computed_call(head, args, form, statement_position);
        }
        let op = head.symi_e()?;
        let at = head.span.or(form.span).ok_or("missing source location")?;
        if let Some(op) = Arithmetic::lookup(op) {
            return self.compile_arithmetic(op, form, args);
        }
        if let Some(op) = asm::Asm::lookup(op) {
            return self.compile_asm(op, args, form);
        }
        match op {
            sym!("deftype") => self.deftype(args).map(|()| self.none()),
            sym!("deftype-extern") => self.deftype_extern(args).map(|()| self.none()),
            sym!("defun-extern") => self.defun_extern(args).map(|()| self.none()),
            sym!("defvu") => self.defvu(args, form, statement_position),
            sym!("defmethod") => self.defmethod(args, form, self.default_segment, statement_position),
            sym!("defenum") => self.defenum(args).map(|()| self.none()),
            sym!("define-extern") | sym!("defconstant") | sym!("defmacro") => {
                self.define_name(op, args, at).map(|()| self.none())
            }
            sym!("define-state-handlers") => self.define_state_handlers(args),
            sym!("define-state") => self.define_state(args, form),
            sym!("define") => self.compile_define(args, form, at, statement_position),
            sym!("with-inline") => self.compile_with_inline(args, statement_position),
            sym!("inline") => Err(form.err("inline must appear in the head of a call")),
            sym!("current-function-param") => self.function_param(args),
            sym!("quote") => self.compile_quote(args),
            sym!("lambda") => {
                let lambda = self.compile_lambda(args)?;
                self.lower(lambda, form)
            }
            sym!("new") => self.compile_new(args, form, statement_position),
            sym!("the") | sym!("the-as") => self.compile_cast(op, args, form),
            sym!("method") => self.compile_method(args, form),
            sym!("method-id") => {
                let [owner, name] = args.collect_exact(&self.goos.heap)?;
                let (id, _, _) = self.method_signature(owner.symi_e()?, name.symi_e()?, form)?;
                Ok(self.simple_val("int", ValKind::Constant(Constant::Int(id as i64))))
            }
            sym!("type-of") => {
                let [arg] = args.collect_exact(&self.goos.heap)?;
                let value = self.compile_form(arg, false)?;
                self.runtime_type(value, form)
            }
            sym!("->") => self.compile_deref(args),
            sym!("&") => {
                let [place] = args.collect_exact(&self.goos.heap)?;
                self.address_of(place)
            }
            sym!("&+") => self.compile_pointer_add(form, args),
            sym!("car") | sym!("cdr") => self.compile_car_cdr(op, args, form),
            sym!("lognot") => self.compile_lognot(form, args),
            sym!("abs") | sym!("sqrtf") => self.compile_abs_or_sqrt(op, form, args),
            sym!("ash") => self.compile_ash(form, args),
            sym!("set!") => {
                let result = self.compile_set(args, form)?;
                Ok(if statement_position { self.none() } else { result })
            }
            sym!("begin") => self.compile_begin(args.p, statement_position),
            sym!("block") => {
                let name = args.next_e(&self.goos.heap)?.sym_e()?;
                self.compile_block(name, args.p, form)
            }
            sym!("return-from") => self.compile_return_from(args, form),
            sym!("cond") => self.compile_cond(args, form),
            sym!("and") | sym!("or") => {
                if let Ok([arg]) = it(args.p).collect_exact(&self.goos.heap) {
                    return self.compile_form(arg, statement_position);
                }
                self.compile_and_or(op == sym!("and"), args, form)
            }
            sym!("zero?") | sym!("nonzero?") => {
                // A value-producing zero test initializes its result before evaluating the operand.
                let dst = self.new_gpr();
                self.emit(Self::load_true(dst), form)?;
                let test = self.zero_condition(op, args)?;
                self.finish_zero_test(dst, test, form)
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
                self.comparison_value(condition, form)
            }
            sym!("label&") => self.label_offset(args, form),
            sym!("label") => self.define_label(args).map(|()| self.none()),
            sym!("goto") | sym!("branch") => self.compile_branch(op, args, form, at),
            sym!("rlet") => self.compile_rlet(args, statement_position),
            sym!("aop-align") => {
                let [arg] = args.collect_exact(&self.goos.heap)?;
                let bits = self.constant_u32(arg)?;
                if !matches!(bits, 32 | 64 | 128) {
                    return Err(arg.err("expected 32, 64 or 128 bits"));
                }
                self.emit(Ir::Align(bits / 32), form)?;
                Ok(self.none())
            }
            sym!("none") => args.ended_e().map(|()| self.none()),
            sym!("nop!") | sym!("nop") => {
                args.ended_e()?;
                self.emit(Ir::nop(), form)?;
                Ok(self.none())
            }
            _ => {
                let target = if let Some(local) = self.lookup_local(Symbol::Interned(op)) {
                    local
                } else if let Some(ty) = self.global_function(op, at) {
                    Val::new(ty, ValKind::Global(op))
                } else {
                    return self.call_method(head, args, form);
                };
                self.function_call(target, head, args, form, statement_position, self.inline_preference)
            }
        }
    }

    /// Call a computed function. A lambda in head position is applied in place
    /// instead of being lowered.
    fn compile_computed_call(
        &mut self,
        head: Object,
        args: ListIterator,
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let (value, preference) = self.with_expanded_form(head, |this, head| {
            if let Value::Pair(id) = head.value {
                let pair = this.goos.heap.pairs.get(id);
                match pair.car.symi_e().ok() {
                    Some(sym!("lambda")) => {
                        let lambda = this.compile_lambda(it(pair.cdr))?;
                        let value = this.simple_val("function", ValKind::Lambda(Box::new(lambda)));
                        return Ok((value, None));
                    }
                    Some(sym!("inline")) => {
                        let [func] = it(pair.cdr).collect_exact(&this.goos.heap)?;
                        return Ok((this.compile_form(func, false)?, Some(true)));
                    }
                    _ => {}
                }
            }
            Ok((this.compile_form(head, false)?, this.inline_preference))
        })?;
        if let ValKind::Lambda(lambda) = value.kind {
            return self.apply_lambda(*lambda, args, form);
        }
        self.function_call(value, head, args, form, statement_position, preference)
    }

    /// `define-extern`, `defconstant` and `defmacro`.
    fn define_name(&mut self, op: SymId, mut args: ListIterator, at: SpanRef) -> Result<(), Error> {
        let name = args.next_e(&self.goos.heap)?;
        let at = name.span.unwrap_or(at);
        let id = name.symi_e()?;
        match op {
            sym!("defmacro") => {
                let closure = self.goos.make_macro(args.p)?;
                self.defs.define_macro(id, closure, at)
            }
            sym!("define-extern") => {
                let [spec] = args.collect_exact(&self.goos.heap)?;
                let ty = self.parse_typespec(spec)?;
                self.defs.define_global(id, ty, at)
            }
            _ => {
                let [value] = args.collect_exact(&self.goos.heap)?;
                self.defs.define_constant(id, value, at)
            }
        }
    }

    fn function_param(&mut self, mut args: ListIterator) -> Result<Val, Error> {
        let [index] = args.collect_exact(&self.goos.heap)?;
        let n = self.constant_u32(index)? as usize;
        let &(reg, ty) = self
            .current
            .params
            .get(n)
            .ok_or_else(|| index.err("function parameter index out of bounds"))?;
        Ok(Val::new(ty, ValKind::Local(reg)))
    }

    fn stack_object_size(
        &mut self,
        name: SymId,
        args: &[BoundArg],
        form: Object,
    ) -> Result<u32, Error> {
        let size = self.defs.lookup_type(&self.goos.st, name, form.span_e()?)?.flag_size();
        if name != sym!("array") {
            return Ok(size);
        }

        // The boxed array constructor writes the elements right after the header.
        let [element, count] = args else {
            return Err(form.err("expected array element type and count"));
        };
        let element = match self.quoted_symbol(element.form) {
            Some(name) => name,
            None => element.form.symi_e()?,
        };
        let ty = self.specs.simple(element);
        let stride = self.field_layout(ty, false, form)?.stride;
        self.constant_u32(count.form)?
            .checked_mul(stride)
            .and_then(|bytes| size.checked_add(bytes))
            .ok_or_else(|| form.err("array size overflow"))
    }

    fn compile_new(
        &mut self,
        mut args: ListIterator,
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let (heap, spec, name) = self.new_args(&mut args)?;
        let allocation = self.quoted_symbol(heap);
        let on_stack = match allocation {
            Some(sym!("static")) => return self.new_static(name, args, form),
            Some(sym!("global") | sym!("process") | sym!("debug")) => false,
            Some(sym!("stack") | sym!("stack-no-clear")) => true,
            _ => {
                return Err(heap
                    .err("expected 'static, 'global, 'process, 'stack, 'stack-no-clear or 'debug"));
            }
        };
        if name == sym!("inline-array") {
            let [element, count] = args.collect_exact(&self.goos.heap)?;
            return self.new_inline_array(heap, on_stack, element, count, form);
        }
        if allocation == Some(sym!("stack-no-clear")) {
            args.ended_e()?;
            return self.stack_structure(name, spec, form);
        }
        if on_stack
            && let Some(init) = self.inline_constructor(name, form)?
        {
            let addr = self.stack_structure(name, spec, form)?;
            return self.call_inline_constructor(init, addr, args, form);
        }
        let new = self.get_method_of_type(name, sym!("new"), form)?;
        let args = self.bind_keywords(&new, args, 2, form)?;
        let func = self.copy_to_gpr(&new, form)?;
        let heap_val = if on_stack {
            let size = self.stack_object_size(name, &args, form)?;
            let symbol = self.ty("symbol");
            self.stack_address(symbol, size, form)?
        } else {
            self.compile_form(heap, false)?
        };
        let ty = self.simple_val("type", ValKind::Global(name));
        let mut values = vec![
            self.call_arg(func.1, 0, heap_val, heap, form)?,
            self.call_arg(func.1, 1, ty, spec, form)?,
        ];

        let mut args = args.into_iter();
        let mut array_ty = None;
        if name == sym!("array")
            && let Some(element) = args.next()
        {
            let element = element.form;
            let content = match self.quoted_symbol(element) {
                Some(id) => self.global(id, element.span_e()?)?,
                None => self.compile_form(element, false)?,
            };
            // Only specialize the result when the element type is known at compile time.
            if let ValKind::Global(id) = content.kind
                && self.defs.try_lookup_type_parent(id, element.span).is_some()
            {
                let ty = self.specs.simple(id);
                array_ty = Some(self.specs.intern(name, &[ty], None));
            }
            values.push(self.call_arg(func.1, 2, content, element, form)?);
        }
        let mut result = self.call_with_args(func, values, args, form, statement_position)?;
        if !statement_position && let Some(ty) = array_ty {
            result.ty = ty;
        }
        Ok(result)
    }

    fn compile_cast(&mut self, op: SymId, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        let [spec, expr] = args.collect_exact(&self.goos.heap)?;
        let ty = self.parse_typespec(spec)?;
        let value = self.compile_form(expr, false)?;
        if op == sym!("the-as") || ty == value.ty {
            return Ok(Val::new(ty, value.kind));
        }
        if self.value_type(ty)?.is_some_and(|v| v.fpr)
            || self.value_type(value.ty)?.is_some_and(|v| v.fpr)
        {
            // Both sides must be numbers; only the target's mode picks the opcode.
            let to_float = self.math_mode(ty, form)? == MathMode::Float;
            self.math_mode(value.ty, expr)?;
            let op = if to_float { Opcode::Cvtsw } else { Opcode::Cvtws };
            let src = self.to_vreg(&value, RegKind::Fpr, expr)?;
            let dst = self.new_reg(RegKind::Fpr);
            self.asm(op, [VReg(dst), VReg(src)], form)?;
            return Ok(Val::reg(ty, dst));
        }
        let shift = self.cast_shift(value.ty, ty)?;
        if shift != 0 {
            let mut result = self.fixed_ash(value, MathMode::Int, shift, form)?;
            result.ty = ty;
            return Ok(result);
        }
        Ok(Val::new(ty, value.kind))
    }

    fn compile_method(&mut self, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        let [owner, name] = args.collect_exact(&self.goos.heap)?;
        let method = name.symi_e()?;
        let value = self.compile_form(owner, false)?;
        if let ValKind::Global(id) = value.kind
            && self.specs.get(value.ty).base == sym!("type")
            && self.defs.try_lookup_type(id, owner.span).is_some()
        {
            return self.get_method_of_type(id, method, form);
        }
        let base = self.specs.get(value.ty).base;
        let ty = self.runtime_type(value, form)?;
        self.method_from_type(ty, base, method, form)
    }

    fn compile_car_cdr(&mut self, op: SymId, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let value = self.compile_form(arg, false)?;
        let pair = self.ty("pair");
        if value.ty != self.ty("object") && !self.typespec_matches(pair, value.ty)? {
            return Err(arg.err("expected a pair or object"));
        }
        let base = self.to_vreg(&value, RegKind::Gpr, arg)?;
        self.field_value(Val::reg(pair, base), op, None, form)
    }

    // VU labels are absolute micro PCs, visible across files.
    // CPU labels are relative to a function defined earlier in this file.
    fn label_offset(&mut self, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        let [function, label] = args.collect_exact(&self.goos.heap)?;
        let name = function.symi_e()?;
        let id = label.symi_e()?;
        if let Some(labels) = self.defs.vu_labels(name, form.span_e()?) {
            let address = labels.address(label)?;
            return Ok(self.simple_val("int", ValKind::Constant(Constant::Int(address.into()))));
        }
        let target = self.functions.iter().rev()
            .find(|f| f.name == Some(name))
            .ok_or_else(|| function.err("expected a function defined earlier in this file"))?;
        if !target.exported_labels.iter().any(|&(sym, _)| sym == id) {
            return Err(label.err("unknown label or missing (declare (extern-labels))"));
        }
        let reg = self.gpr_ir(|dst| Ir::LabelOffset(dst, name, id), form)?;
        Ok(Val::reg(self.ty("int"), reg))
    }

    fn define_label(&mut self, mut args: ListIterator) -> Result<(), Error> {
        let [name] = args.collect_exact(&self.goos.heap)?;
        let symbol = name.sym_e()?;
        if self.current.extern_labels && let Symbol::Interned(id) = symbol {
            let function = &mut self.current.function;
            let label = function.new_label();
            function.bind_label(label);
            function.exported_labels.push((id, label));
        }
        let pos = self.current.function.code.len();
        let scope = self.current.labels.last_mut().unwrap();
        if scope.definitions.insert(symbol, pos).is_some() {
            return Err(name.err("duplicate label"));
        }
        Ok(())
    }

    /// `(goto label)` and `(branch test label)`. A branch's value is `#f`, the
    /// fall-through result.
    fn compile_branch(
        &mut self,
        op: SymId,
        mut args: ListIterator,
        form: Object,
        at: SpanRef,
    ) -> Result<Val, Error> {
        let condition = if op == sym!("goto") {
            BranchCondition::Always
        } else {
            let test = args.next_e(&self.goos.heap)?;
            self.compile_branch_condition(test, false)?
        };
        let [name] = args.collect_exact(&self.goos.heap)?;
        let target = self.label_reference(name, at)?;
        self.branch(condition, target, None, form)?;
        if op == sym!("goto") {
            return Ok(self.none());
        }
        let dst = self.gpr_copy(IrReg::Hreg(gprr(Gpr::S7)), form)?;
        let ty = self.ty("symbol");
        Ok(Val::reg(ty, dst))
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

        let name = head.symi_e()?;
        if let Some(f) = self.inline_candidate(Some(base), name, self.inline_preference, form)? {
            let value = self.coerce_call_arg(f.ty, 0, value, receiver, form)?;
            let receiver = self.copy_parameter(value, receiver)?;
            return self.inline_call(name, f, vec![receiver], args, form);
        }
        let (reg, ty) = self.copy_to_gpr(&value, receiver)?;
        let dispatch = Val::reg(ty, reg);
        let owner = self.runtime_type(dispatch, form)?;
        let method = self.method_from_type(owner, base, name, form)?;
        let value = self.coerce_call_arg(method.ty, 0, Val::reg(ty, reg), receiver, form)?;
        let receiver = self.to_vreg(&value, RegKind::Gpr, receiver)?;
        let result = self.compile_call(method, head, vec![receiver], args, form, false)?;
        if self.current.function.asm {
            return Ok(result);
        }
        let (reg, ty) = self.copy_to_gpr(&result, form)?;
        Ok(Val::reg(ty, reg))
    }

    // Fill argument slots with source forms before evaluating them in parameter order.
    fn bind_keywords(
        &mut self,
        target: &Val,
        mut args: ListIterator,
        implicit: usize,
        form: Object,
    ) -> Result<Vec<BoundArg>, Error> {
        let keywords: &[KeywordParam] = match &target.kind {
            ValKind::Global(name) => self
                .defs
                .try_lookup_function(*name, form.span_e()?)
                .map_or(&[], |f| f.keywords.as_slice()),
            ValKind::Method(_, keywords) => keywords,
            _ => &[],
        };
        if keywords.is_empty() {
            let mut forms = Vec::new();
            while let Some(arg) = args.next(&self.goos.heap) {
                forms.push(BoundArg::explicit(arg?));
            }
            return Ok(forms);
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
                forms.push(BoundArg::explicit(arg));
            } else {
                return Err(arg.err(format!("expected {plain} positional arguments")));
            }
        }
        if forms.len() != plain {
            return Err(
                form.err(format!("expected {plain} positional arguments, got {}", forms.len()))
            );
        }
        for (key, supplied) in keywords.iter().zip(supplied) {
            let Some(value) = supplied.or(key.default_value) else {
                return Err(form.err(format!(
                    "missing keyword argument :{}",
                    key.name.to_string(&self.goos.st)
                )));
            };
            forms.push(BoundArg {
                form: value,
                method_default: supplied.is_none() && matches!(target.kind, ValKind::Method(..)),
            });
        }
        Ok(forms)
    }

    fn coerce_call_arg(
        &mut self,
        func_ty: TypeSpecId,
        index: usize,
        value: Val,
        arg: Object,
        form: Object,
    ) -> Result<Val, Error> {
        // The final entry is the return type. Untyped calls have no signature.
        let signature = &self.specs.get(func_ty).args;
        let Some(&expected) = signature.split_last().and_then(|(_, params)| params.get(index)) else {
            return Ok(value);
        };
        self.coerce_argument(index, expected, value, arg, form)
    }

    fn call_arg(
        &mut self,
        func_ty: TypeSpecId,
        index: usize,
        value: Val,
        arg: Object,
        form: Object,
    ) -> Result<VRegId, Error> {
        let value = self.coerce_call_arg(func_ty, index, value, arg, form)?;
        Ok(self.copy_to_gpr(&value, arg)?.0)
    }

    fn compile_call(
        &mut self,
        target: Val,
        head: Object,
        implicit: Vec<VRegId>,
        args: ListIterator,
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let args = self.bind_keywords(&target, args, implicit.len(), form)?;
        let func = self.copy_to_gpr(&target, head)?;
        self.call_with_args(func, implicit, args, form, statement_position)
    }

    fn call_with_args(
        &mut self,
        func: (VRegId, TypeSpecId),
        mut values: Vec<VRegId>,
        args: impl IntoIterator<Item = BoundArg>,
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        for arg in args {
            // BUG: GOAL appears to load literal boolean method defaults as globals.
            let value = if arg.method_default
                && let Ok(name @ (sym!("#f") | sym!("#t"))) = arg.form.symi_e()
            {
                self.simple_val("symbol", ValKind::Global(name))
            } else {
                self.compile_form(arg.form, false)?
            };
            values.push(self.call_arg(func.1, values.len(), value, arg.form, form)?);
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
            let ty = self.common_type(ty, value.ty)?;
            self.move_to(IrReg::VReg(reg), &value, MovePolicy::Coalesce, form)?;
            let ty = self.register_type(ty);
            self.current.function.regs[reg.index()].layout = self.memory_layout(ty)?;
            Val::reg(ty, reg)
        } else if matches!(value.kind, ValKind::None) || self.current.function.asm {
            value
        } else {
            let (reg, ty) = self.copy_to_gpr(&value, form)?;
            Val::reg(ty, reg)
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
            self.current.function.new_reg(VRegDef {
                single_web: true,
                ..VRegDef::new(RegKind::Gpr)
            })
        };
        let mut ty = value.ty;
        self.move_to(IrReg::VReg(dst), &value, MovePolicy::Keep, form)?;
        if let Some((_, prev)) = previous {
            ty = self.common_type(prev, ty)?;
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
        self.emit(Ir::branch(condition, target, false), form)?;
        self.emit(slot.unwrap_or_else(Ir::nop), form)
    }

    fn zero_condition(
        &mut self,
        op: SymId,
        mut args: ListIterator,
    ) -> Result<BranchCondition, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let value = self.compile_form(arg, false)?;
        if self.numeric_mode(value.ty)? == Some(MathMode::Float) {
            let src = self.to_vreg(&value, RegKind::Fpr, arg)?;
            let zero = self.simple_val("float", ValKind::Constant(Constant::Float(0.0)));
            let zero = self.to_vreg(&zero, RegKind::Fpr, arg)?;
            self.asm(Opcode::Ceqs, [VReg(src), VReg(zero)], arg)?;
            return Ok(BranchCondition::Cop1(op == sym!("zero?")));
        }
        let reg = self.to_gpr(&value, arg)?;
        Ok(BranchCondition::zero(reg, op == sym!("zero?")))
    }

    fn comparison(
        &mut self,
        op: SymId,
        mut args: ListIterator,
        branch: bool,
    ) -> Result<Test, Error> {
        let [a, b] = args.collect_exact(&self.goos.heap)?;
        // Branches load the right operand first. Value comparisons do the reverse.
        let (a, b) = if branch { (b, a) } else { (a, b) };
        let lhs = self.compile_form(a, false)?;
        let equal = op != sym!("!=");
        if self.numeric_mode(lhs.ty)? == Some(MathMode::Float) {
            let lhs = self.to_vreg(&lhs, RegKind::Fpr, a)?;
            let rhs = self.math_arg(b, MathMode::Float)?;
            let rhs = self.to_vreg(&rhs, RegKind::Fpr, b)?;
            self.asm(Opcode::Ceqs, [VReg(lhs), VReg(rhs)], a)?;
            return Ok(Test::Comparison(BranchCondition::Cop1(equal)));
        }
        let lhs = self.to_gpr(&lhs, a)?;
        let rhs = self.compile_form(b, false)?;
        if self.numeric_mode(rhs.ty)? == Some(MathMode::Float) {
            return Err(b.err("cannot compare a non-float with a float"));
        }
        if !branch
            && let Some(delta) = rhs.integer().and_then(i64::checked_neg)
            && let Ok(delta) = i16::try_from(delta)
        {
            if delta == 0 {
                return Ok(Test::Predicate(BranchCondition::zero(lhs, equal)));
            }
            let diff = self.gpr_op(Opcode::Daddiu, [lhs.operand(), imm(Immediate::I16(delta))], b)?;
            return Ok(Test::Comparison(BranchCondition::zero(IrReg::VReg(diff), equal)));
        }
        let rhs = self.to_gpr(&rhs, b)?;
        let (lhs, rhs) = if branch { (rhs, lhs) } else { (lhs, rhs) };
        Ok(Test::Comparison(BranchCondition::Eq(lhs, rhs).inverted_if(!equal)))
    }

    fn load_false(dst: VRegId) -> Ir {
        Ir::Asm(Opcode::Or, [VReg(dst), gpr(Gpr::S7), gpr(Gpr::R0)].into())
    }

    fn load_true(dst: VRegId) -> Ir {
        let offset = imm(Immediate::I16(8));
        Ir::Asm(Opcode::Daddiu, [VReg(dst), gpr(Gpr::S7), offset].into())
    }

    fn comparison_value(&mut self, test: Test, form: Object) -> Result<Val, Error> {
        let condition = match test {
            Test::Value(value) => return Ok(value),
            Test::Predicate(c) | Test::Comparison(c) => c,
        };
        let equal = matches!(condition, BranchCondition::Eq(..));
        let test = match condition {
            BranchCondition::Truthy(_) | BranchCondition::Falsy(_) | BranchCondition::Cop1(_) => {
                let dst = self.new_gpr();
                let end = self.current.function.new_label();
                self.branch(condition, end, Some(Self::load_true(dst)), form)?;
                self.emit(Self::load_false(dst), form)?;
                self.current.function.bind_label(end);
                return Ok(Val::reg(self.specs.simple(sym!("symbol")), dst));
            }
            BranchCondition::Zero(_) | BranchCondition::Nonzero(_) => condition,
            BranchCondition::Eq(lhs, rhs) | BranchCondition::Ne(lhs, rhs) => {
                let diff = self.gpr_op(Opcode::Dsubu, [lhs.operand(), rhs.operand()], form)?;
                BranchCondition::zero(IrReg::VReg(diff), equal)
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
        match test {
            BranchCondition::Zero(reg) => {
                self.asm(Opcode::Movn, [VReg(dst), gpr(Gpr::S7), reg.operand()], form)?;
            }
            BranchCondition::Nonzero(reg) => {
                self.asm(Opcode::Movz, [VReg(dst), gpr(Gpr::S7), reg.operand()], form)?;
            }
            BranchCondition::Cop1(_) => {
                let end = self.current.function.new_label();
                self.branch(test, end, None, form)?;
                self.emit(Self::load_false(dst), form)?;
                self.current.function.bind_label(end);
            }
            _ => unreachable!(),
        }
        Ok(Val::reg(self.specs.simple(sym!("symbol")), dst))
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
        let mut ty = self.ty("symbol");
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
                        Self::load_false(dst)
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
                        ty = self.common_type(ty, value.ty)?;
                        self.move_to(IrReg::VReg(dst), &value, MovePolicy::Coalesce, form)?;
                        break;
                    }
                    ty = self.common_type(ty, value.ty)?;
                    let src = self.to_gpr(&value, arg)?;
                    (BranchCondition::Truthy(src.clone()), Ir::copy(IrReg::VReg(dst), src))
                }
            };
            self.emit(Ir::branch(condition.inverted_if(and), end, true), form)?;
            self.emit(slot, form)?;
        }
        self.current.function.bind_label(end);
        Ok(Val::reg(ty, dst))
    }

    fn compile_branch_condition(
        &mut self,
        test: Object,
        invert: bool,
    ) -> Result<BranchCondition, Error> {
        let condition = match self.compile_condition(test, true)? {
            Test::Value(value) => BranchCondition::Truthy(self.to_gpr(&value, test)?),
            Test::Predicate(c) | Test::Comparison(c) => c,
        };
        Ok(condition.inverted_if(invert))
    }

    fn compile_condition(&mut self, test: Object, branch: bool) -> Result<Test, Error> {
        self.with_expanded_form(test, |this, test| this.condition(test, branch))
    }

    fn condition(&mut self, test: Object, branch: bool) -> Result<Test, Error> {
        if let Value::Pair(id) = test.value {
            let pair = self.goos.heap.pairs.get(id);
            let (head, mut args) = (pair.car, it(pair.cdr));
            match head.symi_e().ok() {
                Some(sym!("and") | sym!("or")) => {
                    if let Ok([arg]) = args.collect_exact(&self.goos.heap) {
                        return self.compile_condition(arg, branch);
                    }
                }
                Some(sym!("not")) => {
                    let [inner] = args.collect_exact(&self.goos.heap)?;
                    return Ok(match self.compile_condition(inner, branch)? {
                        Test::Value(value) => {
                            Test::Predicate(BranchCondition::Falsy(self.to_gpr(&value, inner)?))
                        }
                        Test::Predicate(c) => Test::Predicate(c.inverted_if(true)),
                        Test::Comparison(c) => Test::Comparison(c.inverted_if(true)),
                    });
                }
                Some(op @ (sym!("<") | sym!(">") | sym!("<=") | sym!(">="))) => {
                    return self.ordering(op, args, test);
                }
                Some(op @ (sym!("zero?") | sym!("nonzero?"))) => {
                    return Ok(Test::Predicate(self.zero_condition(op, args)?));
                }
                Some(op @ (sym!("eq?") | sym!("=") | sym!("!="))) => {
                    return self.comparison(op, args, branch);
                }
                _ => (),
            }
        }
        Ok(Test::Value(self.compile_form(test, false)?))
    }

    /// `<`, `>`, `<=` and `>=`, signed or unsigned by the left operand's type.
    /// Addresses compare unsigned, and only with other addresses.
    ///
    /// The EE only computes "less than" (SLT, C.LT.S) and the FPU also
    /// "less or equal" (C.LE.S). `(> a b)` is `(< b a)`, so `b` is evaluated
    /// first. The rest swap operands or test the inverse:
    /// `a >= b` is `!(a < b)`, and in integers `a <= b` is `!(b < a)`.
    fn ordering(&mut self, op: SymId, mut args: ListIterator, test: Object) -> Result<Test, Error> {
        let [a, b] = args.collect_exact(&self.goos.heap)?;
        let (a, b, op) = if op == sym!(">") { (b, a, sym!("<")) } else { (a, b, op) };
        let lhs = self.compile_form(a, false)?;
        let address = self.is_address(lhs.ty)?;
        let mode = if address { MathMode::Uint } else { self.math_mode(lhs.ty, a)? };
        if mode == MathMode::Float {
            let lhs = self.to_reg_of(&lhs, RegKind::Fpr, a)?;
            let rhs = self.math_arg(b, mode)?;
            let rhs = self.to_reg_of(&rhs, RegKind::Fpr, b)?;
            let cmp = if op == sym!("<=") { Opcode::Cles } else { Opcode::Clts };
            self.asm(cmp, [lhs.operand(), rhs.operand()], test)?;
            return Ok(Test::Comparison(BranchCondition::Cop1(op != sym!(">="))));
        }
        let lhs = self.to_gpr(&lhs, a)?.operand();
        let rhs = if address { self.address_arg(b)? } else { self.math_arg(b, mode)? };
        let unsigned = mode == MathMode::Uint;
        // A zero rhs needs no immediate: it compares against r0.
        let (opcode, x, y) = match rhs.integer().and_then(|n| i16::try_from(n).ok()) {
            _ if op == sym!("<=") => {
                let slt = if unsigned { Opcode::Sltu } else { Opcode::Slt };
                (slt, self.to_gpr(&rhs, b)?.operand(), lhs)
            }
            Some(n) if n != 0 => {
                let slti = if unsigned { Opcode::Sltiu } else { Opcode::Slti };
                (slti, lhs, imm(Immediate::I16(n)))
            }
            _ => {
                let slt = if unsigned { Opcode::Sltu } else { Opcode::Slt };
                (slt, lhs, self.to_gpr(&rhs, b)?.operand())
            }
        };
        let dst = self.gpr_op(opcode, [x, y], test)?;
        Ok(Test::Comparison(BranchCondition::zero(IrReg::VReg(dst), op != sym!("<"))))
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
            let actual = value.ty;
            self.move_to(IrReg::None, &value, MovePolicy::Coalesce, form)?;
            ty = Some(match ty {
                None => actual,
                Some(prev) => self.common_type(prev, actual)?,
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
            self.ty("object")
        } else {
            self.register_type(ty)
        };
        let dst = self.new_gpr_for_type(ty)?;
        if !has_else {
            for i in slots {
                self.current.function.code[i] = Self::load_false(dst);
            }
        }
        for i in moves {
            match &mut self.current.function.code[i] {
                Ir::Move { dst: target, .. } | Ir::MoveFloat(target, ..) => *target = IrReg::VReg(dst),
                _ => unreachable!(),
            }
        }
        Ok(Val::reg(ty, dst))
    }

    fn compile_set(&mut self, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        let [place, expr] = args.collect_exact(&self.goos.heap)?;
        let dest = self.compile_form(place, false)?;
        if !dest.is_settable() {
            return Err(place.err("expected a settable local, global, or field"));
        }
        if let ValKind::Bits { base, field } = dest.kind {
            return self.set_bits(*base, field, expr, form);
        }
        let value = if matches!(dest.kind, ValKind::Hreg(_)) {
            self.compile_form(expr, false)?
        } else {
            self.assignment_value(dest.ty, expr)?
        };
        self.store_place(dest, value, form)
    }

    fn assignment_value(&mut self, ty: TypeSpecId, expr: Object) -> Result<Val, Error> {
        let value = self.compile_form(expr, false)?;
        // #f is a null reference.
        let null = matches!(value.kind, ValKind::Symbol(sym!("#f")))
            && (self.value_type(ty)?.is_none() || self.is_address(ty)?);
        if !null && !self.assignment_matches(ty, value.ty)? {
            return Err(expr.err(format!(
                "cannot assign {} to {}",
                self.specs.format(value.ty, &self.goos.st),
                self.specs.format(ty, &self.goos.st)
            )));
        }
        Ok(value)
    }

    fn set_bits(
        &mut self,
        mut base: Val,
        mut field: BitField,
        expr: Object,
        form: Object,
    ) -> Result<Val, Error> {
        // A nested field is a slice of the same word.
        while let ValKind::Bits { base: parent, field: outer } = base.kind {
            if field.offset + field.size > outer.size {
                return Err(form.err("field extends past the enclosing bit-field"));
            }
            field.offset += outer.offset;
            base = *parent;
        }
        let wide = self.memory_layout(base.ty)?.size() == 16;
        let high = field.offset >= 64;
        field.offset %= 64;
        if field.offset + field.size > 64 {
            return Err(form.err("bit-field crosses a 64-bit boundary"));
        }
        // Preserve the other bits before evaluating the right hand side.
        let (original, _) = self.copy_to_gpr(&base, form)?;
        let old = if high {
            self.gpr_op(Opcode::Pcpyud, [VReg(original), gpr(Gpr::R0)], form)?
        } else {
            original
        };
        let mask = (u64::MAX >> (64 - field.size)) << field.offset;
        let clear = self.new_integer(!mask as i64, LoadKind::Operand, form)?;
        let kept = self.gpr_op(Opcode::And, [VReg(old), VReg(clear)], form)?;
        let value = self.assignment_value(field.ty, expr)?;
        let updated = match value.integer() {
            Some(0) => self.gpr_op(Opcode::Or, [VReg(kept), gpr(Gpr::R0)], form)?,
            Some(n) => {
                let bits = ((n as u64) << field.offset) & mask;
                self.merge_constant_bits(bits, Some(kept), form)?
            }
            None => {
                let src = self.to_vreg(&value, RegKind::Gpr, form)?;
                let bits = self.place_bits(src, &field, form)?;
                self.gpr_op(Opcode::Or, [VReg(kept), VReg(bits)], form)?
            }
        };
        let updated = if high {
            self.gpr_op(Opcode::Pcpyld, [VReg(updated), VReg(original)], form)?
        } else if wide {
            let upper = self.gpr_op(Opcode::Pcpyud, [VReg(original), gpr(Gpr::R0)], form)?;
            self.gpr_op(Opcode::Pcpyld, [VReg(upper), VReg(updated)], form)?
        } else {
            updated
        };
        // GOALENV: setting a field returns the entire bit-field object.
        let ty = base.ty;
        self.store_place(base, Val::reg(ty, updated), form)
    }

    fn store_place(&mut self, dest: Val, value: Val, form: Object) -> Result<Val, Error> {
        match dest.kind {
            ValKind::Hreg(ref reg) => {
                self.move_to(IrReg::Hreg(reg.clone()), &value, MovePolicy::Coalesce, form)?;
                Ok(dest)
            }
            ValKind::Local(reg) => {
                self.move_to(IrReg::VReg(reg), &value, MovePolicy::Coalesce, form)?;
                Ok(Val::reg(dest.ty, reg))
            }
            ValKind::Global(name) => {
                let mut result = self.store_global(name, value, form)?;
                result.ty = dest.ty;
                Ok(result)
            }
            ValKind::Stack { slot, element } => {
                let (op, src) = self.store_source(slot.layout, value, form)?;
                self.emit(slot.access(op, src.clone()), form)?;
                Ok(Val::in_reg(self.register_type(element), src))
            }
            ValKind::Deref { addr, element } => self.store_memory(*addr, element, value, form),
            _ => unreachable!(),
        }
    }

    fn quad_store_source(&mut self, value: Val, form: Object) -> Result<(Opcode, IrReg), Error> {
        match value.kind {
            ValKind::Hreg(reg @ Register::Vf(_)) => Ok((Opcode::Sqc2, IrReg::Hreg(reg))),
            _ => Ok((Opcode::Sq, self.to_gpr(&value, form)?)),
        }
    }

    fn store_source(
        &mut self,
        layout: MemoryLayout,
        value: Val,
        form: Object,
    ) -> Result<(Opcode, IrReg), Error> {
        // cvt.w.s leaves the integer in an FPR. A word store can use it directly.
        if layout.size() == 4
            && let ValKind::Reg(reg) | ValKind::Local(reg) = value.kind
            && self.current.function.regs[reg.index()].kind == RegKind::Fpr
        {
            return Ok((Opcode::Swc1, IrReg::VReg(reg)));
        }
        if layout.size() == 16 {
            self.quad_store_source(value, form)
        } else if layout == MemoryLayout::Float && matches!(value.kind, ValKind::Constant(_)) {
            let dst = IrReg::VReg(self.new_reg(RegKind::Fpr));
            self.move_to(dst.clone(), &value, MovePolicy::Coalesce, form)?;
            Ok((Opcode::Swc1, dst))
        } else {
            let op = layout.store_op().map_err(|e| form.err(e))?;
            if let ValKind::Constant(Constant::Int(n)) = value.kind
                && n != 0
            {
                let reg = self.new_integer(n, LoadKind::Direct, form)?;
                return Ok((op, IrReg::VReg(reg)));
            }
            Ok((op, self.to_reg_of(&value, layout.reg_kind(), form)?))
        } 
    }

    fn store_memory(
        &mut self,
        addr: Val,
        ty: TypeSpecId,
        value: Val,
        form: Object,
    ) -> Result<Val, Error> {
        let layout = self.memory_layout(ty)?;
        let (op, src) = self.store_source(layout, value, form)?;
        let (base, offset) = self.memory_address(&addr, Access::Store, form)?;
        let offset = imm(Immediate::AddrOffsetI16(offset));
        self.asm(op, [src.clone().operand(), offset, base.operand()], form)?;
        Ok(Val::in_reg(self.register_type(ty), src))
    }

    fn store_global(&mut self, name: SymId, value: Val, form: Object) -> Result<Val, Error> {
        let ty = value.ty;
        let src = self.to_gpr(&value, form)?;
        self.emit(Ir::StoreGlobal(name, src.clone()), form)?;
        Ok(Val::in_reg(ty, src))
    }

    fn memory_layout(&mut self, ty: TypeSpecId) -> Result<MemoryLayout, Error> {
        Ok(match self.value_type(ty)? {
            Some(v) if v.fpr => MemoryLayout::Float,
            Some(v) => MemoryLayout::Integer { size: v.size, sign_extend: v.sign_extend },
            None => MemoryLayout::Integer { size: POINTER_SIZE, sign_extend: false },
        })
    }

    fn value_type(&mut self, ty: TypeSpecId) -> Result<Option<ValueType>, Error> {
        let base = self.specs.get(ty).base;
        Ok(self.defs.try_lookup_type_or_parent(base, None)?.and_then(|t| t.kind.value_type()))
    }

    fn address_of(&mut self, place: Object) -> Result<Val, Error> {
        let value = self.compile_form(place, false)?;
        match value.kind {
            ValKind::Stack { slot, element } => Ok(self.slot_address(slot, element)),
            ValKind::Deref { addr, .. } => {
                // Taking the address brings the load's implicit zero displacement
                // into the sum, e.g. (&-> ptr i) becomes (+ 0 (* i stride) ptr).
                if matches!(addr.kind, ValKind::Sum { constant: None, .. }) {
                    return Ok(Val::new(addr.ty, addr.displaced(0)));
                }
                Ok(*addr)
            }
            ValKind::Sum { .. }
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

    fn has_field(&mut self, ty: TypeSpecId, name: SymId) -> bool {
        let Some(ty) = self.defs.try_lookup_type(self.specs.get(ty).base, None) else {
            return false;
        };
        match &ty.kind {
            TypeKind::Structure(s) => s.fields.iter().any(|f| f.name == name),
            TypeKind::BitField(b) => b.fields.iter().any(|f| f.name == name),
            _ => false,
        }
    }

    fn allows_array_access(&mut self, name: SymId) -> bool {
        self.defs.try_lookup_type(name, None).is_some_and(|ty| {
            matches!(&ty.kind, TypeKind::Structure(s) if s.allow_array_access)
        })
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
            let (base, element) = (spec.base, (spec.args.len() == 1).then(|| spec.args[0]));
            // A field name takes precedence over an index variable, e.g. (-> brother brother).
            let name = field.symi_e().ok();
            let named = |this: &mut Self, ty| name.is_some_and(|name| this.has_field(ty, name));
            let slot = match (base, element) {
                (sym!("pointer"), Some(element)) if named(self, element) => {
                    let target = self.dereference(value);
                    value = self.field_value(target, name.unwrap(), Some(&mut args), field)?;
                    continue;
                }
                (sym!("pointer") | sym!("inline-array"), Some(element)) => {
                    let inline = base == sym!("inline-array") && self.value_type(element)?.is_none();
                    Slot { ty: element, offset: 0, inline, array: None }
                }
                (sym!("array"), Some(element)) if !named(self, value.ty) => {
                    let Member::Slot(data) = self.member(value.ty, sym!("data"), field)? else {
                        return Err(field.err("expected an array structure"));
                    };
                    Slot { ty: element, inline: false, array: Some(Array::Dynamic), ..data }
                }
                _ if self.allows_array_access(base) && !named(self, value.ty) => {
                    let Member::Slot(data) = self.member(value.ty, sym!("data"), field)? else {
                        unreachable!("only structures allow array access")
                    };
                    data
                }
                _ => {
                    value = self.field_value(value, field.symi_e()?, Some(&mut args), field)?;
                    continue;
                }
            };
            value = self.index_value(value, slot, field)?;
        }
        Ok(value)
    }

    fn index_value(&mut self, base: Val, slot: Slot, arg: Object) -> Result<Val, Error> {
        let stride = self.field_layout(slot.ty, slot.inline, arg)?.stride;
        let (expr, constant) = self.fold(arg)?;

        // A named index can stay part of the address until the load or store.
        // For a computed index, load the multiplier before evaluating the
        // expression. Power-of-two strides use an immediate shift instead.
        let factor = if constant.is_none() && matches!(expr.value, Value::Pair(_)) && !stride.is_power_of_two() {
            Some(self.new_integer(stride.into(), LoadKind::Operand, arg)?)
        } else {
            None
        };
        let index = match constant {
            Some(c) => c.into_val(),
            None => self.compile_form(expr, false)?,
        };
        if self.math_mode(index.ty, arg)? == MathMode::Float {
            return Err(arg.err("expected an integer index"));
        }
        let mut offset = slot.offset;
        let addr = if let Some(n) = index.integer() {
            if (slot.array.is_some() && n < 0)
                || matches!(slot.array, Some(Array::Constant(size)) if n >= i64::from(size))
            {
                return Err(arg.err("array index out of bounds"));
            }
            offset = n
                .checked_mul(i64::from(stride))
                .and_then(|n| offset.checked_add(n))
                .ok_or_else(|| arg.err("array offset out of range"))?;
            base.displaced(offset)
        } else {
            let index = if let Some(reg) = factor {
                Val::reg(index.ty, self.multiply_index(&index, reg, arg)?)
            } else if stride == 1 {
                index
            } else {
                let scale = i32::try_from(stride).map_err(|_| arg.err("array stride out of range"))?;
                Val::new(index.ty, ValKind::Scale(Box::new(index), scale))
            };
            base.plus(index, slot.array.is_some().then_some(offset))
        };
        if slot.inline {
            Ok(Val::new(slot.ty, addr))
        } else {
            Ok(self.deref_at_offset(slot.ty, addr))
        }
    }

    /// Find field `name` of the structure or bit-field type `ty`.
    fn member(&mut self, ty: TypeSpecId, name: SymId, form: Object) -> Result<Member, Error> {
        let at = form.span_e()?;
        let ty = self.defs.lookup_type(&self.goos.st, self.specs.get(ty).base, at)?;
        let s = match &ty.kind {
            TypeKind::BitField(bits) => {
                let field = bits.fields.iter().find(|f| f.name == name);
                return field.cloned().map(Member::Bits).ok_or_else(|| form.err("unknown bit-field"));
            }
            TypeKind::Structure(s) => s,
            _ => return Err(form.err("expected a structure or bit-field type")),
        };
        let field = s
            .fields
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| form.err(format!("missing field {}", self.goos.st.lookup(name))))?;
        let mut slot = Slot {
            ty: field.ty,
            offset: i64::from(field.offset) - i64::from(s.tag_offset),
            inline: field.inline,
            array: field.array,
        };
        // An inline structure is addressed by its tagged pointer.
        if slot.inline {
            let inner = self.defs.lookup_type(&self.goos.st, self.specs.get(slot.ty).base, at)?;
            if let TypeKind::Structure(s) = &inner.kind {
                slot.offset += i64::from(s.tag_offset);
            }
        }
        Ok(Member::Slot(slot))
    }

    /// Access field `name` of `base`. An array field takes its index from `args`
    /// when one remains, and otherwise gives a pointer to its first element.
    fn field_value(
        &mut self,
        base: Val,
        name: SymId,
        args: Option<&mut ListIterator>,
        form: Object,
    ) -> Result<Val, Error> {
        let slot = match self.member(base.ty, name, form)? {
            Member::Bits(field) => {
                return Ok(Val::new(field.ty, ValKind::Bits { base: Box::new(base), field }));
            }
            Member::Slot(slot) => slot,
        };
        if slot.array.is_some()
            && let Some(args) = args
            && !args.ended()
        {
            let mut arg = args.next_e(&self.goos.heap)?;
            arg.span = arg.span.or(form.span);
            return self.index_value(base, slot, arg);
        }
        let kind = base.displaced(slot.offset);
        if slot.array.is_some() {
            let pointer = if slot.inline { "inline-array" } else { "pointer" };
            let ty = self.specs.intern(self.goos.st.intern(pointer), &[slot.ty], None);
            Ok(Val::new(ty, kind))
        } else if slot.inline {
            Ok(Val::new(slot.ty, kind))
        } else {
            Ok(self.deref_at_offset(slot.ty, kind))
        }
    }

    fn extract_bits(
        &mut self,
        mut src: VRegId,
        field: &BitField,
        form: Object,
    ) -> Result<VRegId, Error> {
        let offset = field.offset % 64;
        if offset + field.size > 64 {
            return Err(form.err("bit-field crosses a 64-bit boundary"));
        }
        if field.offset == 64 && field.size == 32 && self.value_type(field.ty)?.is_none() {
            return self.gpr_op(Opcode::Pextuw, [gpr(Gpr::R0), VReg(src)], form);
        }
        if field.offset >= 64 {
            src = self.gpr_op(Opcode::Pcpyud, [VReg(src), gpr(Gpr::R0)], form)?;
        }
        // A float field sign-extends, as LW would load it.
        let signed = self.value_type(field.ty)?.is_some_and(|v| v.sign_extend || v.fpr);
        // A word shift discards the upper half for fields ending at bit 31.
        let reg = if offset + field.size == 32 && offset != 0 {
            let op = if signed { Opcode::Sra } else { Opcode::Srl };
            self.shift_gpr(src, op, offset as u8, form)?
        } else if signed && offset == 0 && field.size == 32 {
            self.gpr_op(Opcode::Sllv, [VReg(src), gpr(Gpr::R0)], form)?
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
        Ok(reg)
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
        let ty = self.ty("type");
        if base != sym!("object") {
            if self.defs.is_subtype(base, sym!("basic"))? {
                // A final basic has no subtypes, so its type is known statically.
                if self.defs.try_lookup_type(base, None).is_some_and(Type::is_final) {
                    return self.global(base, at);
                }
                return self.field_value(value, sym!("type"), None, form);
            }
            self.defs.lookup_type(&self.goos.st, base, at)?;
            return Ok(Val::new(ty, ValKind::Global(base)));
        }

        // The low three bits are zero for bintegers, positive for pairs
        // and negative for basics when shifted into the sign position.
        let src = self.to_vreg(&value, RegKind::Gpr, form)?;
        let tag = self.shift_gpr(src, Opcode::Dsll, 61, form)?;
        let dst = self.new_gpr();
        let end = self.current.function.new_label();
        for (condition, name) in [
            (BranchCondition::Zero(IrReg::VReg(tag)), "binteger"),
            (BranchCondition::GtZero(IrReg::VReg(tag)), "pair"),
        ] {
            let name = self.goos.st.intern(name);
            self.defs.lookup_global(&self.goos.st, name, at)?;
            self.emit(Ir::branch(condition, end, true), form)?;
            self.emit(Ir::LoadGlobal(IrReg::VReg(dst), name), form)?;
        }
        let offset = -i16::from(crate::type_system::BASIC_TAG_OFFSET);
        let imm = imm(Immediate::AddrOffsetI16(offset));
        self.asm(Opcode::Lwu, [VReg(dst), imm, VReg(src)], form)?;
        self.current.function.bind_label(end);
        Ok(Val::reg(ty, dst))
    }

    fn get_method_of_type(
        &mut self,
        name: SymId,
        method: SymId,
        form: Object,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let global = self.global(name, at)?;
        self.method_from_type(global, name, method, form)
    }

    fn method_from_type(
        &mut self,
        global: Val,
        name: SymId,
        method: SymId,
        form: Object,
    ) -> Result<Val, Error> {
        let (id, signature, keywords) = self.method_signature(name, method, form)?;
        let table = self.goos.st.intern("method-table");
        let Member::Slot(slot @ Slot { array: Some(_), .. }) = self.member(global.ty, table, form)? else {
            return Err(form.err("expected a method-table array"));
        };
        let index = Object::make_sinteger(id as i64, form.span);
        let mut value = self.index_value(global, slot, index)?;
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
        let parent = self.global(parent, form.span_e()?)?;
        let flags = self.simple_val("int", ValKind::Constant(Constant::Int(flags as i64)));
        self.call_values(new, vec![symbol, parent, flags], form, true)?;
        Ok(())
    }

    fn common_type(&mut self, a: TypeSpecId, b: TypeSpecId) -> Result<TypeSpecId, Error> {
        if a == b {
            return Ok(a);
        }
        let lhs = self.specs.get(a);
        let rhs = self.specs.get(b);
        let base = self
            .defs
            .common_ancestor(lhs.base, rhs.base)?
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
                args.push(self.common_type(l, r)?);
            }
        }
        Ok(self.specs.intern(base, &args, behavior))
    }

    /// The type a value has once loaded into a register: sized integers widen
    /// to `int` or `uint`. Only these builtin names widen; enums and bit-fields
    /// built on them keep their own type.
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

    fn assignment_matches(&mut self, expected: TypeSpecId, actual: TypeSpecId) -> Result<bool, Error> {
        if self.typespec_matches(expected, actual)? {
            return Ok(true);
        }
        let dst = self.register_type(expected);
        let src = self.register_type(actual);
        if dst == src {
            return Ok(true);
        }
        // A bare function carries no signature to check (e.g. a stub installed
        // in a method slot). Two typed functions must match above.
        if self.specs.get(dst).base == sym!("function") {
            return Ok(src == self.ty("function"));
        }
        // Enums and bit-fields use the same stores as their underlying integers.
        Ok(matches!(
            (self.numeric_mode(dst)?, self.numeric_mode(src)?),
            (Some(MathMode::Int | MathMode::Uint), Some(MathMode::Int | MathMode::Uint))
        ))
    }

    pub(crate) fn typespec_matches(&mut self, expected: TypeSpecId, actual: TypeSpecId) -> Result<bool, Error> {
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
            // Parameters are checked like the return type, so a function taking
            // more specific arguments passes as a more specific function. Strict
            // contravariance would reject kernel code that passes a
            // (function process symbol) where a (function object object) is expected.
            let params = expected.args.clone();
            let args = source.args.clone();
            for (parent, child) in params.into_iter().zip(args) {
                if !self.typespec_matches(parent, child)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if expected.base == sym!("pointer")
            && source.base == sym!("pointer")
            && let ([parent], [child]) = (expected.args.as_ref(), source.args.as_ref())
        {
            return self.typespec_matches(*parent, *child);
        }
        if !expected.args.is_empty() || expected.behavior.is_some() {
            return Ok(false);
        }
        self.defs
            .is_subtype(self.specs.get(actual).base, expected.base)
    }

    fn coerce_argument(
        &mut self,
        index: usize,
        expected: TypeSpecId,
        value: Val,
        arg: Object,
        form: Object,
    ) -> Result<Val, Error> {
        let actual = value.ty;
        if self.typespec_matches(expected, actual)? {
            return Ok(value);
        }
        let reason = if let Some(mode) = self.numeric_mode(expected)? {
            match self.coerce_math(value, mode, arg) {
                Ok(value) => return Ok(value),
                Err(e) => format!(" ({})", e.err),
            }
        } else {
            String::new()
        };
        let callee = match form.value {
            Value::Pair(id) => match self.goos.heap.pairs.get(id).car.value {
                Value::Symbol(name) => format!(" to {}", name.to_string(&self.goos.st)),
                _ => String::new(),
            },
            _ => String::new(),
        };
        Err(Error {
            loc: arg.span.or(form.span),
            err: format!(
                "argument {}{callee} expected {}, got {}{reason}",
                index + 1,
                self.specs.format(expected, &self.goos.st),
                self.specs.format(actual, &self.goos.st)
            ),
        })
    }

    /// Call `target` with arguments that are already compiled.
    fn call_values(
        &mut self,
        target: Val,
        args: Vec<Val>,
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let target = self.copy_to_gpr(&target, form)?;
        let args: Vec<_> = args
            .into_iter()
            .enumerate()
            .map(|(i, arg)| self.call_arg(target.1, i, arg, form, form))
            .collect::<Result<_, _>>()?;
        self.call(target, &args, form, statement_position)
    }

    fn call(
        &mut self,
        (target, func_ty): (VRegId, TypeSpecId),
        args: &[VRegId],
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

        self.emit(Ir::copy(IrReg::Hreg(gprr(Gpr::T9)), IrReg::VReg(target)), form)?;
        for (&arg, reg) in args.iter().zip(crate::ir::ARG_REGS) {
            self.emit(Ir::copy(IrReg::Hreg(gprr(reg)), IrReg::VReg(arg)), form)?;
        }
        self.emit(Ir::Call(args.len() as u8), form)?;
        self.asm(Opcode::Sll, [gpr(Gpr::V0), gpr(Gpr::RA), imm(Immediate::ShiftAmount(0))], form)?;
        if statement_position {
            return Ok(self.none());
        }
        let reg = self.new_gpr_for_type(ret)?;
        self.emit(Ir::copy(IrReg::VReg(reg), IrReg::Hreg(gprr(Gpr::V0))), form)?;
        Ok(Val::reg(ret, reg))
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
        let function = match &mut val.kind {
            ValKind::Function { keywords, inline, .. } => Some((std::mem::take(keywords), inline.take())),
            _ => None,
        };
        let result = self.store_global(id, val, form)?;
        let ty = result.ty;
        let key = if let Some((keywords, inline)) = function {
            self.defs.define_function(id, ty, keywords, false, inline, site)?;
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
                    ty = Some(self.ty("object"));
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
            types.push(ty.unwrap_or_else(|| self.ty("object")));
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
        statement_position: bool,
    ) -> Result<Val, Error> {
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
        let asm = declarations.asm_func;
        let lambda = Lambda {
            declarations,
            name: Some(method),
            behavior: None,
            method_type: Some(owner),
            params,
            body: args.p,
        };
        let at = name.span_e()?;
        let mut implementation = self.lower(lambda, form)?;
        if let ValKind::Function { inline, .. } = &mut implementation.kind
            && let Some(mut f) = inline.take()
        {
            f.ty = signature;
            self.defs.define_inline_function(method, f, at)?;
        }
        let result = *self.specs.get(implementation.ty).args.last().unwrap();
        // allow sloppy int/uint return types.
        let int = self.ty("int");
        let uint = self.ty("uint");
        let result = self.register_type(result);
        let integer_return = (ret == int && result == uint) || (ret == uint && result == int);
        // Assembly supplies its own return value. Methods returning none may leave v0 unused.
        if !asm
            && self.specs.get(ret).base != sym!("none")
            && !integer_return
            && !self.typespec_matches(ret, result)?
        {
            return Err(name.err(format!(
                "method should return {}, got {}",
                self.specs.format(ret, &self.goos.st),
                self.specs.format(result, &self.goos.st)
            )));
        }
        self.install_method(owner, slot, implementation, form, statement_position)
    }

    fn install_method(
        &mut self,
        owner: SymId,
        slot: usize,
        implementation: Val,
        form: Object,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let at = form.span_e()?;
        let setter = self.goos.st.intern("method-set!");
        let target = self.global(setter, at)?;
        let owner = self.global(owner, at)?;
        let slot = self.simple_val("int", ValKind::Constant(Constant::Int(slot as i64)));
        self.call_values(target, vec![owner, slot, implementation], form, statement_position)
    }

    fn declaration_options(&self, args: &mut ListIterator) -> Result<Vec<Object>, Error> {
        let mut result = Vec::new();
        let heap = &self.goos.heap;
        while let Value::Pair(body) = args.p.value
            && let Value::Pair(first) = heap.pairs.get(body).car.value
            && heap.pairs.get(first).car.symi_e().ok() == Some(sym!("declare"))
        {
            args.next_e(heap)?;
            let mut options = it(heap.pairs.get(first).cdr);
            while let Some(option) = options.next(heap) {
                result.push(option?);
            }
        }
        Ok(result)
    }

    fn declared_segment(&self, mut parts: ListIterator) -> Result<usize, Error> {
        let [name] = parts.collect_exact(&self.goos.heap)?;
        let segment = self.goos.st.lookup(name.symi_e()?);
        segment_idx_from_nickname(segment).ok_or_else(|| name.err("unknown segment"))
    }

    fn declared_storage(&mut self, mut args: ListIterator) -> Result<crate::ir::Storage, Error> {
        let name = args.next_e(&self.goos.heap)?;
        let reg = asm::gpr_by_name(self.goos.st.lookup(name.symi_e()?))
            .ok_or_else(|| name.err("expected a storage base register"))?;
        let base = args.next_e(&self.goos.heap)?;
        let offset = i16::try_from(self.constant_i64(base)?)
            .map_err(|_| base.err("storage offset must fit a signed halfword"))?;
        let limit = args
            .next(&self.goos.heap)
            .transpose()?
            .map(|arg| self.constant_u32(arg))
            .transpose()?;
        args.ended_e()?;
        Ok(crate::ir::Storage { reg, offset, limit })
    }

    fn declarations(
        &mut self,
        args: &mut ListIterator,
        segment: usize,
    ) -> Result<LambdaDeclarations, Error> {
        let mut declarations = LambdaDeclarations {
            segment,
            ..Default::default()
        };
        for option in self.declaration_options(args)? {
            let mut parts = it(option);
            let key = parts.next_e(&self.goos.heap)?;
            let flag = match key.symi_e()? {
                sym!("storage") => {
                    if declarations.storage.is_some() {
                        return Err(key.err("duplicate storage declaration"));
                    }
                    declarations.storage = Some(self.declared_storage(parts)?);
                    continue;
                }
                sym!("align") => {
                    if declarations.alignment.is_some() {
                        return Err(key.err("duplicate alignment declaration"));
                    }
                    let [value] = parts.collect_exact(&self.goos.heap)?;
                    let bits = self.constant_u32(value)?;
                    if bits < 64 || !bits.is_power_of_two() {
                        return Err(value.err("expected a power of two of at least 64 bits"));
                    }
                    declarations.alignment = Some((bits / 8) as usize);
                    continue;
                }
                sym!("segment") => {
                    declarations.segment = self.declared_segment(parts)?;
                    continue;
                }
                sym!("inline") | sym!("allow-inline") => {
                    parts.ended_e()?;
                    if declarations.inline.is_some() {
                        return Err(key.err("duplicate inline declaration"));
                    }
                    declarations.inline = Some(if key.symi_e()? == sym!("inline") {
                        InlineMode::Preferred
                    } else {
                        InlineMode::Allowed
                    });
                    continue;
                }
                sym!("extern-labels") => &mut declarations.extern_labels,
                sym!("asm-func") => &mut declarations.asm_func,
                sym!("interrupt-func") => &mut declarations.interrupt,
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
        Ok(declarations)
    }

    // Keep the body as source until we know if this is an immediate application.
    fn compile_lambda(&mut self, mut args: ListIterator) -> Result<Lambda, Error> {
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
        let declarations = self.declarations(&mut args, self.default_segment)?;
        Ok(Lambda {
            declarations,
            behavior,
            method_type: None,
            name,
            params,
            body: args.p,
        })
    }

    fn stack_structure(&mut self, name: SymId, spec: Object, form: Object) -> Result<Val, Error> {
        let ty = self.defs.lookup_type(&self.goos.st, name, form.span_e()?)?;
        let TypeKind::Structure(s) = &ty.kind else {
            return Err(spec.err("expected a structure"));
        };
        if s.dynamic || s.tag_offset != 0 {
            return Err(spec.err("expected a fixed-size unboxed structure"));
        }
        let size = s.size;
        let result = self.specs.simple(name);
        self.stack_address(result, size, form)
    }

    fn stack_address(&mut self, ty: TypeSpecId, bytes: u32, form: Object) -> Result<Val, Error> {
        let offset = self.reserve_stack(bytes, STRUCTURE_ALIGNMENT.into(), form)?;
        let base = self.simple_val("pointer", ValKind::Hreg(gprr(self.current.function.storage.reg)));
        Ok(Val::new(ty, base.displaced(offset.into())))
    }

    fn reserve_stack(&mut self, bytes: u32, align: u32, form: Object) -> Result<i32, Error> {
        self.current.function.reserve_stack(bytes, align).map(i32::from).map_err(|e| form.err(e))
    }

    fn slot_address(&mut self, slot: StackSlot, element: TypeSpecId) -> Val {
        let pointer = self.specs.intern(sym!("pointer"), &[element], None);
        let base = Val::new(pointer, ValKind::Hreg(gprr(self.current.function.storage.reg)));
        Val::new(pointer, base.displaced(self.current.function.stack_offset(slot).into()))
    }

    fn bind_stack(&mut self, ty: TypeSpecId, value: Val, form: Object) -> Result<StackSlot, Error> {
        if self.specs.get(ty).base == sym!("none") {
            return Err(form.err("none cannot be stored on the stack"));
        }
        let layout = self.memory_layout(ty)?;
        let slot = self.current.function.new_stack_slot(layout);
        let dest = Val::new(ty, ValKind::Stack { slot, element: ty });
        self.store_place(dest, value, form)?;
        Ok(slot)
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
        let decl = &lambda.declarations;
        if decl.asm_func || decl.interrupt || decl.no_gp || decl.extern_labels
            || decl.storage.is_some() || decl.alignment.is_some()
        {
            return Err(form.err("unexpected function declaration in let"));
        }
        let mut slots = Vec::new();
        let mut scope = Scope::new();
        for (i, (name, ty)) in lambda.params.all.into_iter().enumerate() {
            let arg = args.next_e(&self.goos.heap)?;
            let value = self.compile_form(arg, false)?;
            let value = match ty {
                Some(expected) => self.coerce_argument(i, expected, value, arg, form)?,
                None => value,
            };
            let ty = ty.unwrap_or(value.ty);
            let binding = if decl.stack_reg {
                let slot = self.bind_stack(ty, value, arg)?;
                slots.push(slot);
                Binding::Stack(slot)
            } else {
                let (dst, _) = self.copy_parameter(value, arg)?;
                Binding::Register(IrReg::VReg(dst))
            };
            scope.insert(name, (binding, ty));
        }
        args.ended_e()?;
        // The let bindings follow all stack objects allocated by their initializers.
        for slot in slots {
            self.current.function.place_stack_slot(slot).map_err(|e| form.err(e))?;
        }
        self.current.scopes.push(scope);
        let result = self.compile_body(lambda.body, false);
        self.current.scopes.pop();
        let value = result?;
        if matches!(value.kind, ValKind::None) {
            return Ok(value);
        }
        let (reg, ty) = self.copy_to_gpr(&value, form)?;
        Ok(Val::reg(ty, reg))
    }

    fn emit(&mut self, ir: Ir, form: Object) -> Result<(), Error> {
        if !self.emit_enabled {
            return Err(form.err("cannot emit code in a constant expression"));
        }
        self.current.function.code.push(ir);
        Ok(())
    }

    /// Compile a lambda as a separate function.
    fn lower(&mut self, mut lambda: Lambda, form: Object) -> Result<Val, Error> {
        let decl = &lambda.declarations;
        if decl.interrupt && (decl.asm_func || decl.inline.is_some()) {
            return Err(form.err("interrupt-func requires a standalone function with a stack frame"));
        }
        if decl.inline.is_some() {
            if !lambda.params.keywords.is_empty() {
                return Err(form.err("inline functions do not support &key"));
            }
            if lambda.declarations.asm_func {
                return Err(form.err("cannot inline an asm-func"));
            }
        }
        let keywords = std::mem::take(&mut lambda.params.keywords);
        let caller = std::mem::take(&mut self.current);
        let method = lambda.method_type.zip(lambda.name);
        let previous = std::mem::replace(&mut self.goos.current_method, method);
        // A lambda in static data is a separate function that may emit code.
        let enabled = std::mem::replace(&mut self.emit_enabled, true);
        let result = self.compile_function(&lambda, form);
        self.emit_enabled = enabled;
        self.goos.current_method = previous;
        let function = std::mem::replace(&mut self.current, caller).function;
        let ty = result?;
        let id = self.functions.len();
        self.functions.push(function);
        let inline = lambda.declarations.inline.map(|mode| {
            Box::new(InlineFunction {
                mode,
                owner: lambda.method_type,
                ty,
                params: lambda.params.all.into_iter().map(|(name, _)| name).collect(),
                body: lambda.body,
            })
        });
        Ok(Val::new(ty, ValKind::Function { id, keywords, inline }))
    }

    fn compile_function(&mut self, lambda: &Lambda, form: Object) -> Result<TypeSpecId, Error> {
        let args = crate::ir::ARG_REGS;
        if lambda.params.all.len() > args.len() {
            return Err(form.err("too many function arguments"));
        }
        if lambda.declarations.stack_reg {
            return Err(form.err("stack-reg requires a let binding"));
        }
        self.current.extern_labels = lambda.declarations.extern_labels;
        self.current.function.storage = lambda.declarations.storage.unwrap_or_default();
        self.current.function.alignment = lambda.declarations.alignment;
        self.current.function.asm = lambda.declarations.asm_func;
        self.current.function.interrupt = lambda.declarations.interrupt;
        self.current.function.no_gp = lambda.declarations.no_gp;
        self.current.function.segment = lambda.declarations.segment;
        self.current.function.name = lambda.name;
        self.current.behavior = lambda.behavior;
        let mut scope = Scope::new();
        let mut types = Vec::new();
        for ((name, ty), arg) in lambda.params.all.iter().copied().zip(args) {
            let ty = ty.unwrap_or_else(|| self.ty("object"));
            let reg = self.new_gpr_for_type(ty)?;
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
            let ty = value.ty;
            self.move_to(IrReg::Hreg(gprr(Gpr::V0)), &value, MovePolicy::Coalesce, form)?;
            ty
        });
        let function = &mut self.current.function;
        if function.storage.reg != Gpr::SP {
            let base = IrReg::Hreg(gprr(function.storage.reg));
            function.reservations.push((base, 0..function.code.len()));
        }
        Ok(self
            .specs
            .intern(self.goos.st.intern("function"), &types, lambda.behavior))
    }
}
