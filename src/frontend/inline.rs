use super::*;

impl FileCompiler<'_> {
    pub(crate) fn define_inline_new(&mut self, owner: SymId, init: Object) -> Result<(), Error> {
        if init.symi_e().ok() == Some(sym!("#f")) {
            return Ok(());
        }
        let mut args = it(init);
        if args.next_e(&self.goos.heap)?.symi_e()? != sym!("lambda") {
            return Err(init.err("expected a lambda or #f for :inline-new"));
        }
        let lambda = self.compile_lambda(args)?;
        if !lambda.params.keywords.is_empty() || lambda.declarations.asm_func {
            return Err(init.err("inline constructors do not support &key or asm-func"));
        }
        let mut params = Vec::new();
        let mut types = Vec::new();
        for (name, ty) in lambda.params.all {
            params.push(name);
            types.push(ty.ok_or_else(|| init.err("expected typed constructor parameters"))?);
        }
        let obj = self.specs.simple(owner);
        if types.first() != Some(&obj) {
            return Err(init.err("first parameter must be the object being initialized"));
        }
        types.push(obj);
        let f = InlineFunction {
            owner: Some(owner),
            mode: InlineMode::Preferred,
            ty: self.specs.intern(sym!("function"), &types, None),
            params,
            body: lambda.body,
        };
        self.defs.define_inline_function(sym!(":inline-new"), Box::new(f), init.span_e()?)
    }

    pub(super) fn inline_constructor(
        &mut self,
        name: SymId,
        form: Object,
    ) -> Result<Option<InlineFunction>, Error> {
        self.inline_candidate(Some(name), sym!(":inline-new"), self.inline_preference, form)
    }

    pub(super) fn call_inline_constructor(
        &mut self,
        init: InlineFunction,
        addr: Val,
        args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let receiver = self.copy_parameter(addr, form)?;
        self.inline_call(sym!(":inline-new"), init, vec![receiver], args, form)
    }

    pub(super) fn compile_with_inline(
        &mut self,
        mut args: ListIterator,
        statement_position: bool,
    ) -> Result<Val, Error> {
        let flag = args.next_e(&self.goos.heap)?;
        let enabled = match self.constant_value(flag)?.kind {
            ValKind::Symbol(sym!("#t")) => true,
            ValKind::Symbol(sym!("#f")) => false,
            _ => return Err(flag.err("expected a constant boolean")),
        };
        let previous = self.inline_preference.replace(enabled);
        let result = self.compile_begin(args.p, statement_position);
        self.inline_preference = previous;
        result
    }

    pub(super) fn function_call(
        &mut self,
        target: Val,
        head: Object,
        args: ListIterator,
        form: Object,
        statement_position: bool,
        preference: Option<bool>,
    ) -> Result<Val, Error> {
        if let ValKind::Global(name) = target.kind {
            if let Some(f) = self.inline_candidate(None, name, preference, form)? {
                return self.inline_call(name, f, Vec::new(), args, form);
            }
        } else if preference == Some(true) {
            self.warn_inline("indirect call", form);
        }
        self.compile_call(target, head, Vec::new(), args, form, statement_position)
    }

    fn warn_inline(&self, name: &str, form: Object) {
        let location = self.goos.reader.format_err_span(&form.span);
        eprintln!("warning: unable to inline {name}\n{location}");
    }

    pub(super) fn inline_candidate(
        &mut self,
        owner: Option<SymId>,
        name: SymId,
        preference: Option<bool>,
        form: Object,
    ) -> Result<Option<InlineFunction>, Error> {
        if preference == Some(false) {
            return Ok(None);
        }
        if let Some(f) = self
            .defs
            .try_lookup_inline_function(owner, name, form.span_e()?)
            && (f.mode == InlineMode::Preferred || preference == Some(true))
            && !self.inlining.contains(&(owner, name))
        {
            return Ok(Some(f.clone()));
        }
        if preference == Some(true) {
            self.warn_inline(self.goos.st.lookup(name), form);
        }
        Ok(None)
    }

    pub(super) fn inline_call(
        &mut self,
        name: SymId,
        f: InlineFunction,
        mut values: Vec<(VRegId, TypeSpecId)>,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let args = args.collect_vec(&self.goos.heap)?;
        let count = values.len() + args.len();
        if count != f.params.len() {
            return Err(form.err(format!("expected {} arguments, got {count}", f.params.len())));
        }
        for arg in args {
            let value = self.compile_form(arg, false)?;
            let value = self.coerce_call_arg(f.ty, values.len(), value, arg, form)?;
            values.push(self.copy_parameter(value, arg)?);
        }

        // Share the caller's IR, but keep its locals, labels and return blocks out of scope.
        // this is a super hack.
        let mut caller = std::mem::take(&mut self.current);
        std::mem::swap(&mut caller.function, &mut self.current.function);
        let previous =
            std::mem::replace(&mut self.goos.current_method, f.owner.map(|ty| (ty, name)));
        self.inlining.push((f.owner, name));
        let spec = self.specs.get(f.ty);
        let ret = *spec.args.last().unwrap();
        self.current.behavior = spec.behavior;
        // The signature checks the arguments, but the inline body sees their actual types.
        self.current.params = values;
        let mut scope = Scope::new();
        for (param, &(reg, ty)) in f.params.into_iter().zip(&self.current.params) {
            scope.insert(param, (Binding::Register(IrReg::VReg(reg)), ty));
        }
        self.current.scopes.push(scope);
        let result = self.compile_block(Symbol::Interned(sym!("#f")), f.body, form);
        self.inlining.pop();
        self.goos.current_method = previous;
        std::mem::swap(&mut caller.function, &mut self.current.function);
        self.current = caller;
        let value = result?;
        if name == sym!(":inline-new") && !self.typespec_matches(ret, value.ty)? {
            return Err(form.err("inline constructor must return the initialized object"));
        }
        // As with a call through v0, even a none result can be forwarded by the caller.
        let reg = self.new_gpr_for_type(ret)?;
        self.move_to(IrReg::VReg(reg), &value, MovePolicy::Coalesce, form)?;
        Ok(Val::reg(ret, reg))
    }
}
