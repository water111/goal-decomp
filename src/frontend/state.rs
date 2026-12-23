use super::*;

impl FileCompiler<'_> {
    fn state_handlers(&mut self, mut args: ListIterator) -> Result<Vec<(SymId, Object)>, Error> {
        let mut handlers = Vec::new();
        while let Some(key) = args.next(&self.goos.heap) {
            let key = key?;
            let field = match key.keyword(&self.goos.st) {
                Some(name @ ("code" | "enter" | "exit" | "event" | "trans" | "post")) => {
                    self.goos.st.intern(&name.to_owned())
                }
                _ => return Err(key.err("unknown state handler")),
            };
            if handlers.iter().any(|&(name, _)| name == field) {
                return Err(key.err("duplicate state handler"));
            }
            handlers.push((field, args.next_e(&self.goos.heap)?));
        }
        Ok(handlers)
    }

    pub(super) fn define_state_handlers(&mut self, mut args: ListIterator) -> Result<Val, Error> {
        let owner = args.next_e(&self.goos.heap)?;
        if !self.defs.is_subtype(owner.symi_e()?, sym!("process"))? {
            return Err(owner.err("expected a process type"));
        }
        let handlers = args.p;
        for (_, handler) in self.state_handlers(args)? {
            handler.symi_e()?;
        }
        self.defs
            .define_state_handlers(owner.symi_e()?, handlers, owner.span_e()?)?;
        Ok(self.none())
    }

    fn check_handler(
        &mut self,
        owner: SymId,
        field: SymId,
        expected: TypeSpecId,
        actual: TypeSpecId,
        params: &mut Vec<TypeSpecId>,
        expr: Object,
    ) -> Result<(), Error> {
        let handler = self.specs.get(actual);
        if let Some(parent) = handler.behavior
            && !self.defs.is_subtype(owner, parent)?
        {
            return Err(expr.err("handler belongs to an incompatible process type"));
        }
        let Some((_, args)) = handler.args.split_last() else {
            return Ok(()); // #f or an untyped function
        };

        // Enter and code receive the same arguments. Either may ignore trailing arguments.
        if matches!(field, sym!("enter") | sym!("code")) {
            let count = args.len();
            for i in 0..count {
                let ty = self.specs.get(actual).args[i];
                if let Some(prev) = params.get_mut(i) {
                    *prev = self.common_type(*prev, ty)?;
                } else {
                    params.push(ty);
                }
            }
        } else {
            let signature = self.specs.get(expected);
            let required = signature
                .args
                .split_last()
                .map_or(&[][..], |(_, args)| args);
            if args != required {
                return Err(expr
                    .err(format!("wrong parameters for {} handler", self.goos.st.lookup(field))));
            }
        }
        Ok(())
    }

    pub(super) fn define_state(
        &mut self,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let name = args.next_e(&self.goos.heap)?;
        let id = name.symi_e()?;
        let at = name.span_e()?;
        let types = args.next_e(&self.goos.heap)?;
        let [proc] = it(types).collect_exact(&self.goos.heap)?;
        let owner = proc.symi_e()?;
        if !self.defs.is_subtype(owner, sym!("process"))? {
            return Err(proc.err("expected a process type"));
        }

        let ty = self.defs.lookup_type(&self.goos.st, owner, at)?;
        let method = ty
            .methods
            .iter()
            .enumerate()
            .find(|(_, m)| m.name == id && self.specs.get(m.ty).base == sym!("state"));
        let slot = method.map(|(index, _)| index);
        let declared = match method {
            Some((_, m)) => Some(m.ty),
            None => self.defs.try_lookup_global(id, at),
        };

        let init = args.next_e(&self.goos.heap)?;
        let state = self.compile_form(init, false)?;
        let state_ty = self.ty("state");
        if state.ty != state_ty {
            return Err(init.err("expected a state"));
        }
        let reg = self.to_vreg(&state, RegKind::Gpr, init)?;
        if let Some(slot) = slot {
            let value = Val::reg(self.ty("function"), reg);
            self.install_method(owner, slot, value, form, true)?;
        } else {
            self.store_global(id, Val::reg(state_ty, reg), form)?;
        }

        let mut handlers = self.state_handlers(args)?;
        if let Some(defaults) = self.defs.state_handlers(owner, at) {
            for (field, value) in self.state_handlers(it(defaults))? {
                if !handlers.iter().any(|&(key, _)| key == field) {
                    handlers.push((field, value));
                }
            }
        }

        let function = self.ty("function");
        let mut params = Vec::new();
        for (field, expr) in handlers {
            let dest = self.field_value(Val::reg(state_ty, reg), field, None, expr)?;
            let value = self.assignment_value(function, expr)?;
            self.check_handler(owner, field, dest.ty, value.ty, &mut params, expr)?;
            self.store_place(dest, value, expr)?;
        }

        // Virtual overrides keep the argument types and specialize the process type.
        let n = params.len();
        params.push(self.specs.simple(owner));
        let signature = self.specs.intern(sym!("state"), &params, None);
        if let Some(expected) = declared {
            let spec = self.specs.get(expected);
            if spec.base != sym!("state")
                || spec.args.len() != params.len()
                || spec.args[..n] != params[..n]
            {
                return Err(name.err(format!(
                    "state declared as {}, got {}",
                    self.specs.format(expected, &self.goos.st),
                    self.specs.format(signature, &self.goos.st)
                )));
            }
        }
        if slot.is_none() {
            self.defs.define_global(id, signature, at)?;
        }
        Ok(Val::reg(signature, reg))
    }
}
