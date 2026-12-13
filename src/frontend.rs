//! This file implements the compiler's frontend, the framework used to compile functions.

use crate::definition::DefinitionContext;
use crate::goos::Goos;
use crate::intern::sym;
use crate::scheme_object::{Error, Object, Value, it};
use crate::type_system::{TypeKind, TypeSpecTable};

pub(crate) struct FileCompiler<'a> {
    pub goos: &'a mut Goos,
    pub specs: &'a mut TypeSpecTable,
    pub defs: DefinitionContext<'a>,
}

impl FileCompiler<'_> {
    pub fn compile_file(&mut self, code: Object) -> Result<(), Error> {
        self.compile_body(code)
    }

    pub fn compile_body(&mut self, body: Object) -> Result<(), Error> {
        let mut forms = it(body);
        while let Some(form) = forms.next(&self.goos.heap) {
            self.compile_form(form?)?;
        }
        Ok(())
    }

    pub fn compile_form(&mut self, form: Object) -> Result<(), Error> {
        match form.value {
            Value::Pair(_) => self.compile_pair(form),
            _ => Err(form.err("unsupported form")),
        }
    }

    fn compile_pair(&mut self, form: Object) -> Result<(), Error> {
        let mut args = it(form);
        let head = args.next_e(&self.goos.heap)?;
        match head.symi_e()? {
            sym!("deftype") => self.deftype(args)?,
            sym!("deftype-extern") => self.deftype_extern(args)?,
            sym!("defenum") => self.defenum(args)?,
            sym!("defconstant") => {
                let [name, value] = args.collect_exact(&self.goos.heap)?;
                self.defs
                    .define_constant(name.symi_e()?, value, name.span_e()?)?;
            }
            _ => return Err(head.err("unsupported top-level form")),
        }
        Ok(())
    }

    // TODO: very temporary version
    pub fn constant_i64(&mut self, form: Object) -> Result<i64, Error> {
        match self.constant_integer(form)? {
            Value::SInteger(n) => Ok(n),
            Value::UInteger(n) => n
                .try_into()
                .map_err(|_| form.err("expected a signed 64-bit integer")),
            _ => unreachable!(),
        }
    }

    // TODO: very temporary version
    pub fn constant_u64(&mut self, form: Object) -> Result<u64, Error> {
        match self.constant_integer(form)? {
            Value::UInteger(n) => Ok(n),
            Value::SInteger(n) => n
                .try_into()
                .map_err(|_| form.err("expected an unsigned 64-bit integer")),
            _ => unreachable!(),
        }
    }

    // TODO: very temporary version
    fn constant_integer(&mut self, mut form: Object) -> Result<Value, Error> {
        let mut seen = Vec::new();
        loop {
            match form.value {
                Value::SInteger(_) | Value::UInteger(_) => return Ok(form.value),
                Value::Symbol(_) => {
                    let name = form.symi_e()?;
                    if seen.contains(&name) {
                        return Err(form.err("cyclic constant"));
                    }
                    seen.push(name);
                    form = self.defs.lookup_constant(name, form.span_e()?)?;
                }
                Value::Pair(_) => {
                    let mut args = it(form);
                    let name = args.next_e(&self.goos.heap)?;
                    let ty = self.defs.lookup_type(name.symi_e()?, name.span_e()?)?;
                    let TypeKind::Enum(e) = &ty.kind else {
                        return Err(name.err("expected an enum"));
                    };
                    let member = |arg: Object| {
                        e.entries
                            .get(&arg.symi_e()?)
                            .copied()
                            .ok_or_else(|| arg.err("unknown enum member"))
                    };
                    if !e.bit_list {
                        let [arg] = args.collect_exact(&self.goos.heap)?;
                        let n = member(arg)?;
                        return Ok(if e.base.sign_extend {
                            Value::SInteger(n as i64)
                        } else {
                            Value::UInteger(n)
                        });
                    }
                    let mut mask = 0;
                    while let Some(arg) = args.next(&self.goos.heap) {
                        mask |= 1u64 << member(arg?)?;
                    }
                    return Ok(Value::UInteger(mask));
                }
                _ => return Err(form.err("expected a constant integer")),
            }
        }
    }

    // TODO: very temporary version
    pub fn constant_u32(&mut self, form: Object) -> Result<u32, Error> {
        self.constant_u64(form)?
            .try_into()
            .map_err(|_| form.err("expected a nonnegative 32-bit integer"))
    }
}
