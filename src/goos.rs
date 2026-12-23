use crate::intern::{SymId, SymbolTable, sym};
use crate::read::{FileId, FilePath, Reader, SpanRef};
use crate::scheme_object::{
    Closure, ClosureId, EnvId, Environment, Error, Heap, KeywordParam, ListIterator, Object,
    PairId, Parameters, Symbol, Value, it,
};
use std::path::PathBuf;

pub struct Goos {
    pub want_exit: bool,
    pub reader: Reader,
    pub heap: Heap,
    pub st: SymbolTable,
    repl_file: FileId,
    root_env: EnvId,
    next_gensym: u64,
    pub(crate) enum_names: std::collections::BTreeMap<SymId, Vec<SymId>>,
    pub(crate) current_method: Option<(SymId, SymId)>,
}

impl ListIterator {
    pub fn next_eval(&mut self, goos: &mut Goos, env: EnvId) -> Option<Result<Object, Error>> {
        let next = self.next(&goos.heap)?;
        Some(next.and_then(|obj| goos.eval(&obj, env)))
    }

    pub fn next_eval_e(&mut self, goos: &mut Goos, env: EnvId) -> Result<Object, Error> {
        if let Some(next) = self.next_eval(goos, env) {
            next
        } else {
            Err(self.p.err("Unexpected end of list"))
        }
    }

    pub fn collect_exact_eval<const N: usize>(
        &mut self,
        goos: &mut Goos,
        env: EnvId,
    ) -> Result<[Object; N], Error> {
        let mut items = [Object::empty_list(); N];
        for slot in &mut items {
            *slot = self.next_eval_e(goos, env)?;
        }
        self.ended_e()?;
        Ok(items)
    }
}

struct ListBuilder {
    head: Object,
    tail: Option<PairId>,
}

impl ListBuilder {
    pub fn new() -> Self {
        Self {
            head: Object::empty_list(),
            tail: None,
        }
    }

    pub fn push(&mut self, heap: &mut Heap, obj: Object) {
        let pair = heap.alloc_pair(obj, Object::empty_list());
        let obj = Object::make_pair(pair, None);
        if let Some(tail) = self.tail {
            heap.pairs.get_mut(tail).cdr = obj;
        } else {
            self.head = obj;
        }
        self.tail = Some(pair);
    }

    pub fn end_with_splice(self, heap: &mut Heap, obj: Object) -> Object {
        if let Some(tail) = self.tail {
            heap.pairs.get_mut(tail).cdr = obj;
            self.head
        } else {
            obj
        }
    }
}

fn fold_numbers<T>(
    first: T,
    mut rest: impl Iterator<Item = Result<Object, Error>>,
    convert: impl Fn(&Object) -> Result<T, Error>,
    combine: impl Fn(T, T) -> Option<T>,
) -> Result<T, Error> {
    rest.try_fold(first, |acc, x| {
        let x = x?;
        let val = convert(&x)?;
        combine(acc, val).ok_or_else(|| x.err("arith error"))
    })
}

fn negate_number(x: &Object) -> Result<Object, Error> {
    match x.value {
        Value::Float(x) => Ok(Object::make_float(-x, None)),
        Value::SInteger(x) => Ok(Object::make_sinteger(-x, None)),
        _ => Err(x.err("expected float or integer")),
    }
}

fn recip_number(x: &Object) -> Result<Object, Error> {
    match x.value {
        Value::Float(x) => Ok(Object::make_float(x.recip(), None)),
        _ => Err(x.err("expected float")),
    }
}

const STANDARD_LIB: &str = include_str!("scommon.gs");

impl Goos {
    pub fn new(root_path: PathBuf) -> Result<Self, String> {
        let mut reader = Reader::new(root_path);
        let repl_file = reader.intern_file(&FilePath::Virtual("goos-repl".to_owned()));
        let mut heap = Heap::new();
        let mut root_env = Environment::new(None);
        for s in [sym!("#f"), sym!("#t")] {
            root_env
                .bindings
                .insert(Symbol::Interned(s), Object::symbol(s));
        }
        let root_env = heap.envs.alloc_root(root_env);
        let mut st = SymbolTable::new();
        heap.envs
            .get_mut(root_env)
            .bindings
            .insert(Symbol::Interned(st.intern("*global-env*")), Object::env(root_env));
        let mut goos = Self {
            want_exit: false,
            reader,
            heap,
            st,
            repl_file,
            root_env,
            next_gensym: 0,
            enum_names: Default::default(),
            current_method: None,
        };

        let path = FilePath::Relative(PathBuf::from("scommon.gs"));
        let id = goos.reader.intern_file(&path);
        let code = goos.reader.update_file_contents(
            id,
            STANDARD_LIB.to_owned(),
            &mut goos.heap,
            &mut goos.st,
        )?;
        goos.eval_body(code.code, goos.root_env)
            .map_err(|e| format!("{}\n{}", e.err, goos.reader.format_err_span(&e.loc)))?;
        Ok(goos)
    }

    pub fn read_eval_print(&mut self, input: String) -> Result<String, String> {
        let read_result = self.reader.update_file_contents(
            self.repl_file,
            input,
            &mut self.heap,
            &mut self.st,
        )?;

        let eval_result = self
            .eval_body(read_result.code, self.root_env)
            .map_err(|e| format!("{}\n{}", e.err, self.reader.format_err_span(&e.loc)))?;

        let mut ret = String::new();
        eval_result.write(&self.heap, &self.st, &mut ret).unwrap();
        Ok(ret)
    }

    fn eval_pair(&mut self, pair: PairId, env: EnvId) -> Result<Object, Error> {
        let p = &self.heap.pairs.get(pair);
        let (car, rest) = (p.car, p.cdr);
        let Value::Symbol(Symbol::Interned(sid)) = car.value else {
            return self.eval_application(car, rest, env);
        };
        let eval: fn(&mut Self, Object, Object, EnvId) -> Result<Object, Error> = match sid {
            sym!("define") => Self::eval_define,
            sym!("set!") => Self::eval_set,
            sym!("let") => Self::eval_let,
            sym!("let*") => Self::eval_letstar,
            sym!("lambda") => Self::eval_lambda,
            sym!("macro") => Self::eval_macro,
            sym!("cond") => Self::eval_cond,
            sym!("or") => Self::eval_or,
            sym!("and") => Self::eval_and,
            sym!("while") => Self::eval_while,
            sym!("quote") => Self::eval_quote,
            sym!("quasiquote") => Self::eval_quasiquote,
            // Non-special
            sym!("begin") => return self.eval_body(rest, env),
            sym!("read") => Self::eval_read,
            sym!("print") => Self::eval_print,
            sym!("error") => Self::eval_error,
            sym!("exit") => Self::eval_exit,
            sym!("eq?") => Self::eval_eq,
            sym!("equal?") => Self::eval_equal,
            sym!("+") => Self::eval_add,
            sym!("*") => Self::eval_mul,
            sym!("-") => Self::eval_sub,
            sym!("/") => Self::eval_div,
            sym!("ash") => Self::eval_ash,
            sym!("=") => Self::eval_num_equal,
            sym!("<") => Self::eval_num_less,
            sym!(">") => Self::eval_num_greater,
            sym!("<=") => Self::eval_num_less_equal,
            sym!(">=") => Self::eval_num_greater_equal,
            sym!("eval") => Self::eval_eval,
            sym!("car") => Self::eval_car,
            sym!("cdr") => Self::eval_cdr,
            sym!("set-car!") => Self::eval_set_car,
            sym!("set-cdr!") => Self::eval_set_cdr,
            sym!("cons") => Self::eval_cons,
            sym!("get-enum-vals") => Self::eval_get_enum_vals,
            sym!("keyword->symbol") => Self::eval_keyword_to_symbol,
            sym!("symbol->string") => Self::eval_symbol_to_string,
            sym!("string->symbol") => Self::eval_string_to_symbol,
            sym!("string->list") => Self::eval_string_to_list,
            sym!("list->string") => Self::eval_list_to_string,
            sym!("char-upcase") => Self::eval_char_upcase,
            sym!("string-length") => Self::eval_string_length,
            sym!("string-ref") => Self::eval_string_ref,
            sym!("string-append") => Self::eval_string_append,
            sym!("current-method-type") => return self.eval_current_method_type(car, rest, env),
            sym!("current-method-name") => return self.eval_current_method_name(car, rest, env),
            sym!("gensym") => Self::eval_gensym,
            sym!("null?") => Self::eval_null,
            sym!("type?") => Self::eval_type,
            sym!("type-of") => Self::eval_type_of,
            _ => Self::eval_application,
        };
        eval(self, car, rest, env)
    }

    fn eval_application(&mut self, car: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let head = self.eval(&car, env)?;
        if let Value::Closure(closure) = head.value {
            if self.heap.closures.get(closure).func {
                return self.invoke(closure, rest, env);
            }
            let expanded = self.invoke(closure, rest, env)?;
            return self.eval(&expanded, env);
        }

        Err(car.err("expected a callable"))
    }

    pub fn invoke(
        &mut self,
        closure: ClosureId,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let func_env = self.bind_arguments(closure, rest, env)?;
        let func_env = self.heap.envs.alloc(func_env);
        let body = self.heap.closures.get(closure).body;
        self.eval_body(body, func_env)
    }

    fn get_keyword_key(
        &self,
        form: Object,
        params: &Parameters,
        env: &Environment,
    ) -> Result<Option<Symbol>, Error> {
        if params.key.is_empty() {
            return Ok(None);
        }
        let Some(keyword) = form.keyword(&self.st) else {
            return Ok(None);
        };

        let key = params.key.iter().find(|k| match k.name {
            Symbol::Interned(s) => self.st.lookup(s) == keyword,
            _ => false,
        });

        let Some(key) = key else {
            return Err(form.err(format!("unknown keyword argument: :{keyword}")));
        };

        if env.bindings.contains_key(&key.name) {
            return Err(form.err(format!("duplicate keyword argument: :{keyword}")));
        }

        Ok(Some(key.name))
    }

    fn bind_defaults(
        &mut self,
        id: ClosureId,
        caller_env: EnvId,
        func_env: &mut Environment,
        loc: Option<SpanRef>,
    ) -> Result<(), Error> {
        let nkeys = self.heap.closures.get(id).params.key.len();
        for i in 0..nkeys {
            let key = &self.heap.closures.get(id).params.key[i];
            let name = key.name;

            if func_env.bindings.contains_key(&name) {
                continue;
            }

            let Some(default) = key.default_value else {
                return Err(Error {
                    err: format!("missing keyword argument: :{}", name.to_string(&self.st)),
                    loc,
                });
            };

            let value = self.eval(&default, caller_env)?;
            func_env.bindings.insert(name, value);
        }

        Ok(())
    }

    fn bind_arguments(
        &mut self,
        id: ClosureId,
        forms: Object,
        caller_env: EnvId,
    ) -> Result<Environment, Error> {
        let mut p = it(forms);
        let mut plain = 0;
        let mut rest_list = ListBuilder::new();
        let mut func_env = Environment::new(Some(self.heap.closures.get(id).env));
        let func = self.heap.closures.get(id).func;

        while let Some(form) = p.next(&self.heap) {
            let form = form?;
            let params = &self.heap.closures.get(id).params;

            let (name, form) = if let Some(key) = self.get_keyword_key(form, params, &func_env)? {
                (Some(key), p.next_e(&self.heap)?)
            } else if plain < params.plain.len() {
                let name = params.plain[plain];
                plain += 1;
                (Some(name), form)
            } else if params.rest.is_some() {
                (None, form)
            } else {
                return Err(form.err("too many plain arguments"));
            };

            let value = if func {
                self.eval(&form, caller_env)?
            } else {
                form
            };

            if let Some(name) = name {
                func_env.bindings.insert(name, value);
            } else {
                rest_list.push(&mut self.heap, value);
            }
        }

        let params = &self.heap.closures.get(id).params;
        if plain < params.plain.len() {
            return Err(forms.err("too few plain arguments"));
        }

        if let Some(name) = params.rest {
            func_env.bindings.insert(name, rest_list.head);
        }

        // Set missing keywords to defaults.
        self.bind_defaults(id, caller_env, &mut func_env, forms.span)?;

        Ok(func_env)
    }

    fn env_lookup(&self, sym: &Symbol, mut env: EnvId) -> Option<Object> {
        loop {
            let e = self.heap.envs.get(env);
            if let Some(v) = e.bindings.get(sym) {
                return Some(*v);
            }

            env = e.parent?;
        }
    }

    fn parse_keyword_param(&self, param: Object) -> Result<KeywordParam, Error> {
        match param.value {
            Value::Symbol(name) => Ok(KeywordParam {
                name,
                default_value: None,
            }),
            Value::Pair(_) => {
                let [name, default] = it(param).collect_exact::<2>(&self.heap)?;
                Ok(KeywordParam {
                    name: name.sym_e()?,
                    default_value: Some(default),
                })
            }
            _ => Err(param.err("expected keyword parameter")),
        }
    }

    fn parse_parameters(&self, param_list: Object) -> Result<Parameters, Error> {
        let mut p = ListIterator::new(param_list);
        let mut params = Parameters::default();
        while let Some(it) = p.next(&self.heap) {
            let mut dup = None;
            let it = it?;
            let sym = it.sym_e()?;
            if sym == Symbol::Interned(sym!("&rest")) {
                let name = p.next_e(&self.heap)?.sym_e()?;
                if params.contains_name(name) {
                    dup = Some(name);
                }
                params.rest = Some(name);
                p.ended_e()?;
            } else if sym == Symbol::Interned(sym!("&key")) {
                let param = self.parse_keyword_param(p.next_e(&self.heap)?)?;
                if params.contains_name(param.name) {
                    dup = Some(param.name);
                }
                params.key.push(param);
            } else {
                if params.contains_name(sym) {
                    dup = Some(sym);
                }
                params.plain.push(sym);
            }
            if let Some(dup) = dup {
                return Err(
                    it.err(format!("duplicate parameter name: {}", dup.to_string(&self.st)))
                );
            }
        }
        Ok(params)
    }

    fn eval_symbol(
        &mut self,
        sym: &Symbol,
        env: EnvId,
        loc: &Option<SpanRef>,
    ) -> Result<Object, Error> {
        if let Some(v) = self.env_lookup(sym, env) {
            Ok(v)
        } else {
            Err(Error {
                err: format!("{} not bound", sym.to_string(&self.st)),
                loc: *loc,
            })
        }
    }

    fn eval(&mut self, obj: &Object, env: EnvId) -> Result<Object, Error> {
        match obj.value {
            Value::Float(_)
            | Value::EmptyList
            | Value::SInteger(_)
            | Value::UInteger(_)
            | Value::String(_)
            | Value::Closure(_)
            | Value::Builtin(_)
            | Value::Env(_) => Ok(*obj),
            Value::Pair(p) => self.eval_pair(p, env),
            Value::Symbol(sym) => self.eval_symbol(&sym, env, &obj.span),
        }
    }

    fn eval_n<const N: usize>(
        &mut self,
        obj: &[Object; N],
        env: EnvId,
    ) -> Result<[Object; N], Error> {
        let mut ret = [Object::empty_list(); N];
        for i in 0..N {
            ret[i] = self.eval(&obj[i], env)?;
        }
        Ok(ret)
    }

    fn eval_body(&mut self, rest: Object, env: EnvId) -> Result<Object, Error> {
        let mut p = ListIterator::new(rest);
        let mut ret = Object::empty_list();
        while let Some(it) = p.next_eval(self, env) {
            ret = it?;
        }
        Ok(ret)
    }

    fn eval_define(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let mut p = ListIterator::new(rest);
        let name = p.next_e(&self.heap)?.sym_e()?;
        let val = p.next_eval_e(self, env)?;
        p.ended_e()?;
        self.heap.envs.get_mut(env).bindings.insert(name, val);
        Ok(val)
    }

    fn eval_set(&mut self, _: Object, rest: Object, mut env: EnvId) -> Result<Object, Error> {
        let mut p = ListIterator::new(rest);
        let name = p.next_e(&self.heap)?;
        let sym = name.sym_e()?;
        let val = p.next_eval_e(self, env)?;
        p.ended_e()?;

        loop {
            let e = self.heap.envs.get_mut(env);
            if let Some(v) = e.bindings.get_mut(&sym) {
                *v = val;
                return Ok(val);
            }
            let Some(parent) = e.parent else {
                return Err(name.err(format!("{} not bound", sym.to_string(&self.st))));
            };
            env = parent;
        }
    }

    fn eval_read(&mut self, obj: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let mut p = ListIterator::new(rest);
        let val = p.next_eval_e(self, env)?.str_e()?;
        p.ended_e()?;
        let file = self
            .reader
            .intern_file(&FilePath::Virtual("read".to_string()));
        let contents = self.heap.strings.get(val).clone();
        self.reader
            .update_file_contents(file, contents, &mut self.heap, &mut self.st)
            .map_err(|e| obj.err(format!("Failed to read\n{} From", e)))
            .map(|x| x.code)
    }

    fn eval_print(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let x = it(rest).collect_exact::<1>(&self.heap)?;
        let x = self.eval(&x[0], env)?;
        println!("{}", x.to_string(&self.heap, &self.st));
        Ok(Object::empty_list())
    }

    fn eval_error(&mut self, obj: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [message] = it(rest).collect_exact(&self.heap)?;
        let id = self.eval(&message, env)?.str_e()?;
        Err(obj.err(self.heap.strings.get(id).clone()))
    }

    fn eval_exit(&mut self, _: Object, rest: Object, _: EnvId) -> Result<Object, Error> {
        it(rest).ended_e()?;
        self.want_exit = true;
        Ok(Object::empty_list())
    }

    fn eval_eq(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [x, y] = self.eval_n(&it(rest).collect_exact::<2>(&self.heap)?, env)?;
        Ok(Object::bool(x.value.scheme_eq(&y.value)))
    }

    fn eval_equal(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [x, y] = self.eval_n(&it(rest).collect_exact::<2>(&self.heap)?, env)?;
        Ok(Object::bool(x.value.scheme_equal(&y.value, &self.heap)))
    }

    fn eval_quote(&mut self, _: Object, rest: Object, _: EnvId) -> Result<Object, Error> {
        Ok(it(rest).collect_exact::<1>(&self.heap)?[0])
    }

    fn coerce_float(x: &Object) -> Result<f64, Error> {
        match x.value {
            Value::Float(x) => Ok(x),
            Value::SInteger(x) => Ok(x as f64),
            Value::UInteger(x) => Ok(x as f64),
            _ => Err(x.err("expected number")),
        }
    }

    fn coerce_int(x: &Object) -> Result<i64, Error> {
        match x.value {
            Value::Float(x) => Ok(x as i64),
            Value::SInteger(x) => Ok(x),
            Value::UInteger(x) => Ok(x as i64),
            _ => Err(x.err("expected number")),
        }
    }

    fn coerce_uint(x: &Object) -> Result<u64, Error> {
        match x.value {
            Value::Float(x) => Ok(x as u64),
            Value::SInteger(x) => Ok(x as u64),
            Value::UInteger(x) => Ok(x),
            _ => Err(x.err("expected number")),
        }
    }

    fn fold_num(
        &mut self,
        rest: Object,
        env: EnvId,
        int: impl Fn(i64, i64) -> Option<i64>,
        uint: impl Fn(u64, u64) -> Option<u64>,
        float: impl Fn(f64, f64) -> Option<f64>,
        unary: Option<fn(&Object) -> Result<Object, Error>>,
    ) -> Result<Object, Error> {
        let mut p = it(rest);
        let first = p.next_eval_e(self, env)?;
        if let Some(unary) = unary
            && p.ended()
        {
            return unary(&first);
        }
        let rest = std::iter::from_fn(|| p.next_eval(self, env));
        let value = match first.value {
            Value::SInteger(x) => Value::SInteger(fold_numbers(x, rest, Self::coerce_int, int)?),
            Value::UInteger(x) => Value::UInteger(fold_numbers(x, rest, Self::coerce_uint, uint)?),
            Value::Float(x) => Value::Float(fold_numbers(x, rest, Self::coerce_float, float)?),
            _ => {
                return Err(first.err("expected a number"));
            }
        };
        Ok(Object { value, span: None })
    }

    fn eval_compare(
        &mut self,
        rest: Object,
        env: EnvId,
        pred: impl Fn(std::cmp::Ordering) -> bool,
    ) -> Result<Object, Error> {
        let [a, b] = self.eval_n(&it(rest).collect_exact::<2>(&self.heap)?, env)?;

        let ord = match a.value {
            Value::SInteger(x) => x.partial_cmp(&Self::coerce_int(&b)?),
            Value::UInteger(x) => x.partial_cmp(&Self::coerce_uint(&b)?),
            Value::Float(x) => x.partial_cmp(&Self::coerce_float(&b)?),
            _ => {
                return Err(a.err("expected a number"));
            }
        };
        Ok(Object::bool(ord.map(pred).unwrap_or(false)))
    }

    fn eval_add(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        let flt = |a, b| Some(a + b);
        self.fold_num(r, e, i64::checked_add, u64::checked_add, flt, None)
    }

    fn eval_mul(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        let flt = |a, b| Some(a * b);
        self.fold_num(r, e, i64::checked_mul, u64::checked_mul, flt, None)
    }

    fn eval_sub(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        let flt = |a, b| Some(a - b);
        self.fold_num(r, e, i64::checked_sub, u64::checked_sub, flt, Some(negate_number))
    }

    fn eval_div(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        let flt = |a, b| Some(a / b);
        self.fold_num(r, e, i64::checked_div, u64::checked_div, flt, Some(recip_number))
    }

    fn eval_ash(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [value, count] = it(rest).collect_exact_eval(self, env)?;
        let shift = match count.value {
            Value::SInteger(n) if (-63..=63).contains(&n) => n,
            Value::UInteger(n) if n < 64 => n as i64,
            Value::SInteger(_) | Value::UInteger(_) => {
                return Err(count.err("shift amount out of range"));
            }
            _ => return Err(count.err("expected an integer shift count")),
        };
        let result = match value.value {
            Value::SInteger(x) => Value::SInteger(if shift < 0 { x >> -shift } else { x << shift }),
            Value::UInteger(x) => Value::UInteger(if shift < 0 { x >> -shift } else { x << shift }),
            _ => return Err(value.err("ash requires an integer")),
        };
        Ok(Object {
            value: result,
            span: None,
        })
    }

    fn eval_num_equal(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        self.eval_compare(r, e, std::cmp::Ordering::is_eq)
    }

    fn eval_num_less(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        self.eval_compare(r, e, std::cmp::Ordering::is_lt)
    }

    fn eval_num_greater(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        self.eval_compare(r, e, std::cmp::Ordering::is_gt)
    }

    fn eval_num_less_equal(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        self.eval_compare(r, e, std::cmp::Ordering::is_le)
    }

    fn eval_num_greater_equal(&mut self, _: Object, r: Object, e: EnvId) -> Result<Object, Error> {
        self.eval_compare(r, e, std::cmp::Ordering::is_ge)
    }

    fn eval_eval(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [a] = it(rest).collect_exact_eval(self, env)?;
        self.eval(&a, env)
    }

    fn eval_car_cdr(&mut self, rest: Object, env: EnvId, car: bool) -> Result<Object, Error> {
        let [a] = it(rest).collect_exact_eval(self, env)?;
        match a.value {
            Value::Pair(x) => Ok(if car {
                self.heap.pairs.get(x).car
            } else {
                self.heap.pairs.get(x).cdr
            }),
            _ => Err(a.err("expected a pair")),
        }
    }

    fn eval_car(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.eval_car_cdr(rest, env, true)
    }

    fn eval_cdr(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.eval_car_cdr(rest, env, false)
    }

    fn eval_set_car_cdr(&mut self, rest: Object, env: EnvId, car: bool) -> Result<Object, Error> {
        let [a, b] = it(rest).collect_exact_eval(self, env)?;
        match a.value {
            Value::Pair(x) => {
                if car {
                    self.heap.pairs.get_mut(x).car = b;
                } else {
                    self.heap.pairs.get_mut(x).cdr = b;
                }
                Ok(a)
            }
            _ => Err(a.err("expected a pair")),
        }
    }

    fn eval_set_car(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.eval_set_car_cdr(rest, env, true)
    }

    fn eval_set_cdr(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.eval_set_car_cdr(rest, env, false)
    }

    fn eval_cons(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [car, cdr] = it(rest).collect_exact_eval(self, env)?;
        Ok(Object::make_pair(self.heap.alloc_pair(car, cdr), None))
    }

    fn eval_get_enum_vals(
        &mut self,
        car: Object,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let [name] = it(rest).collect_exact_eval(self, env)?;
        let entries = self
            .enum_names
            .get(&name.symi_e()?)
            .ok_or_else(|| name.err("unknown enum"))?;
        let mut result = ListBuilder::new();
        for &key in entries {
            result.push(&mut self.heap, Object::make_symbol(key, car.span_e()?));
        }
        Ok(result.head)
    }

    fn eval_keyword_to_symbol(
        &mut self,
        _: Object,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let [key] = it(rest).collect_exact_eval(self, env)?;
        let name = key
            .keyword(&self.st)
            .ok_or_else(|| key.err("expected a keyword"))?;
        let id = self.st.intern(&name.to_owned());
        Ok(Object::make_symbol(id, key.span_e()?))
    }

    fn eval_symbol_to_string(
        &mut self,
        car: Object,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let [name] = it(rest).collect_exact_eval(self, env)?;
        let text = self.st.lookup(name.symi_e()?).to_owned();
        Ok(self.heap.alloc_string(text, car.span_e()?))
    }

    fn eval_string_to_symbol(
        &mut self,
        car: Object,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let [text] = it(rest).collect_exact_eval(self, env)?;
        let id = self.st.intern(self.heap.strings.get(text.str_e()?));
        Ok(Object::make_symbol(id, car.span_e()?))
    }

    // GOOS represents characters as integer bytes, as in string-ref.
    fn char_byte(obj: Object) -> Result<u8, Error> {
        match obj.value {
            Value::SInteger(n) => u8::try_from(n),
            Value::UInteger(n) => u8::try_from(n),
            _ => return Err(obj.err("expected a character")),
        }
        .map_err(|_| obj.err("character out of range"))
    }

    fn eval_char_upcase(&mut self, car: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [ch] = it(rest).collect_exact_eval(self, env)?;
        let upper = Self::char_byte(ch)?.to_ascii_uppercase();
        Ok(Object::make_uinteger(u64::from(upper), car.span_e()?))
    }

    fn eval_string_to_list(
        &mut self,
        car: Object,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let [text] = it(rest).collect_exact_eval(self, env)?;
        let span = car.span_e()?;
        let mut result = ListBuilder::new();
        for byte in self.heap.strings.get(text.str_e()?).clone().bytes() {
            result.push(&mut self.heap, Object::make_uinteger(u64::from(byte), span));
        }
        Ok(result.head)
    }

    fn eval_list_to_string(
        &mut self,
        car: Object,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let [list] = it(rest).collect_exact_eval(self, env)?;
        let mut chars = it(list);
        let mut bytes = Vec::new();
        while let Some(ch) = chars.next(&self.heap) {
            bytes.push(Self::char_byte(ch?)?);
        }
        let text = String::from_utf8(bytes).map_err(|_| list.err("invalid UTF-8 string"))?;
        Ok(self.heap.alloc_string(text, car.span_e()?))
    }

    fn eval_string_length(
        &mut self,
        car: Object,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let [text] = it(rest).collect_exact_eval(self, env)?;
        let len = self.heap.strings.get(text.str_e()?).len();
        Ok(Object::make_sinteger(len as i64, car.span))
    }

    fn eval_string_ref(&mut self, car: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [text, index] = it(rest).collect_exact_eval(self, env)?;
        let bytes = self.heap.strings.get(text.str_e()?).as_bytes();
        let i = match index.value {
            Value::SInteger(i) => usize::try_from(i),
            Value::UInteger(i) => usize::try_from(i),
            _ => return Err(index.err("expected an integer index")),
        };
        let byte = i
            .ok()
            .and_then(|i| bytes.get(i))
            .ok_or_else(|| index.err("string index out of bounds"))?;
        Ok(Object::make_uinteger(u64::from(*byte), car.span_e()?))
    }

    fn eval_string_append(
        &mut self,
        car: Object,
        rest: Object,
        env: EnvId,
    ) -> Result<Object, Error> {
        let mut text = String::new();
        let mut args = it(rest);
        while let Some(value) = args.next_eval(self, env) {
            text.push_str(self.heap.strings.get(value?.str_e()?));
        }
        Ok(self.heap.alloc_string(text, car.span_e()?))
    }

    fn eval_current_method_type(
        &self,
        car: Object,
        rest: Object,
        _: EnvId,
    ) -> Result<Object, Error> {
        it(rest).ended_e()?;
        let Some((owner, _)) = self.current_method else {
            return Ok(Object::bool(false));
        };
        Ok(Object::make_symbol(owner, car.span_e()?))
    }

    fn eval_current_method_name(
        &self,
        car: Object,
        rest: Object,
        _: EnvId,
    ) -> Result<Object, Error> {
        it(rest).ended_e()?;
        let Some((_, name)) = self.current_method else {
            return Ok(Object::bool(false));
        };
        Ok(Object::make_symbol(name, car.span_e()?))
    }

    fn eval_gensym(&mut self, _: Object, rest: Object, _: EnvId) -> Result<Object, Error> {
        it(rest).ended_e()?;
        let sym = self.next_gensym;
        self.next_gensym += 1;
        Ok(Object::make_gensym(sym, None))
    }

    fn eval_null(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [a] = it(rest).collect_exact_eval(self, env)?;
        Ok(Object::bool(matches!(a.value, Value::EmptyList)))
    }

    fn eval_type(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [expected, obj] = it(rest).collect_exact_eval(self, env)?;
        match expected.symi_e()? {
            sym!("sinteger") => Ok(Object::bool(matches!(obj.value, Value::SInteger(_)))),
            sym!("uinteger") => Ok(Object::bool(matches!(obj.value, Value::UInteger(_)))),
            sym!("symbol") => Ok(Object::bool(matches!(obj.value, Value::Symbol(_)))),
            sym!("float") => Ok(Object::bool(matches!(obj.value, Value::Float(_)))),
            sym!("string") => Ok(Object::bool(matches!(obj.value, Value::String(_)))),
            sym!("pair") => Ok(Object::bool(matches!(obj.value, Value::Pair(_)))),
            sym!("closure") => Ok(Object::bool(matches!(obj.value, Value::Closure(_)))),
            sym!("builtin") => Ok(Object::bool(matches!(obj.value, Value::Builtin(_)))),
            sym!("env") => Ok(Object::bool(matches!(obj.value, Value::Env(_)))),
            sym!("empty-list") => Ok(Object::bool(matches!(obj.value, Value::EmptyList))),
            _ => Err(expected.err("expected a type")),
        }
    }

    fn eval_type_of(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [obj] = it(rest).collect_exact_eval(self, env)?;
        match obj.value {
            Value::SInteger(_) => Ok(Object::symbol(self.st.intern("sinteger"))),
            Value::UInteger(_) => Ok(Object::symbol(self.st.intern("uinteger"))),
            Value::Symbol(_) => Ok(Object::symbol(self.st.intern("symbol"))),
            Value::Float(_) => Ok(Object::symbol(self.st.intern("float"))),
            Value::String(_) => Ok(Object::symbol(self.st.intern("string"))),
            Value::Pair(_) => Ok(Object::symbol(self.st.intern("pair"))),
            Value::Closure(_) => Ok(Object::symbol(self.st.intern("closure"))),
            Value::Builtin(_) => Ok(Object::symbol(self.st.intern("builtin"))),
            Value::Env(_) => Ok(Object::symbol(self.st.intern("env"))),
            Value::EmptyList => Ok(Object::symbol(self.st.intern("empty-list"))),
        }
    }

    fn make_closure(
        &mut self,
        rest: Object,
        env: EnvId,
        lambda: bool,
    ) -> Result<ClosureId, Error> {
        let mut p = it(rest);
        let params = self.parse_parameters(p.next_e(&self.heap)?)?;

        Ok(self.heap.closures.alloc(Closure {
            func: lambda,
            params,
            body: p.p,
            env,
        }))
    }

    fn eval_lambda(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.make_closure(rest, env, true).map(Object::closure)
    }

    pub(crate) fn make_macro(&mut self, rest: Object) -> Result<ClosureId, Error> {
        self.make_closure(rest, self.root_env, false)
    }

    pub(crate) fn expand_macro(&mut self, id: ClosureId, rest: Object) -> Result<Object, Error> {
        self.invoke(id, rest, self.root_env)
    }

    fn eval_macro(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.make_closure(rest, env, false).map(Object::closure)
    }

    fn is_symbol(&self, x: &Object, sym: SymId) -> bool {
        if let Value::Symbol(Symbol::Interned(s)) = x.value {
            s == sym
        } else {
            false
        }
    }

    fn unwrap_reader_macro(&self, pair: PairId, name: SymId) -> Option<Object> {
        let p = self.heap.pairs.get(pair);
        if !self.is_symbol(&p.car, name) {
            return None;
        }

        if let Value::Pair(next) = p.cdr.value {
            let p = self.heap.pairs.get(next);
            if matches!(p.cdr.value, Value::EmptyList) {
                return Some(p.car);
            }
        }
        None
    }

    fn quasiquote(&mut self, form: Object, env: EnvId) -> Result<Object, Error> {
        let mut p = it(form);
        let mut list = ListBuilder::new();

        // TODO: it may be a good idea to copy spans...
        while let Some(next) = p.next(&self.heap) {
            let next = next?;
            if let Value::Pair(pair) = next.value {
                if let Some(unquote) = self.unwrap_reader_macro(pair, sym!("unquote")) {
                    let next_val = self.eval(&unquote, env)?;
                    list.push(&mut self.heap, next_val);
                } else if let Some(unquote) =
                    self.unwrap_reader_macro(pair, sym!("splice"))
                        .or_else(|| self.unwrap_reader_macro(pair, sym!("unquote-splicing")))
                {
                    let next_val = self.eval(&unquote, env)?;
                    if p.ended() {
                        return Ok(list.end_with_splice(&mut self.heap, next_val));
                    } else {
                        let mut s = it(next_val);
                        while let Some(next) = s.next(&self.heap) {
                            let next = next?;
                            list.push(&mut self.heap, next);
                        }
                    }
                } else {
                    let next_val = self.quasiquote(next, env)?;
                    list.push(&mut self.heap, next_val);
                }
            } else {
                list.push(&mut self.heap, next);
            }
        }

        Ok(list.head)
    }

    fn eval_quasiquote(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let [arg] = it(rest).collect_exact(&self.heap)?;
        self.quasiquote(arg, env)
    }

    fn eval_cond(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let mut p = it(rest);

        while let Some(next) = p.next(&self.heap) {
            let next = next?;

            let mut entry = it(next);
            let condition = entry.next_e(&self.heap)?;
            if self.is_symbol(&condition, sym!("else")) {
                return self.eval_body(entry.p, env);
            } else {
                let condition_result = self.eval(&condition, env)?;
                if condition_result.truthy() {
                    if entry.ended() {
                        return Ok(condition_result);
                    } else {
                        return self.eval_body(entry.p, env);
                    }
                }
            }
        }
        Ok(Object::symbol(sym!("#f")))
    }

    fn eval_short_circuit(&mut self, rest: Object, env: EnvId, and: bool) -> Result<Object, Error> {
        let mut p = it(rest);
        while let Some(next) = p.next(&self.heap) {
            let next = self.eval(&next?, env)?;
            if next.truthy() != and || p.ended() {
                return Ok(next);
            }
        }
        Ok(Object::symbol(if and { sym!("#t") } else { sym!("#f") }))
    }

    fn eval_or(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.eval_short_circuit(rest, env, false)
    }

    fn eval_and(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.eval_short_circuit(rest, env, true)
    }

    fn eval_let_letstar(&mut self, rest: Object, env: EnvId, star: bool) -> Result<Object, Error> {
        let new_env = self.heap.envs.alloc(Environment::new(Some(env)));
        let mut p = it(rest);
        let bindings = p.next_e(&self.heap)?;
        let body = p.p;

        let mut bindings_p = it(bindings);
        while let Some(binding) = bindings_p.next(&self.heap) {
            let [name, value] = it(binding?).collect_exact(&self.heap)?;
            let name = name.sym_e()?;
            let value = self.eval(&value, if star { new_env } else { env })?;
            self.heap.envs.get_mut(new_env).bindings.insert(name, value);
        }

        self.eval_body(body, new_env)
    }

    fn eval_let(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.eval_let_letstar(rest, env, false)
    }

    fn eval_letstar(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        self.eval_let_letstar(rest, env, true)
    }

    fn eval_while(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let mut result = Object::symbol(sym!("#f"));
        let mut p = it(rest);
        let condition = p.next_e(&self.heap)?;
        let body = p.p;

        while self.eval(&condition, env)?.truthy() {
            result = self.eval_body(body, env)?;
        }
        Ok(result)
    }

    // exit
    // read-data-file
    // read-file
    // load-file
    // try-load-file

    // inspect
    // error
    // fmt
    // int->string
    // string-starts-with?
    // string-ends-with?
    // string-split
    // string-substr
    // get-environment-variable
    // make-string-hash-table,
    // hash-table-set!
    // hash-table-try-ref
    // current-method-type
    // current-function-param-length
    // current-function-name
    // current-method-name
    // current-method-type
    // current-method-type-error
    // current-method-friends
    //current-function-param
}

#[cfg(test)]
mod tests {

    use super::*;

    fn e(goos: &mut Goos, prog: &str) -> String {
        match goos.read_eval_print(prog.to_owned()) {
            Ok(x) => x,
            Err(x) => {
                eprintln!("{}", x);
                panic!();
            }
        }
    }

    fn g() -> Goos {
        Goos::new(PathBuf::new()).unwrap()
    }

    #[test]
    fn begin() {
        let mut g = g();
        assert_eq!(e(&mut g, "(begin 1 2)"), "2");
        assert_eq!(e(&mut g, "(begin)"), "()");
        assert_eq!(e(&mut g, "(begin 1 2 (define x 3))"), "3");
        assert_eq!(e(&mut g, "(begin 1 2 (define x 4) 5)"), "5");
        assert_eq!(e(&mut g, "x"), "4");
    }

    #[test]
    fn character_literals() {
        let mut g = g();
        assert_eq!(e(&mut g, r"(type-of #\A)"), "uinteger");
        assert_eq!(e(&mut g, r"(eq? #\A #x41)"), "#t");
        assert_eq!(e(&mut g, r"'(#\space #\tab #\return #\newline)"), "(32u 9u 13u 10u)");
        assert_eq!(e(&mut g, r#"'(#\) #\; #\( #\\ #\")"#), "(41u 59u 40u 92u 34u)");
        for invalid in [r"#\", r"#\unknown", r"#\é"] {
            assert!(g.read_eval_print(invalid.into()).is_err());
        }
    }

    #[test]
    fn read() {
        let mut g = g();
        assert_eq!(e(&mut g, "(define x (read \"1 12\"))"), "(1 12)");
        assert_eq!(e(&mut g, "x"), "(1 12)");
        assert_eq!(e(&mut g, "(read \"( 1 )\")"), "((1))");
        assert_eq!(e(&mut g, "x"), "(1 12)");
    }

    #[test]
    fn print() {
        let mut g = g();
        assert_eq!(e(&mut g, "(print 123)"), "()");
    }

    #[test]
    fn eq() {
        let mut g = g();
        // empty list
        assert_eq!(e(&mut g, "(eq? () ())"), "#t");
        assert_eq!(e(&mut g, "(equal? () ())"), "#t");
        assert_eq!(e(&mut g, "(eq? 1 ())"), "#f");
        assert_eq!(e(&mut g, "(equal? () 1)"), "#f");

        // string
        assert_eq!(e(&mut g, "(define x \"hi\") (define y x) (eq? x y)"), "#t");
        assert_eq!(e(&mut g, "(eq? \"asdf\" \"asdf\")"), "#f");
        assert_eq!(e(&mut g, "(eq? \"asdf1\" \"asdf\")"), "#f");
        assert_eq!(e(&mut g, "(equal? \"asdf\" \"asdf\")"), "#t");
        assert_eq!(e(&mut g, "(equal? \"asdf1\" \"asdf\")"), "#f");

        // integer
        assert_eq!(e(&mut g, "(eq? 123 0123)"), "#t");
        assert_eq!(e(&mut g, "(eq? 123 01234)"), "#f");
        assert_eq!(e(&mut g, "(equal? 123 0123)"), "#t");
        assert_eq!(e(&mut g, "(equal? 123 01234)"), "#f");

        // symbol
        assert_eq!(e(&mut g, "(eq? 'a 'b)"), "#f");
        assert_eq!(e(&mut g, "(eq? 'a 'a)"), "#t");
        assert_eq!(e(&mut g, "(equal? 'a 'b)"), "#f");
        assert_eq!(e(&mut g, "(equal? 'a 'a)"), "#t");

        assert_eq!(e(&mut g, "(eq? 1.23 01.23)"), "#t");
        assert_eq!(e(&mut g, "(eq? 1.23 01.234)"), "#f");
        assert_eq!(e(&mut g, "(equal? 1.23 01.23)"), "#t");
        assert_eq!(e(&mut g, "(equal? 1.23 01.234)"), "#f");

        // TODO: closure, builtin, env

        // pair
        assert_eq!(e(&mut g, "(eq? '(1 . 2) '(1. 2))"), "#f");
        assert_eq!(e(&mut g, "(define x '(1 2)) (define y x) (eq? y x)"), "#t");
        assert_eq!(e(&mut g, "(equal? '(1 . 2) '(1 . 2))"), "#t");
        assert_eq!(e(&mut g, "(equal? '(1 2) '(1 2 3))"), "#f");
        assert_eq!(e(&mut g, "(equal? '((1 3) 2) '((1 4) 2))"), "#f");
        assert_eq!(e(&mut g, "(equal? '((1 3) 2) '((1 3) 2))"), "#t");
    }

    #[test]
    fn add() {
        let mut g = g();
        assert_eq!(e(&mut g, "(+ 1)"), "1");
        assert_eq!(e(&mut g, "(+ 1.)"), "1.0");
        assert_eq!(e(&mut g, "(+ 1 2)"), "3");
        assert_eq!(e(&mut g, "(+ 1.1 2.2)"), "3.3");
        assert_eq!(e(&mut g, "(+ 1 1.1)"), "2");
        assert_eq!(e(&mut g, "(+ 1.1 1)"), "2.1");
        assert_eq!(e(&mut g, "(+ 1 1.4 1.4 1.4 1.4)"), "5");
    }

    #[test]
    fn mul() {
        let mut g = g();
        assert_eq!(e(&mut g, "(* 2)"), "2");
        assert_eq!(e(&mut g, "(* 2.)"), "2.0");
        assert_eq!(e(&mut g, "(* 3 2)"), "6");
        assert_eq!(e(&mut g, "(* 1.1 2.2)"), "2.42");
        assert_eq!(e(&mut g, "(* 1 1.1)"), "1");
        assert_eq!(e(&mut g, "(* 1.1 1)"), "1.1");
        assert_eq!(e(&mut g, "(* 3 1.4 1.4 1.4 1.4)"), "3");
    }

    #[test]
    fn sub() {
        let mut g = g();
        assert_eq!(e(&mut g, "(- 2)"), "-2");
        assert_eq!(e(&mut g, "(- -2)"), "2");
        assert_eq!(e(&mut g, "(- 2.)"), "-2.0");
        assert_eq!(e(&mut g, "(- 3 2)"), "1");
        assert_eq!(e(&mut g, "(- 1.1 2.2)"), "-1.1");
        assert_eq!(e(&mut g, "(- 1 1.1)"), "0");
        assert_eq!(e(&mut g, "(- 1.1 1)"), "0.1");
        assert_eq!(e(&mut g, "(- 3 1.4 1.4 1.4 1.4)"), "-1");
    }

    #[test]
    fn div() {
        let mut g = g();
        assert_eq!(e(&mut g, "(/ 2.)"), "0.5");
        assert_eq!(e(&mut g, "(/ 16 2)"), "8");
        assert_eq!(e(&mut g, "(/ 9. 2)"), "4.5");
        assert_eq!(e(&mut g, "(/ 3 2.)"), "1");
        assert_eq!(e(&mut g, "(/ 4. 2. 4.)"), "0.5");
    }

    #[test]
    fn num_eq() {
        let mut g = g();
        assert_eq!(e(&mut g, "(= 16 2)"), "#f");
        assert_eq!(e(&mut g, "(= 2 2)"), "#t");
        assert_eq!(e(&mut g, "(= 16.3 2.4)"), "#f");
        assert_eq!(e(&mut g, "(= 2.2 2.2)"), "#t");
        assert_eq!(e(&mut g, "(= 2.0 2)"), "#t");
        assert_eq!(e(&mut g, "(= 2 2.2)"), "#t");
        assert_eq!(e(&mut g, "(= 2.2 2)"), "#f");
        assert_eq!(e(&mut g, "(= 2 3.2)"), "#f");
    }

    #[test]
    fn lt() {
        let mut g = g();
        assert_eq!(e(&mut g, "(< 16 2)"), "#f");
        assert_eq!(e(&mut g, "(< 2 2)"), "#f");
        assert_eq!(e(&mut g, "(< 1 2)"), "#t");
        assert_eq!(e(&mut g, "(< 16.8 16.2)"), "#f");
        assert_eq!(e(&mut g, "(< 2.2 2.2)"), "#f");
        assert_eq!(e(&mut g, "(< 1.9 2.1)"), "#t");
        assert_eq!(e(&mut g, "(< 1.1 2)"), "#t");
        assert_eq!(e(&mut g, "(< 1 2.1)"), "#t");
        assert_eq!(e(&mut g, "(< 2.2 2)"), "#f");
        assert_eq!(e(&mut g, "(< 2 2.2)"), "#f");
    }

    #[test]
    fn le() {
        let mut g = g();
        assert_eq!(e(&mut g, "(<= 16 2)"), "#f");
        assert_eq!(e(&mut g, "(<= 2 2)"), "#t");
        assert_eq!(e(&mut g, "(<= 1 2)"), "#t");
        assert_eq!(e(&mut g, "(<= 16.8 16.2)"), "#f");
        assert_eq!(e(&mut g, "(<= 2.2 2.2)"), "#t");
        assert_eq!(e(&mut g, "(<= 1.9 2.1)"), "#t");
        assert_eq!(e(&mut g, "(<= 1.1 2)"), "#t");
        assert_eq!(e(&mut g, "(<= 1 2.1)"), "#t");
        assert_eq!(e(&mut g, "(<= 2.2 2)"), "#f");
        assert_eq!(e(&mut g, "(<= 2 2.2)"), "#t");
    }

    #[test]
    fn gt() {
        let mut g = g();
        assert_eq!(e(&mut g, "(> 16 2)"), "#t");
        assert_eq!(e(&mut g, "(> 2 2)"), "#f");
        assert_eq!(e(&mut g, "(> 1 2)"), "#f");
        assert_eq!(e(&mut g, "(> 16.8 16.2)"), "#t");
        assert_eq!(e(&mut g, "(> 2.2 2.2)"), "#f");
        assert_eq!(e(&mut g, "(> 1.9 2.1)"), "#f");
        assert_eq!(e(&mut g, "(> 1.1 2)"), "#f");
        assert_eq!(e(&mut g, "(> 1 2.1)"), "#f");
        assert_eq!(e(&mut g, "(> 2.2 2)"), "#t");
        assert_eq!(e(&mut g, "(> 2 2.2)"), "#f");
    }

    #[test]
    fn ge() {
        let mut g = g();
        assert_eq!(e(&mut g, "(>= 16 2)"), "#t");
        assert_eq!(e(&mut g, "(>= 2 2)"), "#t");
        assert_eq!(e(&mut g, "(>= 1 2)"), "#f");
        assert_eq!(e(&mut g, "(>= 16.8 16.2)"), "#t");
        assert_eq!(e(&mut g, "(>= 2.2 2.2)"), "#t");
        assert_eq!(e(&mut g, "(>= 1.9 2.1)"), "#f");
        assert_eq!(e(&mut g, "(>= 1.1 2)"), "#f");
        assert_eq!(e(&mut g, "(>= 1 2.1)"), "#f");
        assert_eq!(e(&mut g, "(>= 2.2 2)"), "#t");
        assert_eq!(e(&mut g, "(>= 2 2.2)"), "#t");
    }

    #[test]
    fn eval() {
        let mut g = g();
        assert_eq!(e(&mut g, "(eval '(+ 1 2))"), "3");
    }

    #[test]
    fn car_cdr() {
        let mut g = g();
        assert_eq!(e(&mut g, "(car '(1 2))"), "1");
        assert_eq!(e(&mut g, "(cdr '(1 2))"), "(2)");
    }

    #[test]
    fn cons_set_car_cdr() {
        let mut g = g();
        e(&mut g, "(define x (cons 1 2))");
        assert_eq!(e(&mut g, "(set-car! x (+ 1 3))"), "(4 . 2)");
        assert_eq!(e(&mut g, "x"), "(4 . 2)");
        assert_eq!(e(&mut g, "(set-cdr! x (+ 2 3))"), "(4 . 5)");
        assert_eq!(e(&mut g, "x"), "(4 . 5)");
    }

    #[test]
    fn gensym() {
        let mut g = g();
        assert_eq!(e(&mut g, "(gensym)"), "<GENSYM-0>");
        assert_eq!(e(&mut g, "(gensym)"), "<GENSYM-1>");
        assert_eq!(e(&mut g, "(eq? (gensym) (gensym))"), "#f");
        assert_eq!(e(&mut g, "(equal? (gensym) (gensym))"), "#f");
        e(&mut g, "(define x (gensym))");
        assert_eq!(e(&mut g, "(eq? x x)"), "#t");
        assert_eq!(e(&mut g, "(equal? x x)"), "#t");
    }

    #[test]
    fn null() {
        let mut g = g();
        assert_eq!(e(&mut g, "(null? '(1 2))"), "#f");
        assert_eq!(e(&mut g, "(null? '())"), "#t");
    }

    #[test]
    fn type_predicate() {
        let mut g = g();
        assert_eq!(e(&mut g, "(type? 'empty-list '())"), "#t");
        assert_eq!(e(&mut g, "(type? 'empty-list 1)"), "#f");

        assert_eq!(e(&mut g, "(type? 'sinteger 2)"), "#t");
        assert_eq!(e(&mut g, "(type? 'sinteger '())"), "#f");

        assert_eq!(e(&mut g, "(type? 'uinteger #x02)"), "#t");
        assert_eq!(e(&mut g, "(type? 'uinteger '())"), "#f");

        assert_eq!(e(&mut g, "(type? 'float 2.)"), "#t");
        assert_eq!(e(&mut g, "(type? 'float '())"), "#f");

        assert_eq!(e(&mut g, "(type? 'symbol 'a)"), "#t");
        assert_eq!(e(&mut g, "(type? 'symbol '())"), "#f");

        assert_eq!(e(&mut g, "(type? 'string \"test\")"), "#t");
        assert_eq!(e(&mut g, "(type? 'string '())"), "#f");

        assert_eq!(e(&mut g, "(type? 'pair '(1 . 2))"), "#t");
        assert_eq!(e(&mut g, "(type? 'pair '())"), "#f");

        // assert_eq!(e(&mut g, "(type? 'array '#(1 2))"), "#t");
        // assert_eq!(e(&mut g, "(type? 'array '())"), "#f");

        // assert_eq!(e(&mut g, "(type? 'lambda (lambda () 1))"), "#t");
        // assert_eq!(e(&mut g, "(type? 'lambda '())"), "#f");

        // assert_eq!(e(&mut g, "(type? 'macro (macro () 1))"), "#t");
        // assert_eq!(e(&mut g, "(type? 'macro '())"), "#f");

        assert_eq!(e(&mut g, "(type? 'env *global-env*)"), "#t");
        assert_eq!(e(&mut g, "(type? 'env '())"), "#f");
    }

    #[test]
    fn self_eval() {
        let mut g = g();
        assert_eq!(e(&mut g, "10"), "10");
    }

    #[test]
    fn lambda_keyword_args() {
        let mut g = g();
        e(&mut g, "(define test (lambda (a b &key c &key d) c))");
        assert_eq!(e(&mut g, "(test 1 2 :c 3 :d 4)"), "3");
        assert_eq!(e(&mut g, "(test 1 2 :d 3 :c 4)"), "4");

        e(&mut g, "(define test (lambda (a b &key c &key d) (+ b d)))");
        assert_eq!(e(&mut g, "(test 1 2 :c 3 :d 4)"), "6");
        assert_eq!(e(&mut g, "(test 1 2 :d 3 :c 4)"), "5");
        assert_eq!(e(&mut g, "(test 1 :d 3 2 :c 4)"), "5");
        assert_eq!(e(&mut g, "(test :d 3 1 2 :c 4)"), "5");
    }

    #[test]
    fn lambda_keyword_defaults() {
        let mut g = g();
        e(&mut g, "(define test (lambda (a b &key (c 3) &key d) c))");
        assert_eq!(e(&mut g, "(test 1 2 :c 7 :d 4)"), "7");
        assert_eq!(e(&mut g, "(test 1 2 :d 4)"), "3");
    }

    #[test]
    fn set() {
        let mut g = g();
        assert_eq!(
            e(
                &mut g,
                r#"
                (define *test-value*
                  (begin
                    (define x 10)
                    #|
                    asdfasdfasdfa
                    |#
                    (define y 20)
                    (set! x y)
                    x
                    ; y
                    ))
                "#
            ),
            "20"
        );
    }

    #[test]
    fn lambda1() {
        let mut g = g();
        assert_eq!(
            e(
                &mut g,
                r#"
                (define x 10)

                (define f (lambda (x) ((lambda () x))))

                (define *test-actual* (f 20))
                "#
            ),
            "20"
        );
    }

    #[test]
    fn lambda2() {
        let mut g = g();
        assert_eq!(
            e(
                &mut g,
                r#"
                (define make-returner (lambda (thing-to-return)
                                        (lambda () thing-to-return)))

                (define my-func (make-returner "beans"))
                (define fake-func (make-returner "cheese"))
                (fake-func)
                (define *test-actual* (fake-func))
                (set! *test-actual* (my-func))
                "#
            ),
            "\"beans\""
        );
    }

    #[test]
    fn cond() {
        let mut g = g();
        assert_eq!(
            e(
                &mut g,
                r#"
(define s1 (cond
         (#f a)
         ((+ 2 3) (+ 3 4))
         (#t 3333)
         (#t this-cannot-be-evaluated)
         )
  )


(define s2 (cond (2)))

(define s3 (cond (#f a)
                 (#t (define s4 10)
                     (+ 1 1)
             )
         )
  )

(define *test-actual* (+ s1 s2 s3 s4))
"#
            ),
            "21"
        );

        assert_eq!(
            e(
                &mut g,
                r#"
(define count-change
    (lambda (amount)
      (cc amount 5)
      )
  )

(define cc
    (lambda (amount kinds-of-coins)
      (cond
        ;; base case
        ((= amount 0) 1)
        ;; impossible
        ((or (< amount 0) (= kinds-of-coins 0)) 0)
        ;; otherwise
        (#t (+ (cc amount (- kinds-of-coins 1))
               (cc (- amount (first-denom kinds-of-coins)) kinds-of-coins)
               )
            )
        )
      )
  )


(define first-denom
    (lambda (kinds-of-coins)
      (cond
        ((= kinds-of-coins 1) 1)
        ((= kinds-of-coins 2) 5)
        ((= kinds-of-coins 3) 10)
        ((= kinds-of-coins 4) 25)
        ((= kinds-of-coins 5) 50)
        )
      )
  )

(define *test-actual* (count-change 100))
"#
            ),
            "292"
        );
    }

    #[test]
    fn lambda_with_rest() {
        let mut g = g();
        assert_eq!(
            e(
                &mut g,
                r#"
(define func (lambda (x &rest y) y))
(define x (func -123 2 3 1))

(define *test-actual* (+ (car x) (car (cdr x)) (car (cdr (cdr x)))))
"#
            ),
            "6"
        );
    }

    #[test]
    fn lambda_arguments() {
        let mut g = g();
        e(&mut g, "(define f (lambda (a b c) b))");
        assert_eq!(e(&mut g, "(f 1 2 3)"), "2");
    }

    #[test]
    fn lambda_redefinition() {
        let mut g = g();
        e(&mut g, "(define f (lambda () 1))");
        e(&mut g, "(define g (lambda () (f)))");
        assert_eq!(e(&mut g, "(g)"), "1");
        e(&mut g, "(set! f (lambda () 2))");
        assert_eq!(e(&mut g, "(g)"), "2");
    }

    #[test]
    fn lambda_scope() {
        let mut g = g();
        e(&mut g, "(define x 10)");
        e(&mut g, "(define f (lambda (x) x))");
        assert_eq!(e(&mut g, "(f 20)"), "20");
        assert_eq!(e(&mut g, "x"), "10");
        assert_eq!(e(&mut g, "((lambda (x) x) 30)"), "30");

        e(&mut g, "(define f2 (lambda (x y) (set! y x) y))");
        assert_eq!(e(&mut g, "(f2 11 12)"), "11");

        e(&mut g, "(define f3 (lambda (x) (set! x (+ 1 x)) x))");
        assert_eq!(e(&mut g, "(f3 14)"), "15");
        assert_eq!(e(&mut g, "x"), "10");

        e(&mut g, "(define x ((lambda (x) (set! x (+ x 1)) x) 16))");
        assert_eq!(e(&mut g, "x"), "17");

        e(&mut g, "(define add1 (lambda (x) (+ x 1)))");
        e(&mut g, "(define add3 (lambda (x) (+ 2 (add1 x))))");
        assert_eq!(e(&mut g, "(add3 (+ 1 2))"), "6");
    }

    #[test]
    fn let_basic() {
        let mut g = g();
        assert_eq!(e(&mut g, "(let ((x (+ 1 2)) (y (+ 3 4))) (+ x y))"), "10");

        e(&mut g, "(define var 2)");
        assert_eq!(e(&mut g, "(let ((f (lambda () var))) (set! var 1000) (f))"), "1000");
    }

    #[test]
    fn let_sequential() {
        let mut g = g();
        assert_eq!(e(&mut g, "(let* ((x (+ 1 2)) (y (+ x 5))) (+ x y))"), "11");

        e(&mut g, "(define x 0)");
        assert_eq!(e(&mut g, "(let ((x (+ 1 2)) (y x)) y)"), "0");
        assert_eq!(e(&mut g, "(let* ((x (+ 1 2)) (y x)) y)"), "3");
        assert_eq!(e(&mut g, "x"), "0");
    }
}
