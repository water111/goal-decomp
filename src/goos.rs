use crate::intern::{SymbolTable, sym};
use crate::read::{FileId, FilePath, Reader, SpanRef};
use crate::scheme_object::{EnvId, Environment, Error, Heap, Object, PairId, Symbol, Value};
use std::path::PathBuf;

pub struct Goos {
    pub want_exit: bool,
    reader: Reader,
    pub heap: Heap,
    st: SymbolTable,
    repl_file: FileId,
    root_env: EnvId,
}

pub struct ListIterator {
    p: Object,
}

impl ListIterator {
    pub fn new(p: Object) -> Self {
        Self { p }
    }

    pub fn next(&mut self, heap: &Heap) -> Option<Result<Object, Error>> {
        match &self.p.value {
            Value::EmptyList => None,
            Value::Pair(p) => {
                let p = heap.pairs.get(*p);
                self.p = p.cdr.clone();
                Some(Ok(p.car.clone()))
            }
            _ => Some(Err(Error {
                err: "Unexpected improper list".to_string(),
                loc: self.p.span.clone(),
            })),
        }
    }

    pub fn next_e(&mut self, heap: &Heap) -> Result<Object, Error> {
        if let Some(next) = self.next(heap) {
            next
        } else {
            Err(Error {
                err: "Unexpected end of list".to_string(),
                loc: self.p.span.clone(),
            })
        }
    }

    pub fn next_eval(&mut self, goos: &mut Goos, env: EnvId) -> Option<Result<Object, Error>> {
        let next = self.next(&goos.heap)?;
        Some(next.and_then(|obj| goos.eval(&obj, env)))
    }

    pub fn next_eval_e(&mut self, goos: &mut Goos, env: EnvId) -> Result<Object, Error> {
        if let Some(next) = self.next_eval(goos, env) {
            next
        } else {
            Err(Error {
                err: "Unexpected end of list".to_string(),
                loc: self.p.span.clone(),
            })
        }
    }

    pub fn ended_e(&self) -> Result<(), Error> {
        if self.ended() {
            Ok(())
        } else {
            Err(Error {
                err: "expected end of list".to_string(),
                loc: self.p.span,
            })
        }
    }

    pub fn ended(&self) -> bool {
        matches!(self.p.value, Value::EmptyList)
    }

    pub fn collect_exact<const N: usize>(&mut self, heap: &Heap) -> Result<[Object; N], Error> {
        let mut items = [Object::empty_list(); N];
        for slot in &mut items {
            *slot = self.next_e(heap)?;
        }
        self.ended_e()?;
        Ok(items)
    }
}

fn it(obj: Object) -> ListIterator {
    ListIterator::new(obj)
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
        combine(acc, val).ok_or_else(|| Error {
            err: "arith error".to_owned(),
            loc: x.span,
        })
    })
}

fn negate_number(x: &Object) -> Result<Object, Error> {
    match x.value {
        Value::Float(x) => Ok(Object::make_float(-x, None)),
        Value::SInteger(x) => Ok(Object::make_sinteger(-x, None)),
        _ => Err(Error {
            err: "expected float or integer".to_owned(),
            loc: x.span,
        }),
    }
}

fn recip_number(x: &Object) -> Result<Object, Error> {
    match x.value {
        Value::Float(x) => Ok(Object::make_float(x.recip(), None)),
        _ => Err(Error {
            err: "expected float".to_owned(),
            loc: x.span,
        }),
    }
}

impl Goos {
    pub fn new(root_path: PathBuf) -> Self {
        let mut reader = Reader::new(root_path);
        let repl_file = reader.intern_file(&FilePath::Virtual("repl".to_owned()));
        let mut heap = Heap::new();
        let root_env = heap.envs.alloc_root(Environment::new(None));
        Self {
            want_exit: false,
            reader,
            heap,
            st: SymbolTable::new(),
            repl_file,
            root_env,
        }
    }

    pub fn read_eval_print(&mut self, input: String) -> Result<String, String> {
        let read_result = self.reader.update_file_contents(
            self.repl_file,
            input,
            &mut self.heap,
            &mut self.st,
        )?;

        let eval_result = self
            .eval_body(Object::empty_list(), read_result.code, self.root_env)
            .map_err(|e| format!("{}\n{}", e.err, self.reader.format_err_span(&e.loc)))?;

        let mut ret = String::new();
        eval_result.write(&self.heap, &self.st, &mut ret).unwrap();
        Ok(ret)
    }

    fn eval_pair(&mut self, pair: PairId, env: EnvId) -> Result<Object, Error> {
        let p = &self.heap.pairs.get(pair);
        if let Value::Symbol(Symbol::Interned(sid)) = p.car.value {
            match sid {
                sym!("define") => return self.eval_define(p.car, p.cdr, env),
                sym!("set!") => (),
                sym!("let") => (),
                sym!("let*") => (),
                sym!("lambda") => (),
                sym!("macro") => (),
                sym!("cond") => (),
                sym!("or") => (),
                sym!("and") => (),
                sym!("while") => (),
                sym!("quote") => return self.eval_quote(p.car, p.cdr, env),
                sym!("quasiquote") => (),

                // Non-special
                sym!("begin") => return self.eval_body(p.car, p.cdr, env),
                sym!("read") => return self.eval_read(p.car, p.cdr, env),
                sym!("print") => return self.eval_print(p.car, p.cdr, env),
                sym!("exit") => return self.eval_exit(p.car, p.cdr, env),
                sym!("eq?") => return self.eval_eq(p.car, p.cdr, env),
                sym!("equal?") => return self.eval_equal(p.car, p.cdr, env),
                sym!("+") => return self.eval_add(p.car, p.cdr, env),
                sym!("*") => return self.eval_mul(p.car, p.cdr, env),
                sym!("-") => return self.eval_sub(p.car, p.cdr, env),
                sym!("/") => return self.eval_div(p.car, p.cdr, env),
                _ => (),
            }
        }

        todo!();
    }

    fn env_lookup(&self, sym: &Symbol, mut env: EnvId) -> Option<Object> {
        loop {
            let e = self.heap.envs.get(env);
            if let Some(v) = e.bindings.get(sym) {
                return Some(v.clone());
            }

            if let Some(p) = e.parent {
                env = p;
            } else {
                return None;
            }
        }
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
                loc: loc.clone(),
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
            | Value::Env(_) => Ok(obj.clone()),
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

    fn eval_body(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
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
            .map_err(|e| Error {
                err: format!("Failed to read\n{} From", e),
                loc: obj.span,
            })
            .map(|x| x.code)
    }

    fn eval_print(&mut self, _: Object, rest: Object, env: EnvId) -> Result<Object, Error> {
        let x = it(rest).collect_exact::<1>(&self.heap)?;
        let x = self.eval(&x[0], env)?;
        println!("{}", x.to_string(&self.heap, &self.st));
        Ok(Object::empty_list())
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
            _ => Err(Error {
                err: "expected number".to_string(),
                loc: x.span,
            }),
        }
    }

    fn coerce_int(x: &Object) -> Result<i64, Error> {
        match x.value {
            Value::Float(x) => Ok(x as i64),
            Value::SInteger(x) => Ok(x),
            Value::UInteger(x) => Ok(x as i64),
            _ => Err(Error {
                err: "expected number".to_string(),
                loc: x.span,
            }),
        }
    }

    fn coerce_uint(x: &Object) -> Result<u64, Error> {
        match x.value {
            Value::Float(x) => Ok(x as u64),
            Value::SInteger(x) => Ok(x as u64),
            Value::UInteger(x) => Ok(x),
            _ => Err(Error {
                err: "expected number".to_string(),
                loc: x.span,
            }),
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
                return Err(Error {
                    err: "expected a number".to_owned(),
                    loc: first.span,
                });
            }
        };
        Ok(Object { value, span: None })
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

    // exit
    // read-data-file
    // read-file
    // load-file
    // try-load-file

    // print
    // inspect
    // gensym
    // eval
    // error
    // cons
    // car
    // cdr
    // set-car!
    // set-cdr!
    // eq?
    // null?
    // type?
    // =
    // <
    // >
    // <=
    // >=
    // ash
    // fmt
    // string-ref
    // string-length
    // int->string
    // string-append
    // string-starts-with?
    // string-ends-with?
    // string-split
    // string-substr
    // symbol->string
    // string->symbol
    // get-environment-variable
    // make-string-hash-table,
    // hash-table-set!
    // hash-table-try-ref
    // get-enum-vals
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
        Goos::new(PathBuf::new())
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
}
