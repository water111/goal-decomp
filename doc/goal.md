# GOAL Language Manual

## Projects

A GOAL project tells the compiler how to compile a group of files. It is a list of files and their dependencies. This is a coarse graph at the file level.

## The Compiler

The compiler is an interactive, long-running program. It has an interactive prompt to control compilation but can also run from EMACS.

## Language Basics

Despite the LISP syntax, GOAL is not a traditional LISP. It is closer to C with LISP syntax and a bunch of extra features. There is no garbage collection or even dynamic allocation.

## Type System

## Form Reference

## GOOS Macro System

GOAL macros are written in an interpreted Scheme language called GOOS. When the compiler encounters a register macro, it runs the GOOS interpreter to expand the macro and produce GOAL code.

Like GOAL functions, the compiler tracks where GOOS macros are defined and used to determine which files to rebuild during incremental builds. Modifying the macro definition will invalidate files that depend on it.

The majority of GOOS macros work through simple form replacements and are pure functions of the input. Scheme has a convenient syntax for this.

However, more advanced use of GOOS may involve more logic in GOOS. It is possible to define GOOS functions, global variables, and even macros. Unlike GOAL, there is no dependency tracking of the GOOS interpreter state, so it's up to the programmer to make sure that their use of GOOS is compatible with incremental builds. This is most commonly problematic with GOOS global variables, which can leak state from previous compilation runs.

## GOOS Language Basics

GOOS supports the following data types:
- The empty list, written `()`.
- Signed integer, written like `1234`.
- Unsigned integer, written with hexadecimal `#xbeef` or binary `#b101`.
- A symbol, written like `asdf`.
- A float, always containing a decimal, like `12.34`, `12.` or `1e6`.
- A string, written like `"string"`.
- A pair, written like `(a . b)` for a pair of `a` and `b`. More commonly, the list notation like `(a b c)` is used, which represents a linked list `(a . (b . (c . ())))`
- A closure, representing the body of a macro or function and captured environment.
- A builtin, representing a built-in operation like `+`.
- An environment, representing lexical bindings and a parent environment.

At startup, GOOS loads the standard library `scommon.gs`. The text of the standard library is included in the GOOS/GOAL binaries, so you need to recompile the compiler after changing `scommon.gs`.

### `define`
```
(define place value)
```

### `set!`
```
(set! place value)
```

### `let` and `let*`
```
(let ((place value)...) &rest body)
```

### `lambda` and `macro`
```
(lambda (args) &rest)
```

### `cond`
```
(cond ((condition &rest body)...))
```

### `or`, `and`
```
(or x...)
```

### `while`
```
(while condition &rest body)
```

### `quote`
```
'x
```

### `quasiquote`
```
`x
```

### `begin`
### `read`
### `print`
### `exit`
### `eq?`
### `equal?`
### `+`
### `*`
### `-`
### `/`
### `=`, `<`, `>`, `<=`, `>=`
### `eval`
### `car`, `cdr`
### `set-car!`, `set-cdr!`
### `cons`
### `gensym`
### `null?`
### `type?`
### `type-of`
