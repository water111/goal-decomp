# GOAL Language Manual

## Projects

The project file specifies the list of files, libraries, and packages in a project and their dependencies. These dependencies are enforced by the compiler. An error is generated if you try to use something in a file you don't depend on.

There are two types of nodes in the project graph:
- Source file. These are represented by a string, with no extension or folder. For example `"math"` refers to `math.gc`.
- Library. A collection of files and libraries.

Libraries can be either `package` or `library`. They mostly work the same way, except when generating packages. When building a package, the compiler will recursively include libraries, but not packages.

Consider a project with three packages: `kernel`, `engine`, and `level`. The engine depends on the kernel, and the level depends on both the engine and the kernel. We want to be able to unload one leve and load another while keeping the engine and kernel loaded.  If all three were plain libraries, the engine package would contain kernel files and the level package would contain kernel files too, leading to kernel being loaded multiple times.

To solve this, we can mark kernel and engine as packages, so the compiler excludes their files from the level package, but still knows they are dependencies for compiling.

Generally, you should produce packages from `package` targets. When targets exist as both packages and libraries, the package variant has a `p` suffix.

At first, this seems like it can be restrictive. To get packaging correct, you'll have to make all level code depend on the entire `engine` package. Does this mean that all level code has to be rebuilt on any engine change? No. There's a more detailed dependency graph maintained internally by the compiler for incremental builds which will rebuild the minimal number of level files. The project graph only decides initial compilation order (before the detailed graph is built), packaging, and runtime loading order. Runtime loading order and compilation order are the same.

The syntax of a dependency is either:
- `"filename"`
- `("filename" &rest deps)`
- `library-or-package-name`

Declaring a package is `(package name &rest deps)` and library is `(library name &rest deps)`.
The first time a file appears, it should have its dependencies listed.

Example

```
(package kernel
  "gcommon" ;; depends on nothing
  ("gkernel-h" "gcommon") ;; gkernel-h depends on gcommon
  ("gkernel" "gkernel-h") ;; gkernel depends on gkernel-h and therefore gcommon
  )

;; produces KERNEL.CGO
```
Note that you can define things inline:
```
(package engine
  "types-h"

  ;; the math library
  (library math
    ("math" "types-h")
    ("vector-h" "math")
    ("matrix-h" "vector-h")
    ("vector" "vector-h")
    ("matrix" "matrix-h" "vector"))
    
  (library foo
    ("bar" math)))
```


## The Compiler

The compiler is an interactive, long-running program. It has an interactive prompt to control compilation but can also run from EMACS.

## Compiler Forms

There are some expressions that can be entered at the compiler REPL to control the compiler.

### `(m target...)`
Make a target. The target can be either a file, specified as a string of the filename with no extension or folder. For example `(m "gcommon")` will make `kernel/gcommon.gc`.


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
