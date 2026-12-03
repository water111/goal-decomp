# GOAL Decompilation

This project is to create a matching decompilation of GOAL code in the Jak and Daxter games.  The challenge is that the original compiler is not available, so this project has to build a matching compiler too.

The objective is to reproduce the object files containing code found in the games exactly, from with readable, documented source code, in the style of the original. This is mostly meant as a reference for how the games worked or an entertaining thing to read, not a base for a PC port.

## Compiler

The compiler is being written in Rust rather than the original Common Lisp. Despite this large difference, the compiler is otherwise trying to be faithful in implementation to the original when possible. This means trying to avoid code that seems "crazy", like a post-processing step to re-order things to get them to match. When possible, we prefer to write the original algorithm to produce things in the right order in the first place.

## Building the Compiler

Install Rust by following the directions [here](https://doc.rust-lang.org/cargo/getting-started/installation.html).

If you already have Rust installed, you may need to update it with `rustup update stable`.

Build the project by running `cargo build --release`. Run the unit tests with `cargo test`.

## `objdump`

This generates disassembly for a file and prints it to stdout. To build and run the binary with `cargo` on `object.o`:

```
cargo run --bin objdump -- object.o

```

This tool is intended as the main debugging tool for inspecting mismatches.

It also has a feature to test object file creation. If you run it with the `--rewrite` option, it will re-build all the link data and repack the object file, then compare for exact equality. For example:

```
cargo run --bin objdump -- object.o --rewrite
```

outputs:
```
[PASS] 112736 bytes
.segment top-level
.type-methods function, 9
  .type function
  daddiu sp, sp, -16
  ...
```

Currently, this passes on all Jak 1 objects I can find.