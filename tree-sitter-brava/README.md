# Brava language tools

Two components for editing `.brava` files. Commands below are run from the
repository root unless stated otherwise.

## 1. VS Code Extension (immediate — no build step)

```
vscode-brava\
  package.json
  language-configuration.json
  syntaxes\brava.tmLanguage.json
```

### Install

Option A — symlink into VS Code extensions:
```
mklink /D "%USERPROFILE%\.vscode\extensions\brava-language" "%CD%\vscode-brava"
```

Option B — copy the folder:
```
xcopy /E /I "vscode-brava" "%USERPROFILE%\.vscode\extensions\brava-language"
```

Restart VS Code.  Any `.brava` file gets syntax highlighting, comment toggling
(`Ctrl+/`), bracket matching, and code folding on `end` blocks.


## 2. Tree-sitter Grammar (proper parsing)

```
tree-sitter-brava\
  grammar.js         -- formal grammar
  package.json
  queries\highlights.scm
```

### Build (requires Node.js + tree-sitter CLI)

```
cd tree-sitter-brava
npm install
npx tree-sitter generate
npx tree-sitter parse ..\examples\forex\forex.brava
```

### Use with Neovim / Helix

Both editors have native tree-sitter support.  Point them at the generated
parser and the `queries/highlights.scm` file.

### Use with VS Code (via vscode-anycode or similar)

The VS Code tree-sitter ecosystem is still maturing.  For now the TextMate
grammar in `vscode-brava` gives you good highlighting.  When VS Code's
tree-sitter support stabilises, swap in the generated parser.


## Grammar coverage

The tree-sitter grammar follows [`brava.ebnf`](brava.ebnf) (the authoritative grammar)
and accepts the forms the Go parser in `llvm_compiler/parse/` accepts:

- Top-level: package (zones, `provides`), gateway, class (constructors),
  group (invariants), contract, type, unit, scale, layout, use, named numbers
- Functions: definition, signature, `is external` / `intrinsic` / `separate` /
  `exported`, parameters (`mutable`, `name: type T`), require/ensure, panics,
  yield functions, operator overloads, callbacks
- Types: range, subtype, delta, digits, enumeration and variant list, code
  enumeration, `except`, union of existing types, the `unit` / `scale` measure
  clause, parameterised, reference, function types with effects, type
  parameters with a contract and a unit
- Statements: if/elsif/else, case/when, while and for (step, invariants),
  exit when, next when, return, yield, yield from, panic, assert, try/when
  panic, with (failure arm), select/timeout, respond, destructuring,
  compound assignment
- Expressions: all operators with their precedence (`and`/`or`/`xor`/`implies`
  on one tier), `x to U` unit conversion, `all`/`some` quantifiers, calls,
  constructors, named / keyed / `mutable` / `from` arguments, member access,
  indexing, ranges, attributes, safe navigation, existence check, format
  strings with interpolation
- Literals: integers (decimal, hex, binary, octal), reals (with _ separators
  and exponents), strings, format strings (f"..."), triple-quoted strings,
  TRUE/FALSE/NONE
- Naming: lowercase (variable/function), UPPERCASE (constant), MixedCase
  (type, unit), a single capital (type parameter)

## Generating and testing on Windows

`src/` (`parser.c`, `grammar.json`, `node-types.json`) is generated and checked
in: run `tree-sitter generate` after every change to `grammar.js`, then
`tree-sitter test`. The CLI is `tree-sitter-cli` 0.22 from npm (install it
outside the repository: `npm install --no-save tree-sitter-cli@0.22`).
`generate` needs no C compiler; `test` does. The `cc` crate looks for MSVC, so
point `CC` at a wrapper that runs `clang` with the MinGW headers, the target
flags last so that they win over the CLI's own:

```
@echo off
clang %* --target=x86_64-w64-mingw32 --sysroot=C:/ProgramData/mingw64/mingw64
```

The CLI also rewrites `bindings/rust/build.rs` with a Windows flag; discard
that change.
