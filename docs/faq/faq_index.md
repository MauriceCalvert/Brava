# Brava FAQ — What experienced programmers find surprising

These FAQs are for programmers coming to Brava from other languages. Each
addresses a design choice that will feel unfamiliar, explains the
rationale, compares with two or three other languages, and shows what
the Brava code looks like in practice.

## Construction and types

| FAQ | Topic | Key comparison |
|-----|-------|---------------|
| [faq_no_new](faq_no_new.md) | Why is there no `new` operator? | C++, Java, Go |
| [faq_no_null](faq_no_null.md) | Why can't ordinary types be null? | Kotlin, Rust, C# |
| [faq_no_bare_assign](faq_no_bare_assign.md) | Why can't I assign without declaring? | Python, Go, Rust |
| [faq_no_type_inference](faq_no_type_inference.md) | Why must every function and variable declare its type? | Rust, Kotlin, Go |
| [faq_no_float_eq](faq_no_float_eq.md) | Why can't I use `==` on floating-point types? | C, Rust, C# |
| [faq_no_tuples](faq_no_tuples.md) | Why are there no tuples? | Python, Rust, Go |
| [faq_values](faq_values.md) | Why does everything return a new value instead of modifying in place? | Java, Rust, Haskell |
| [faq_inclusive_ranges](faq_inclusive_ranges.md) | Why are ranges inclusive at both ends? | Rust, Python, Ada |

## Functions and control flow

| FAQ | Topic | Key comparison |
|-----|-------|---------------|
| [faq_no_lambdas](faq_no_lambdas.md) | Why are there no lambdas or anonymous functions? | C#/Kotlin, Rust, Python |
| [faq_no_this](faq_no_this.md) | Why no `this` or `self`? | Java, Python, Go |
| [faq_no_exceptions](faq_no_exceptions.md) | Why no exceptions? | Java, Rust, Go |
| [faq_no_cstyle_for](faq_no_cstyle_for.md) | Why no C-style `for` loop? | C, Python, Rust |
| [faq_no_inheritance](faq_no_inheritance.md) | Why is there no inheritance? | Java, Go, Rust |
| [faq_no_plusplus](faq_no_plusplus.md) | Why no `++` and `--`? | C, Go, Python |

## Syntax and conventions

| FAQ | Topic | Key comparison |
|-----|-------|---------------|
| [faq_no_braces](faq_no_braces.md) | Why `is` … `end` instead of braces? | C-family, Python, Ada |
| [faq_operators](faq_operators.md) | Why `=` for binding, `==` for equality and `<>` for inequality? | C-family, Ada, Python |
| [faq_naming_enforced](faq_naming_enforced.md) | Why does the compiler enforce naming conventions? | Go, Rust, Java |
| [faq_no_escapes](faq_no_escapes.md) | Why are there no escape sequences in strings? | C-family, Ada, Python |

## State and resources

| FAQ | Topic | Key comparison |
|-----|-------|---------------|
| [faq_mutable_optin](faq_mutable_optin.md) | Why does `append` return a new collection? | Java, Clojure, Rust |
| [faq_with_mandatory](faq_with_mandatory.md) | Why is `with` mandatory for resources? | Java, Rust, C# |
| [faq_no_globals](faq_no_globals.md) | Why is there no global mutable state? | Java, Go, Rust |

## Concurrency and data

| FAQ | Topic | Key comparison |
|-----|-------|---------------|
| [faq_no_async](faq_no_async.md) | Why no async/await? | JavaScript, C#, Go |
| [faq_no_bitwise](faq_no_bitwise.md) | Why are bitwise operations functions, not operators? | C, Rust, Java |


## Libraries and text processing

| FAQ | Topic | Key comparison |
|-----|-------|---------------|
| [faq_no_regex](faq_no_regex.md) | Why are there no regular expressions? | Python, JavaScript, Rust |
