# FAQ 13 — Why no exceptions?

Brava has no `throw`, no `catch`, no exception hierarchy. Instead it has
`Result(T, E)` for expected failures and typed `panic` for everything
else. Panics that signal a bug must be proven absent before the program
compiles; the panics that remain are resource failures and explicit
panics, which `try` can recover from. If you come from Java, C#, Python,
or C++, this is a significant shift in how you think about error
handling. This FAQ explains the design.


## What happens in other languages

### Java

Exceptions are the primary error mechanism. Checked exceptions (declared
in `throws` clauses) force the caller to handle or propagate them.
Unchecked exceptions (`RuntimeException` and its subclasses) propagate
silently. Java's checked exceptions were a pioneering idea — they made
error handling part of the type system. In practice, the `throws`
clauses can become verbose as libraries evolve, and many teams use
unchecked exceptions exclusively. Both approaches have active
proponents.

### C#

C# uses unchecked exceptions only. Any method can throw anything, and
the caller has no compile-time indication of what might be thrown. The
simplicity is appreciated — no `throws` clause noise — but the trade-off
is that error handling relies on documentation and convention rather
than compiler enforcement.

### Python

Exceptions are pervasive and idiomatic. "It's easier to ask forgiveness
than permission" (EAFP) is a core Python philosophy. `try`/`except`
is used for control flow in ways that would be unusual in Java or C#.
This works well in Python's dynamic, interactive context.

### Rust

Rust has no exceptions. Recoverable errors use `Result<T, E>`, and the
`?` operator provides concise propagation. Unrecoverable errors use
`panic!`, which unwinds the stack or aborts. This two-tier model has
been widely praised for making error handling explicit without excessive
ceremony.

### Go

Go uses multiple return values (`value, err`) for expected errors and
`panic`/`recover` for bugs. The `if err != nil` pattern is verbose but
explicit. Go's approach has been both praised for its clarity and
criticised for its repetitiveness.


## What Brava does

### Three tiers of outcome

1. **Success** — return a value.
2. **Expected failure** — return `Result(T, E)`.
3. **Bug / impossible state** — `panic` with a typed value.

### Result for expected failures

```brava
function load_config(path: String) return Result(Config, FileError) is
    text: Result(String, FileError) = read_text(path)
    case text is
        when Ok
            return parse_config(text.value)
        when Err
            return Result.Err(error = text.error)
    end case
end load_config

# Caller:
loaded: Result(Config, FileError) = load_config("settings.json")
case loaded is
    when Ok
        start(loaded.value)
    when Err
        log(f"config error: {loaded.error.reason}")
        use_defaults()
end case
```

There is no propagation operator: each call site says what happens to
the error, in a `case` the compiler checks for exhaustiveness.

### Bugs are proven absent

```brava
function process(items: List(Item)) return Summary
    require count(items) > 0
is
    first_item: Item = items[1]     # in range: proven from the require
    ...
end process
```

Every caller of `process` must show that its list is not empty, and
inside the body the compiler uses that fact to prove the index valid.

A violated `assert`, an out-of-range index, a division by zero and a
value outside its range type are **logic panics**. The compiler must
prove every logic panic site unreachable, or it rejects the program with
`E_UNPROVEN`. An accepted program therefore never raises one, and no
handler ever sees one.

### Recovery with `try`/`when panic`

What can still happen at run time is a **resource panic** (memory or
stack exhausted, a channel whose other end is gone, a cancelled task)
or a user payload raised by an explicit `panic`:

```brava
try
    report = build_report("data.txt")
when panic(e, info: PanicInfo)
    case e is
        when FileError
            log(f"file error: {e.path}")
        when others
            log(f"unexpected: {info.source}:{info.line}")
    end case
end try
```

The compiler infers the union of all catchable panic types reachable
from the call graph inside the `try` block. The handler's `case` must
name every member or end with `when others`, and `when others` matches
failures only, never bugs. A handler passes a panic on unchanged with
`panic e`.


## Why Brava chose this model

### 1. Expected failures and bugs are different

A file not found on disk is a normal outcome — the user may have
mistyped the path. An index computed from programme logic being out of
range is a bug. Treating both with the same mechanism (exceptions)
encourages broad `catch` blocks that silently swallow bugs alongside
expected conditions.

Rust drew this distinction with `Result` vs `panic!`, and it has
proven effective. Brava follows the same principle: `Result` for expected
failures, `panic` for bugs.

### 2. Bugs are fixed, not caught

A `catch` block cannot repair a bug; it can only hide it. Brava moves
the logic panics to compile time: an out-of-range index or a failed
assertion is a proof obligation, discharged by the compiler or reported
as an error. What remains for `try` is the set of failures a correct
program can still meet.

### 3. The compiler infers panic types

Java's checked exceptions require manual `throws` declarations that
cascade through every caller. Brava's `try` block asks the compiler to
trace the call graph and compute the union of panic types automatically.
The programmer never writes a `throws` clause; the compiler provides
the information when it is needed (inside a `when panic` handler).

### 4. `Result` makes error handling visible in types

A function returning `Result(Config, FileError)` declares in its
signature that it can fail, and tells the caller what kind of failure to
expect. The caller must handle both cases — the compiler enforces
exhaustive `case` dispatch. This is the same benefit Java's checked
exceptions aimed for, without the cascade of `throws` clauses.

### 5. Resource cleanup is separate

Brava separates error recovery (`try`/`when panic`) from resource cleanup
(`with`/`Releasable`). In Java and C#, `try`/`catch`/`finally`
conflates both concerns. Brava's `with` block guarantees resource release
whether the block exits normally or by panic, without mixing cleanup
logic with error handling logic.


## The rule of thumb

**If untrusted input can trigger it, use `Result`.** Data from files,
networks, users, or external systems can be malformed, missing, or
unexpected. These are expected conditions, not bugs.

**If it indicates a program defect, prove it cannot happen.** An
assertion violation, an impossible index, a violated invariant — these
never occur in correct code, and the compiler must show that they do
not. Where a proof needs a fact the code does not yet establish, add the
check (an `if`, a `require` on the function) rather than a handler.

Operations with a precondition have companions that report failure as a
value, for use with untrusted data:

| Precondition proven | Failure as a value |
|--------------|-----------------|
| `items[i]` | `get(items, i)` returns `@T` |
| `parse(Day, s)` | `try_parse(Day, s)` returns `Result` |


## Summary

| Aspect | Java | C# | Rust | Go | Brava |
|--------|------|-----|------|-----|-----|
| Expected errors | checked exceptions | exceptions | `Result<T,E>` | `(val, err)` | `Result(T, E)` |
| Bugs | unchecked exceptions | exceptions | `panic!` | `panic` | proven absent at compile time |
| Run-time failures | exceptions | exceptions | `panic!` | `panic` | typed `panic`, caught by `try` |
| Compiler tracking | `throws` clause | none | `Result` in type | none | inferred panic union |
| Resource cleanup | `finally` | `finally`/`using` | `Drop` | `defer` | `with`/`Releasable` |

Brava's error model is closest to Rust's: `Result` for expected failures
and typed panic for the rest. The differences are that the panics which
signal bugs must be proven absent before the program compiles, and that
Brava's `try`/`when panic` block infers the union of the remaining
panics from the call graph rather than requiring the programmer to name
it.
