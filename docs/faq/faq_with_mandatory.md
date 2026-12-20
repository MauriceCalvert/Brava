# FAQ 16 — Why is `with` mandatory for resources?

If a type satisfies `Releasable`, every value of it has exactly one
owner at every moment and is released exactly once. The owner of a
freshly acquired resource is a `with` binding; assigning a `Releasable`
value to a plain variable is a compile error. This is stricter than any
mainstream language except Rust. This FAQ explains why.


## What happens in other languages

### Java

`try-with-resources` (since Java 7) provides automatic cleanup for
`AutoCloseable` types. It is recommended but not required — a
programmer can still write `Connection c = open(...)` without a
`try-with-resources` block, and the compiler will not object. The
resource may leak if the programmer forgets to close it. FindBugs and
SpotBugs can detect some of these omissions, but not all.

### C#

`using` blocks serve the same purpose for `IDisposable` types. Like
Java, they are optional. C# 8 added `using` declarations
(`using var c = open(...)`) which dispose at the end of the enclosing
scope — a convenient improvement. The compiler still does not require
`using` for `IDisposable` values, though analysers can flag omissions.

### Python

`with` blocks work with context managers (`__enter__`/`__exit__`).
As in Java and C#, they are recommended but not required. A
programmer can write `f = open("data.txt")` without `with`, and the
file is closed when the object is collected — promptly under CPython's
reference counting, at an unspecified time in other implementations,
and possibly too late for file locks, database connections, or
hardware handles.

### Rust

Rust's `Drop` trait provides deterministic cleanup when a value goes
out of scope. No `with` block is needed — the compiler inserts the
cleanup call automatically based on ownership. This is RAII (Resource
Acquisition Is Initialization) from C++, made sound by the ownership
system. Every owned value is dropped exactly once; a leak requires an
explicit request such as `mem::forget`.

### Go

`defer` registers a cleanup function that runs when the enclosing
function returns. `defer f.Close()` is idiomatic. It is recommended
but not enforced — forgetting `defer` leaks the resource. The `go vet`
tool catches some omissions.


## What Brava does

```brava
# Correct: the with binding owns the File
with handle: File = open("data.txt")
    content: String = read(handle)
    process(content)
end with
# release(handle) called automatically

# Compile error: a plain local cannot own a Releasable
handle: File = open("data.txt")
```

The compiler tracks ownership of every `Releasable` value. The owners
are few: a `with` binding, a field of a `Releasable` class, an element
of a `Releasable` collection, the arguments of a started task, and a
value in transit (being returned, or passed directly to a constructor).
Passing an owner to an ordinary parameter is a borrow: the callee may
use it but not store, return or move it. A factory function may create
and return a `Releasable` value; the value is in transit until the
receiving call site gives it an owner.

Nested `with` blocks make release order explicit:

```brava
with left: Camera = open_camera("A")
    with right: Camera = open_camera("B")
        process(left, right)
    end with    # right released first
end with        # left released second
```


## Why Brava enforces this

### 1. Forgetting is the root cause of resource leaks

The difference between Java's `try-with-resources` and Brava's `with` is
not the mechanism — both provide automatic cleanup. The difference is
what happens when the programmer forgets. In Java, the resource leaks
silently at runtime. In Brava, the program does not compile.

This matters for resources with consequences beyond memory:
database connections have pool limits, file handles have OS limits,
hardware devices have exclusive access, and GPU contexts have finite
memory. A leaked database connection may exhaust the pool; a leaked
file lock may block other processes. These failures surface in
production, under load, and are difficult to diagnose.

### 2. Ownership is confined to resources, and lifetime is visible

Rust applies ownership to every value. Brava applies it to one
contract: `Releasable` is the only genuine state in sequential Brava,
since every other value is immutable and freely copyable. Confining
single ownership to that contract keeps the analysis small — a
per-path count of owners, much like definite-assignment checking —
with no lifetime annotations anywhere else in the language.

The `with` block adds what implicit drop leaves out: the release point
is written in the source. A `File` or `Connection` lives between `with`
and `end with`, and is released at every exit from that block —
normal completion, early `return`, or panic. Where control paths merge,
an owner must be in the same state on all of them (moved on every path
or on none), so each point in the program knows statically what a
`with` must release, with no run-time flags.

### 3. Groups cannot hold Releasable members

A group (public data, no operations) cannot contain a `Releasable`
member — groups have no `release` function. This is a compile error:

```brava
group CameraPair is
    left: DepthCamera       # compile error: Releasable in a group
    right: DepthCamera
end CameraPair
```

A class may hold `Releasable` members, but only if the class itself
satisfies `Releasable` and its `release` function releases every
member exactly once — verified by the compiler. The members are
acquired in nested `with` blocks and then moved into the class's
constructor. This ensures that no `Releasable` value can be buried
inside a data structure and forgotten.


## What changes in practice

### Every resource has a visible scope

The `with` block makes the resource's lifetime visible in the source
code. There is no question of "when does this connection close?" — it
closes at `end with`, unless it was moved to a new owner. This is the
same clarity that C#'s `using` provides, but mandatory rather than
optional.

### Release during panic

If a panic occurs inside a `with` block, the resource is still
released. If `release` itself panics while another panic is unwinding,
the release panic is suppressed and recorded in
`PanicInfo.suppressed` — the original panic continues, and all
remaining resources are still released.

### Acquisitions that can fail

An acquisition that can fail returns a `Result` (or an optional value),
and the `with` that receives it takes it apart with a failure arm. On
success the binding owns the resource; on failure nothing was acquired,
the body does not run, and the arm sees the error:

```brava
class Connection is Releasable
public
    function release(link: Connection) is ...
    ...
end Connection

function open_database(config: DbConfig) return Result(Connection, DbError) is
    ...
end open_database
```

The caller writes:

```brava
with link: Connection = open_database(config)
    use_connection(link)
when Err(failure)
    Io.print_line("cannot open database: " & failure.reason)
end with
```

The failure arm is required: without it, the binding's type
(`Connection`) would not match its initialiser
(`Result(Connection, DbError)`).


## Summary

| Language | Cleanup mechanism | Compiler-enforced? | What happens if forgotten? |
|----------|------------------|-------------------|--------------------------|
| Java | `try-with-resources` | no | runtime leak |
| C# | `using` | no | runtime leak |
| Python | `with` | no | closed when collected |
| Rust | `Drop` (RAII) | yes (ownership) | not possible without an explicit request |
| Go | `defer` | no | runtime leak |
| Brava | `with` / `Releasable` | yes (compile error) | not possible |

Rust and Brava both prevent resource leaks at compile time. Rust does it
through ownership of every value and automatic `Drop`; Brava does it
through ownership of `Releasable` values only, with the release point
written as a `with` block. Brava's approach is less automatic — you must
write the `with` block — but it keeps ownership out of the rest of the
language. For programmers coming from Java, C#, or Python, the
mandatory `with` is stricter than what they are used to, but it
eliminates an entire class of production bugs. The specification is
[§15.4](../spec/15_panic.md) and the reasoning is in
[rationale chapter 11](../rationale/11_error_handling.md).
