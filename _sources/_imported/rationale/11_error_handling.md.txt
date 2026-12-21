# 11. Error handling

Brava's error system is three tiers, not one. Successful outcomes
return the value; expected failures return `Result(T, E)`; invariant
violations panic and are caught by `try`/`when panic`. Resources are
handled through a separate mechanism: `Releasable` values with `with`
blocks and loan semantics. This chapter covers the three tiers, the
typed-panic contract, the `with`/release discipline, and the decisions
that distinguish each category.


## 1. Three tiers, each for one kind of outcome

**The problem.** Every language faces the same dilemma: some failures
are expected (parse failed, file not found, validation rejected), some
are unexpected (null dereference, arithmetic overflow, out-of-range
index), and some are not really failures at all (the operation
succeeded, return the value). Collapsing these into one mechanism
produces the "exceptions for control flow" anti-pattern (Java, C#,
Python), the "errno" hell (C), or the "every function returns a tuple"
noise (Go).

**The chosen solution.** Three distinct tiers, each for one kind of
outcome:

| Tier | Outcome | Mechanism |
|---|---|---|
| 1 | Success | Direct return value |
| 2 | Expected failure | `Result(T, E)` |
| 3 | Invariant violation | Panic, caught by `try`/`when panic` |

```brava
# Tier 1: Success. Nothing special.
function distance(a: Point, b: Point) return Coordinate
    require none
    ensure  none

# Tier 2: Expected failure. Result in the signature.
function parse_iso_date(s: String) return Result(Date, ParseError)
    require none
    ensure  none
function find_customer(db: Database,
                       email: String) return Result(Customer, DbError)
    require none
    ensure  none
function open(path: String) return Result(File, IoError)
    require none
    ensure  none

# Tier 3: Invariant violation. Implicit.
function item(items: List(T), index: Position(items)) return T  # index in 1..count(items) by its type
    require none
    ensure  none
```

**Why three tiers.** Each tier answers a different question the
programmer already has:

- **Success vs failure?** Tier 1 (success) vs 2/3 (failure). The return
  type says which.
- **Recoverable?** Tier 2 (yes, `Result`) vs Tier 3 (no, panic). The
  `Result` type marks recoverability.
- **My bug or theirs?** Tier 2 (environment failure — the user typed
  garbage, the file is gone) vs Tier 3 (programmer error — the index
  was wrong, the invariant was broken). The tier of the failure
  signals responsibility.

Collapsing tiers loses this information. Java's checked exceptions
forced Tier 3 (NullPointerException) through the same mechanism as
Tier 2 (IOException), producing `throws Exception` signatures that
communicate nothing. Go's `if err != nil` noise makes Tier 2 work but
cannot express Tier 3 at all, leading to `panic` / `recover` as an
uncodified afterthought.

Three tiers let each mechanism be optimal for its own job.


## 2. Tier 1: successful return

The normal case. The function's signature states the return type; the
body produces it; the caller uses it. No error mechanism active.

```brava
gap: Coordinate = distance(origin, target)
total: Currency = sum(prices)
formatted: String = format(f"{name} — {age}")
```

Most functions in typical Brava code live here. The language designs
the rest of the error system so that the common case pays no cost in
noise or machinery.


## 3. Tier 2: Result(T, E)

**The problem.** Expected failures are part of the function's
contract: a parse function fails on malformed input, a database lookup
fails when the key is not present, an HTTP call fails on network
error. The caller needs to know the function can fail, needs a
structured way to handle the failure, and needs the error payload to
carry information (not just "failed").

**The chosen solution.** `Result(T, E)` is a parameterised union with
two variants, `Ok(value: T)` and `Err(error: E)`:

```brava
type Result(T, E) is (Ok(value: T), Err(error: E))
```

Callers dispatch via `case`:

```brava
case parse_iso_date(input) is
    when Ok
        schedule(result.value)
    when Err
        log(f"bad date: {result.error.reason}")
        reject(InvalidInput)
end case
```

The compiler requires both arms. An `Err` arm that accesses
`result.value` — or an `Ok` arm that accesses `result.error` — is a
compile error. The two variants are structurally disjoint.

**Why Result, not exceptions.** Results in signatures. Every function
that can fail recoverably lists the failure in its return type. A
reader scanning a signature sees immediately whether the function can
fail. A reviewer checks error-path handling by looking at `case`
dispatches, not by tracing exception flow through many call frames.
Refactorings that change the failure contract (adding a new error
case, removing one) break compilation at every caller, forcing
explicit reconsideration.

Error chaining: the `Error` type parameter carries arbitrary data. A parse
error might be:

```brava
group ParseError is
    reason: String
    line: LineNumber
    column: ColumnNumber
    source: @ParseError     # chained: the underlying cause, if any
end ParseError
```

The optional `source` field links errors back through parse-transform-
validate pipelines, producing structured cause chains that are
inspectable, serialisable, and testable.


## 4. Tier 3: panic

**The problem.** Invariant violations — out-of-range array access, nil
dereference, integer overflow, division by zero — are bugs, not
conditions. A correctly-written program never hits them; a program
that does is broken. The mechanism that handles them needs to stop the
broken computation, deliver a diagnostic, and allow recovery at a
coarse-grained boundary (task restart, request retry, user-visible
error).

**The chosen solution.** `panic expression` terminates the current
computation, unwinding back to the nearest `try` block or the task
boundary. The payload can be any value; it is delivered to the
catching `when panic` handler for inspection.

```brava
group EmptyListError is Formattable
    reason: String
end EmptyListError

function average(xs: List(Currency)) return Currency
    require none
    ensure  none
is
    if count(xs) == 0
        panic EmptyListError(reason = "average of empty list")
    end if
    return sum(xs) / Currency(count(xs))
end average
```

Catching:

```brava
try
    report: Report = generate(data)
    publish(report)
when panic(e, info: PanicInfo)
    case e is
        when EmptyListError
            log(f"empty: {e.reason}")
            publish_fallback()
        when AllocationFailure
            alert(f"out of memory at {info.source}:{info.line}")
            shutdown()
        when others
            log(f"unexpected panic {info.source}:{info.line}")
            emergency_halt()
    end case
end try
```

The handler binds the typed payload; the compiler traces every
function called inside the block, collects every catchable panic type
(resource panics and user payloads — logic panics are proven absent,
§8), and infers the union that `e` carries, so the `case e is` dispatch is
checked for exhaustiveness like any other case (§15.3). `info` is an
optional second parameter of type `PanicInfo` carrying source
function, line number, stack trace, and the panics suppressed during
unwind.

**Process exit code.** An unrecovered panic terminates the host
process with exit code **134** on every supported platform. The value
is the POSIX shell convention `128 + SIGABRT` (SIGABRT = 6), which is
already the de facto exit code for "the program aborted on purpose"
across the Unix world: C `abort()`, Go uncaught `panic()`, Rust
`panic!` with the abort strategy, AddressSanitizer, glibc heap-
corruption aborts, all return 134. CI systems and shell scripts that
recognise 134 therefore work without configuration. Windows has no
signal-to-exit-code convention of its own, so Brava reuses 134 there
unchanged for cross-platform uniformity rather than inventing a
Windows-specific value. Picking the same number everywhere keeps
"this build aborted" a single test in every harness.


## 5. Any formattable value is a valid panic payload

**The problem.** A marker contract `Panicable` on panic payloads was
considered. The rationale was type-discipline: panic payloads are
exceptional, so their types deserve a marker. In practice this requires
every library that might panic with a structured error to declare
`derives Panicable` on every error group — a ceremonial marker with no
semantic content.

**The chosen solution.** Any `Formattable` value is a valid panic
payload, except a `Releasable` one (a payload is not an owner, §15.4.1;
R-15-PANIC-5). No marker contract is required: `Formattable` is not a
marker but the ordinary contract that gives a value its text, which
strings, numbers and enumerations already have and a group declares
with `is Formattable` (R-15-PANIC-6).

```brava
panic "out of bounds"                               # a string
panic 42                                            # a number
panic ParseError(reason = "bad token",
                  line = 17, column = 8)            # a group
panic InvalidInput                                 # an enum variant
```

The handler dispatches on the payload's type directly:

```brava
try
    ...
when panic(e)
    case e is
        when String
            log(f"string panic: {e}")
        when ParseError
            log(f"parse error at {e.line}:{e.column}: {e.reason}")
        when InvalidInput
            log("invalid input")
    end case
end try
```

**Why `Formattable`.** An unrecovered panic is delivered to sinks as an
immutable record. Its payload used to be typed `Any` — the only dynamic
type in a language with no reflection, with nothing defining its use.
The record now carries the payload's type name and its image, rendered
at the panic site, exactly as catalogue panics already rendered
offending values (R-15-CAT-3). Typed access stays where it belongs, in
`try` handlers. The superseded "any value" position is in
[chapter 15](15_what_was_rejected.md) §9.14.

**Why no marker.** The dispatch mechanism pattern-matches on the payload's type
directly. The type itself carries the meaning — a `ParseError` group
is for parse errors; reaching `panic` is the delivery — so the
dispatch needs no shared contract above it. The compiler checks
exhaustiveness and type disjointness at the dispatch site.


## 6. when others in try catches failures, never bugs

**The problem.** `when others` in a `case` on an enum or closed union
is a compile error (§7 of Chapter 07). The reasoning: a closed union
is structurally complete, so a catch-all is a bug waiting to happen
when a new variant is added. `try`/`when panic` is different: panic
payloads are an open set, and the inferred union changes whenever a
callee gains a new panic site, so a handler written before its callees
stabilise still needs a tail.

**The chosen solution.** `when others` is permitted in the handler's
`case e is` dispatch (R-15-TRY-4), but it catches *failures* only —
resource-class panics and user payloads. Bugs (logic-class panics:
`AssertError`, violated `require`/`ensure`, out-of-range bindings)
are never caught; they are proof obligations (§8) and never reach a
`try`.

```brava
try
    ...
when panic(e, info: PanicInfo)
    case e is
        when ParseError
            handle_parse(e)
        when DbError
            handle_db(e)
        when others
            # catches the remaining failures: AllocationFailure,
            # ChannelClosed, other user payloads, ...
            log(f"unhandled failure at {info.source}:{info.line}")
    end case
end try
```

**Why.** A catch-all swallowed contract violations: a handler meant
for `ParseError` whose `when others` returned a fallback also turned
assertion and postcondition failures into default values. Java's
`Error`/`Exception` split is the precedent for separating the two;
Brava goes further and makes the bug half a compile-time obligation,
so no handler can absorb it. There is no `LogicError` group: code
that detects an impossible state panics with its own payload or
asserts. The superseded "catches everything" position is in
[chapter 15](15_what_was_rejected.md) §9.11.


## 7. try is pure

**The problem.** `try` handling panics looks like effect-tracking
infrastructure: the body may terminate abnormally, the handler catches
the termination, state is affected. Languages with effect systems
(Koka, Effekt, Eff) would model this as a distinct effect. Would a
`try` block escape purity?

**The chosen solution.** `try` is pure. A pure function body containing
a `try` block is still pure. The panic and its catching are internal
to the function's computation; they produce no externally visible side
effects.

**Why.** Consider what purity means in Brava: a pure function's return
value depends only on its arguments, and the function does not reach
into the outside world. A `try` block catches a panic that would
otherwise unwind; either way, the function computes a value and
returns it. The observable behaviour is identical to a function
without the `try` that happens to have been called with arguments
producing no panic.

The alternative — marking `try` as an effect — would infect purity
analysis for no benefit. A pure function could no longer be wrapped in
a panic-catching boundary without losing its pure status, which would
conflict with the actual engineering goal of wrapping computations in
protection boundaries at task entry points.


## 8. Three panic classes; foreign failure is fatal

**The problem.** Not every panic means the same thing. Some signal a
defect in the program's own reasoning (an index computed wrongly, an
assertion violated); some signal that the environment could not supply
what a correct program asked for (memory, stack, a live peer); and some
signal that foreign code has failed, after which nothing about the
process can be trusted. One undifferentiated "every panic is catchable"
rule treats all three alike.

**The chosen solution.** Every catalogue panic has a class (spec
R-15-CAT-6). *Logic* panics are proof obligations: the compiler proves
them absent or rejects the program. *Resource* panics are defined
run-time outcomes and are caught by `try`, as are user payloads.
*Foreign* failure — any platform or foreign-language exception during an
`is external` call — raises `ForeignFault`, which nothing catches: no
`try`, no user sink, no unwind; the floor sink runs and the process
exits with the code the build manifest fixes, by default 139 (chapter 15 §9.43).
The code is a build-time choice because the environment that reads
it — a supervisor, a CI system, an embedded watchdog — differs between
deployments, while at run time nothing may change it: no user code
runs after a fault. `GatewayError` is gone. Stack exhaustion in Brava code
becomes the resource panic `StackExhausted`, made reliable by
mandatory stack probes.

**Why.** The former trampolines (R-16-TRAP-1 to -4) turned every
platform exception into a catchable `GatewayError`. But after a fault
in foreign code, memory — Brava's heap included — may already be
corrupt, and escaping a signal handler skips the foreign code's
cleanup, possibly leaving locks held. Resuming made later behaviour
undefined, which contradicts the first promise of the panic model:
panic is a defined outcome, never undefined behaviour (R-15-PANIC-1).
Calling C is a concession; if C fails, corruption is the only valid
assumption, because the trust premise (spec §16, R-16-TRUST-1) has
failed.

The immutability argument that once justified "everything is
catchable" still holds for Brava's own failures: a panic in Brava code
cannot corrupt a Brava value, so resource panics stay recoverable. It
never held for foreign code, which is not bound by Brava's rules. The
floor sink already obeyed the right discipline for a damaged process —
allocation-free and `panics none` (R-15-FLOOR-1) — so it is the one
delivery a foreign fault still gets.

Stack exhaustion had no catalogue entry, so a deep recursion's outcome
was undefined. Mandatory probes (a guard page where the target has an
MMU or MPU, an explicit limit comparison otherwise) make it a defined,
catchable panic on every target.

A program that must survive an unreliable library runs it in a child
process behind a gateway; the child's crash then reaches the parent as
a broken connection, an ordinary contained error (R-16-TRAP-7). That is
a pattern, not a language feature.

The superseded "all panics are catchable" position is kept in
[chapter 15](15_what_was_rejected.md) §9.9.


## 9. Releasable and with: resources handled separately

**The chosen solution.** Resources are handled by a dedicated
mechanism, separate from panic handling. Types declared `Releasable`
have a mandatory `release()` function. A `Releasable` value returned
from a function must be consumed by a `with` block at the receiving
call site (§15.4). The `with` block releases the value at every exit
path (normal, early return, panic), so the lifetime of every
`Releasable` is bounded by the syntactic block of its first receiver.

Splitting resource cleanup from error handling lets each mechanism do
one thing well. `try/finally`-style overloading (RAII, `defer`)
combines two independent concerns and produces subtle bugs:
`finally` clauses that fail during stack unwind, destructors that
throw exceptions, `defer` that runs in the wrong order.

```brava
# File satisfies Releasable. Returning a Releasable value from open()
# makes the caller responsible for consuming it via `with`.

function write_log(entry: LogEntry) return Result(ByteCount, IoError)
    require none
    ensure  none
is
    with file: File = open("/var/log/app.log", mode = Append)
        bytes: List(Byte) = encode(entry)
        case append_bytes(file, bytes) is
            when Ok
                return Ok(value = result.value)
            when Err
                return Err(error = result.error)
        end case
    end with
    # `file` has been released, whether the body returned, panicked,
    # or completed normally.
end write_log
```

`with` releases the value at block exit — normal, early return,
panic — through the type's `release()` function. A function may
*create and return* a Releasable value — `open` does — because the
constraint applies at the receiving call site, not at the definition
(§15.4.1).

**Scope rule.** A Releasable value's lifetime is bound by the `with`
block of its first receiver. The compiler enforces this whole-programme
(`E_RELEASABLE_LEAK`):

- Every Releasable value has one owner: a `with` binding, a field of a
  Releasable class, an element of a Releasable collection, or a value in
  transit to one of those (§15.4.1). Assigning one to a plain local, or
  storing it in a group, is a compile error.
- Groups cannot contain Releasable members at all — they have no
  operations, so no `release`. A class may, but only if the class
  satisfies `Releasable` and its `release` function releases every
  Releasable member; the compiler verifies it.
- `List` and `Map` of Releasable elements are automatically
  Releasable themselves and must be `with`-consumed like any other
  Releasable value (§15.4.3). Channels reject Releasable element
  types outright — Releasable values are not sendable (§13.1.1).

**Why.** Brava binds Releasable lifetime to the `with` block; the
compiler enforces it whole-programme. A `File`, `Connection`, or
`Transaction` lives between two visible braces and releases at every
exit path, so the programmer sees lifetime as a syntactic property.
Panic handling and resource cleanup compose cleanly because each does
one thing: a `try` that catches a panic also sees the Releasable
release happen first (the `with` releases the resource before the
panic propagates past it).


## 10. Ownership: one owner, released exactly once

A `Releasable` value has exactly one owner at every moment and is
released exactly once (§15.4.1). The owners are a `with` binding, a field of a `Releasable`
class, an element of a `Releasable` collection, and a value in transit
(being returned, or passed directly to a constructor). Passing an owner
to an ordinary parameter is a *borrow*: the callee may use it and borrow
it onward, but may not store it, return it, move it, or panic with it.

```brava
function write_header(f: File)
    require none
    ensure  none
is       # borrow: f is owned by the caller
    append_bytes(f, HEADER_BYTES)
end write_header

# Caller
with file: File = open("config.dat")
    write_header(file)                   # borrow
    write_body(file, body)               # borrow
end with                                 # release happens here
```

An owning binding may also be *moved* once — into a constructor, into
a `Releasable` collection, or by `return` — after which it is dead and
the `with` releases only what it still owns. Where paths merge, a
binding must be moved on all of them or on none, so every program point
knows statically what to release. `release(x)` is a move too, and a class
with a `Releasable` field has no template constructor (spec R-07-TEMPLATE-3),
so no copy can duplicate a resource.

**Why.** §15.4 as first written did not guarantee exactly-once release.
A `with`-bound handle passed to a constructor that stored it was never
killed at the source, so it was released twice; inside a class's
`release`, `s.left` stayed reachable after `release(s.left)`; the
template constructor copied unchanged fields, duplicating any
`Releasable` among them; and nothing forbade `panic handle` with a
`Releasable` `handle`. `Releasable` is the only genuine state in sequential
Brava — everything else is an immutable value — so it is the one place
an ownership discipline is needed. Confining linearity to one contract
keeps the proof small: a per-path count of owners, much like
definite-assignment checking, with no general ownership theory. Affine
types were rejected for iterators as too heavy (chapter 06); here the
scope is narrow enough to justify them. SPARK introduced the same
discipline for pointers in 2019.

The earlier "loan, not transfer" rule, which forbade every move, is
recorded in chapter 15 §9.1.

A consequence is visible at acquisition: two `Releasable` values bound
for one composite are acquired in nested `with` blocks and then moved
into the constructor. `stereo(open_camera("A"), open_camera("B"))` is
rejected, because if the second acquisition panics the first is owned
by nothing.

Exception: a function's *own* `release()` definition may call cleanup
primitives that would otherwise be forbidden, since it is the sanctioned
site for releasing the resource.

Transfer through channels (a Releasable sent from one task to another)
remains forbidden. Ownership is tracked per path within one task; a
channel-transferred Releasable would need ownership transfer across
task boundaries, which is deferred. If a program needs to hand off a
resource between tasks, the correct pattern is to have the first task
do its work inside a `with` block, then send the *result* (pure value)
through the channel, letting the receiving task `with`-open its own
resource.


## 11. Propagating Results

**The problem.** A function calling other Result-returning functions
needs a way to propagate errors upward. Go's `if err != nil { return
err }` at every call site is noise. Rust's `?` operator handles it
compactly, but requires a trait-based plumbing to support multiple
error types.

**The chosen solution.** Explicit case dispatch — there is no
propagation operator:

```brava
function load_config(path: String) return Result(Config, ConfigError)
    require none
    ensure  none
is
    case read_file(path) is
        when Ok
            content: String = result.value
            case parse_config(content) is
                when Ok
                    return Ok(value = result.value)
                when Err
                    return Err(error = wrap_error(result.error, "parse failed"))
            end case
        when Err
            return Err(error = wrap_error(result.error, "read failed"))
    end case
end load_config
```

**The rejected alternative.** A Rust-style `?` postfix sugar —
unwrap the `Ok` in place or return the `Err` early — was considered
and rejected. The symbol itself is taken: `?` is Brava's reference
existence check (§8.3), and giving one glyph two unrelated meanings
fails the read-any-line-in-isolation test. More substantively, the
sugar pays off only when the callee's `Err` type matches the
enclosing function's, which in practice demands either a conversion
contract between error types (Rust's `From` plumbing) or constant
wrap-call noise — and the wrap call is precisely where the chaining
information (`"parse failed"`) belongs. The explicit case keeps the
error path as visible as the success path, which is the point of
Tier 2.

**Why.** The explicit case is verbose but clear: every arm reads as
"continue on success, bail on failure", with the error transformation
spelled out at the site where context exists to write it.


## 12. Sinks deliver; recovery is `try`

The `SinkOutcome` enum (§15.8.1) provides `Stop` rather than
`Handled` deliberately. `Stop` ends the walk through the sink stack;
it does not resume execution.

**Why not.** By the time any sink runs, the unwind has happened.
Every active `with` has released its resource (§15.4.4), every local
in every collapsed frame is gone, and the call stack between the
panic site and the boundary no longer exists. There is no source
location to return to and no live state to return with.

C++ tried "exception resumption" in early drafts and dropped it
before standardisation for these reasons. Lisp condition systems
handle conditions before unwinding, which is a different model
entirely (it requires every site that may signal to be ready to
receive a continuation). Brava deliberately does not adopt that
model: the panic mechanism is unwind-only.

A post-unwind sink saying "I handled it, please continue" is
meaningless. Continue what? The frames are gone. The naming
`Stop` keeps this honest: the sink has dealt with delivery (logged,
mailed, dumped), no further sink need run, but the program is still
about to exit — it always was, from the moment the panic escaped
the last `try`.

**Where recovery lives.** Recovery is `try`, placed somewhere up
the call chain — including, if the programmer chooses, wrapping
`main`'s body. A `try` runs *before* unwind crosses it, so state
is intact. By the time a sink is invoked, `try` has already had its
chance and declined; it is too late to retry.

This is why sinks are written as if the program is dying: because
it is. Sinks exist to deliver the diagnostic to whoever needs to
know, not to fix the situation.

**Sinks are functions of the record**. A sink maps an
immutable `PanicRecord` to a `SinkResult` carrying its outcome, the
annotations to add for later sinks and an optional exit code; the
runtime threads the updated record on. "Pure" in the decision's title
means *a function of the record*: a sink that writes a log is still
impure. The earlier design had a `mutable annotations` field on the
record — a mutable group field the value model forbids — and an exit
code set by a side effect (`set_exit_code`) whose effect depended on
whether the sink beat its timer. A timed-out sink was "abandoned" on
the grounds that the process was exiting, which held only at the
root; in a spawned task it kept running after its task ended. Now a
timed-out sink is killed and produced no result, and the one
remaining timing dependence — whether a slow sink finishes in time —
is stated.


## 13. Panic delivery is a link-time decision

Unrecovered-panic delivery is a link-time decision; `main`'s body
produces a typed panic value and the runtime hands it to a stack of
sinks selected by build profile. The user-facing panic mechanism is
pure: `panic expr` produces a typed value, unwind runs `release`s, and
at the boundary the runtime hands the value to a stack of sinks
selected elsewhere.

**Why.** Where an unrecovered panic should land is an operational
decision, not a programming decision. A CLI tool wants the trace on
stderr. A Windows GUI application wants Event Log plus a crash
dump. A POSIX daemon wants syslog. A headless production service
wants email plus a dump. A hypervisor or embedded controller wants
a log over the serial console. None of this is part of what the
program *is*; all of it is part of how the program is *deployed*.

Putting deployment decisions in source code couples the two. Moving
to a different deployment requires editing source. Adding a new
delivery target — say, posting to an internal alerting service —
requires editing every program that should use it. This is the
same anti-pattern as logging libraries that take their output
destination from a constructor argument that every call site
threads through: the destination is not a programming concern.

**The mechanism.** A floor sink, selected at link time by a build
profile (§15.8.6), always exists below any user-registered sinks.
Standard floor sinks include `console`, `event_log`, `mail`,
`crash_dump`, `composite`, and `silent`. Custom floor sinks are any
top-level sink function under the C-export discipline of §16.8.
Switching deployment is a manifest change, not a source change.

**The user can still register sinks.** `Panic.register` (§15.9)
exists for application-level concerns: a test harness wants to
record panics into a queue, a long-running service wants to attach
a request-context annotation to every panic, an interactive tool
wants to display a friendly message before the floor sink writes
the technical trace. These are programming decisions and live in
source. The floor — where the trace ultimately lands when nothing
else dealt with it — is not.

**Sinks are registered by value**.
`Panic.register` takes a top-level function value, optionally with an
explicit configuration group, never an object. Sinks used to be
instances of different classes implementing a `PanicSink` contract,
and the runtime needed run-time contract dispatch to call them; that
was supplied by a privileged intrinsic, `method_address`, which
returned a code address typed `@Byte` and called through it — outside
the type system, in a language that claims no `unsafe` escape hatch,
and justified by the false claim that user code has no first-class
function values. A stack of function values is homogeneous and needs
no dispatch. The cost is that a registered function cannot carry
state captured at registration; what it needs is a constant, the
configuration value passed explicitly at registration, or a gateway
read — consistent with nested functions, whose data must also be
explicit. The superseded position is recorded in
[chapter 15](15_what_was_rejected.md) §9.35.

**Console output uses `Io`.** Console output uses the standard `Io`
package (§17.10), which sits on a runtime-selected console gateway
whose behaviour falls back gracefully when no console handle is
attached (GUI subsystem, services). User source declares `use Io`,
calls `Io.print_line`, and lets the runtime do the OS-level work.
Examples and stdlib route every console call through `Io` so the
deployment-time gateway selection covers them.


## 14. Sound panic-set inference

**The problem.** A `try` handler's `case e is` is checked for
exhaustiveness against the union the compiler infers from the calls
in the block. Once functions are values that is unsound: `apply(f, v)`
calls whatever `f` holds (spec R-11-FNARG-1), and top-level functions
can be stored and returned (R-11-NEST-4). A union built from the
visible calls alone can miss a panic raised by `f`, and an
"exhaustive" handler then receives a value outside `e`'s static type —
exactly what type safety forbids. `is separate` providers, chosen at
link, widen the gap. Purity has the same exposure: "reaches a gateway"
also walks the call graph.

**The chosen solution**.
One analysis over one call graph drives both panic sets and purity
(spec R-00-PURITY-5), so they cannot drift apart. A call through a
function-typed parameter is parametric: each call site substitutes
the function it passes. A call through any other function value has
the purity and panic set its function type states: a
function type says `impure` and `panics …` after its return type,
defaulting to pure and `panics none`, and naming a function where the
type is expected checks that it fits. Only a type that says `panics
any` makes a union open.
`is separate` slots declare `panics none` or `panics A | B`; a
provider may raise only a subset. Each package's `.bravai` records the
inferred panic set and purity of every public function, and consumers
compile against it; the link step checks bindings only. A panic that
matches no arm re-propagates, so the semantics is total.

**Why.** The decision's first form assumed a whole-program, link-time
call graph in which a function-value call reaches every address-taken
function of matching signature — the function-value analogue of Class
Hierarchy Analysis (Dean, Grove and Chambers, 1995). Brava compiles
packages separately, before downstream packages exist, so the
address-taken set is not known where the `try` is checked; Brava
moves the result into the interface instead. Effects in function types
close the remaining gap: the check happens where a value is created,
in whichever package creates it, so a value arriving from a package
compiled later still keeps the promise of its type, and calls through
stored values are as precise as direct calls. The strictest default
keeps the notation off the common case — a pure, non-panicking
callback is written `function(Event) return Action` — while a library
function that accepts anything says so once (`panics any`), at no cost
to its callers, whose call sites substitute the actual function. The
earlier rule (calls through stored values impure and open) is chapter
15 §9.45.


## 15. Proven ranges; resource limits at acquisition

**The problem.** With logic panics declared proof obligations (§8),
the rules still had to say *what* the compiler proves, from *what*,
and what a program does when the proof fails. The former position was
weaker: a run-time range check at every binding, which the compiler
*could* elide where it proved the value in range (spec R-00-VERIFY-3 as
of 2026-06, R-02-DELTA-OVERFLOW). Under it `RangeOverflow` meant two
different things: a software bug, and a sum over a list longer than
any machine could hold.

**The chosen solution**. Every implicit check — binding, index, divisor, step,
`require`, `ensure`, `assert`, loop invariant, NaN — is proven or the
program is rejected with `E_UNPROVEN`, naming the check and the worst
case (spec §0.1.1). The prover may assume declared ranges, path
conditions, the function's own `require` clauses, callees' contracts,
loop invariants and trip counts; nothing else. Proof is modular at
function boundaries. Unproven narrowing is written `T'try(x)`, which
returns `NONE`; a deliberate stop is an explicit `panic`. Lengths are
bounded by one constant, `MAX_LENGTH = 2 ** 32`, whose violation is an
`AllocationFailure` at the insertion site — a resource panic, raised
where memory actually ran out. Foreign data crosses through total
types. Floats are proven too: no NaN, no ±∞ intermediate, no
`NanProduced` in the catalogue; math domain limits are `require`
clauses.

**Why.** *Consistency with exact integer arithmetic*: that decision
already rejected any intermediate needing more than 128 bits;
extending "proven or rejected" from intermediates to bindings removes
the last implicit overflow by the same rule. *A bug and a full
machine are different events*: bounding length at the growth site moves
a physical limit to where it happens and leaves `RangeOverflow`
meaning only "the program's reasoning is wrong". *One constant keeps
behaviour identical across targets*: a bound derived from each
target's memory would let a program prove on x86-64 and fail to compile
on AVR; with `MAX_LENGTH` the proof is the same everywhere and a small
target simply fails earlier, as a resource. *The ingredients already
existed*: no package-level variables, no shared mutable state and no
aliasing make modular proof sound without the frame annotations SPARK
needs. *Panic sets shrink*: a discharged check contributes nothing, so
`panics none` becomes a compiler-checked certificate for most pure
integer code.

The precedents are SPARK (proof of absence of run-time errors with the
same modular structure), Astrée (abstract interpretation over Airbus
flight software) and GNAT's minimised-overflow mode (exact
intermediates). The cost is accepted: some ordinary-looking code is
rejected — an unguarded binding, an accumulation without a stated
bound, much float code with division. Every remedy is visible in the
source: a guard, a `require`, an `invariant`, a narrowing. The proof
power is fixed exactly (interval analysis, trip counts, invariants):
acceptance is what that analysis proves, no more and no less, so an
accepted program does not depend on which compiler compiled it — a
program accepted by one conforming compiler is accepted by all. The reference interpreter of the formal core (chapter 27) is to
take over the definition. The superseded "an implementation may prove
more" position is in [chapter 15](15_what_was_rejected.md) §9.38.

The superseded run-time-check position is kept in
[chapter 15](15_what_was_rejected.md) §9.15; panic-at-source for NaN and ∞ in §9.16.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Successful outcome | Direct return | — |
| Expected failure | `Result(T, E)` with `Ok` / `Err` variants | §15.7, §17.7 |
| Invariant violation | `panic payload` | §15 |
| Catching | `try` / `when panic(e, info: PanicInfo)` + `case e is` | §15.3 |
| Panic-set inference | One analysis with purity; sound for function values; exported in `.bravai`; `is separate` declares `panics` | §15.3, §0.2, §12.11.6 |
| Payload type | Any `Formattable`, non-`Releasable` value | §15.1 |
| Panic purity | `try` body is pure | §15 |
| Catchability | Logic panics proven absent; resource panics and user payloads catchable; `ForeignFault` fatal | §15.6 |
| Proof of absence | Every implicit check proven (interval analysis, trip counts, `invariant`), else `E_UNPROVEN`; `T'try(x)` narrows; `MAX_LENGTH` bounds lengths | §0.1.1, §10.3.4 |
| Process exit on unrecovered panic | Exit code 134 (POSIX `128 + SIGABRT`); `ForeignFault` the manifest's code, default 139 | §15.1.1, §14.3.2 |
| Resource cleanup | `Releasable` values in `with` blocks | §15.4 |
| Ownership | One owner, released once; borrow to parameters; move into constructor / collection / `return` | §15.4.1 |
| Error propagation | Explicit case dispatch; no `?` sugar | §15.7 |
| Sink stack (per-task) | `Panic.register`, `SinkOutcome` | §15.8, §15.9 |
| Sink resumption | None — recovery is `try` upstream | §12 above, §15.8.1 |
| Floor sink (build manifest) | `console`, `event_log`, `mail`, `crash_dump`, `composite`, `silent` | §15.8.6, §14.3.1 |
| Task panic propagation | Optional `panic_to: Sender(PanicRecord)` on `Task.start` / `Task.detach` | §13.2.4 |

## Addendum: impure `PanicInfo` reads; bounded `PanicRecord`

`utc_microseconds` and `stack` come from the platform clock and the dynamic call
chain, so reading either is an impure operation (R-15-INFO-3); `source`, `line`,
`suppressed` and the payload are functions of the raise and stay pure. Recovering
and handling a payload therefore stays pure inside `try`, while a `require` or a
pure function type cannot depend on the clock. The `PanicRecord` sent through
`panic_to` is a bounded acyclic message (`PanicText` of 256 code points, a stack of
at most 16, at most 8 suppressed entries, 16 annotations), which makes it Sendable
by the structural rule and lets raising a panic acquire nothing (R-15-SINK-20).
A pending `return` of a `Releasable` value is an owner until the caller receives it
(R-15-RET-OWN-1).
