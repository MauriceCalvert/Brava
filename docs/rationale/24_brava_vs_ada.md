# 24. Brava versus Ada

Brava sits in the Wirth/Ada lineage and inherits most of Ada's
discipline. Chapter 01 §6 records the lineage and the surface
modifications; chapter 15 enumerates the rejected features. This
chapter describes four structural properties of Brava — purity,
concurrency, collections, error handling — that are encoded at the
type or grammar level so the compiler can verify them whole-programme.
For readers coming from Ada, the corresponding Ada mechanism is
noted in each section as background.


## 1. Purity is inferred from gateway placement

Every `is external`, `is intrinsic`, and `callback` declaration in a
Brava programme lives in a gateway file (§16). The compiler marks
every function that transitively calls into a gateway (or into an
`is separate` function, §11.1.3) as impure and
every other function as pure. The analysis is whole-program, runs on
every compile, and is reflected in the optimiser's freedom: pure
functions may be reordered, memoised, parallelised, and offloaded
without any annotation from the programmer.

```brava
package Math is
public
    function sqrt(x: Real) return Real
        require none
        ensure  none
    is ...
end Math
```

`Math` is not a gateway file, so `sqrt` is pure by construction; every
caller of `sqrt` that itself makes no gateway calls remains pure
without ceremony. Adding a `Console.write` call to `sqrt` makes
`sqrt` impure, and the impurity propagates to every transitive
caller — visible to the optimiser, and a compile error wherever a
pure expression is required (a `require`/`ensure` condition must be
pure, §11.1.1).

**Exception surface.** The gateway file itself is the impure region.
Anything declared inside a gateway is impure regardless of what it
calls; anything that reaches a gateway call is impure transitively.

**For readers from Ada.** Ada uses `pragma Pure(Package_Name)` as a
per-package opt-in. The two systems differ in where the property is
declared (per-package assertion versus whole-programme inference) and
in what backs the guarantee (programmer attestation versus structural
placement).


## 2. Tasks own their mutable state

A task is a function started through the `Task` package
(`Task.start` / `Task.detach`, §13.2 — there is no `spawn` keyword)
that owns its mutable locals for its entire lifetime. Cross-task
communication is through channels (§13.1) carrying immutable values:
a value sent through a channel is immutable from the moment of send.
Class fields are immutable after construction (§7). Mutable
locals are confined to their declaring function and never escape
through return, channel, or class field.

```brava
type Tally is 0..1_000_000_000

function counter_task(requests: Receiver(CounterRequest))
    require none
    ensure  none
is
    tally: Tally = 0
    while TRUE
        request: CounterRequest = receive(requests)
        case request is
            when Increment
                tally = tally + 1
            when Get
                send(request.reply, tally)
        end case
    end while
end counter_task
```

The `tally` variable holds the counter's state. It lives inside one task,
which the runtime guarantees runs on one logical processor at a time,
so `tally = tally + 1` is unconditionally safe. External tasks interact
through the channel: they send `Increment` or `Get(reply)` and receive
on the reply channel.

**Exception surface.** Gateway-resident `is external` calls into the
OS, where state shared between Brava and the OS (file descriptors,
signal masks, mmap regions) is governed by the OS rather than by
Brava's type system. The gateway author handles this state directly;
pure-side callers never see it.

**For readers from Ada.** Ada offers three mechanisms for shared
state: mutable package globals, protected objects with serialised
methods, and the task rendezvous (a synchronous caller/callee
handshake). Brava collapses the three Ada mechanisms into one —
task-owned state plus channels — and the safety boundary shifts from
runtime serialisation, which the programmer opts into per object, to
structural ownership, which the compiler enforces whole-programme.


## 3. Collections are values

A `List(T)`, `Set(T)`, `Map(K, V)`, or `PriorityQueue(T)` is a value,
like a `Real` or a `String`. Assignment copies semantically; the underlying
representation is copy-on-write, but the programmer never observes
the sharing. An iterator captures the value at the moment of its
creation and is unaffected by later assignments to the variable it
was derived from.

```brava
type Score is 0..100

mutable xs: List(Score) = List(1, 2, 3, 4)
ys: Iterable(Score) = xs.from(x).where(x >= 2)
xs = List(10, 20, 30)
# ys still iterates over the value xs held when the chain
# was created: 1, 2, 3, 4
```

The persistent semantics give the programmer reasoning power: an
iterator stays valid throughout its consumption; a value passed to a
function is unaffected by anything the function does; sharing a
collection between tasks is meaningless because each task sees a
value.

The compiler's liveness pass rewrites persistent operations to
in-place mutation when it can prove the old value is dead, so the
persistent abstraction has the same runtime cost as direct mutation
in the common case:

```brava
items = items.where(active)
# the old value of items is dead; the compiler emits an in-place filter
```

**Exception surface.** Gateway code that implements the runtime
itself (the heap, the scheduler, the channel) uses hardware-level
primitives directly and mutates raw memory; this code is the
implementation of the persistent abstraction, not a hole in it. Pure
Brava code outside a gateway sees only values.

**For readers from Ada.** `Ada.Containers` provides mutable
collections with cursor-based iteration; cursor invalidation rules
are part of the reference manual and are the programmer's
responsibility. The two systems differ in the layer at which mutation
is exposed (caller-visible in Ada, compiler-only in Brava) and in
who is responsible for iterator validity (programmer in Ada,
construction in Brava).


## 4. Expected failures return `Result(T, E)`; bugs panic

A function whose failure mode can be triggered by untrusted input
returns `Result(T, E)`. A function whose failure mode is a bug — an
unreachable case, a contract violation, a logic error — panics with a
payload. The two mechanisms are separate: `Result` is destructured by
the caller through `case`, while panic propagates up the call stack
until caught by `try` (§15).

```brava
result: Result(FileHandle, FileError) = open("data.txt")
case result is
    when Ok
        with file: FileHandle = result.value
            # use the file
        end with
    when Err
        log(f"open failed: {result.error}")
end case
```

The `Err` variant carries the expected failure; the type system
requires the caller to destructure the `Result` before the
`FileHandle` value becomes accessible. A bug condition — an out-of-range
computation, a contract violation, an assertion failure — panics with
a payload that is an ordinary Brava value; a `try` block catches it
and dispatches on the payload type.

The boundary criterion is: if untrusted input (file contents, network
bytes, user input, a gateway return value) can trigger the failure,
the function returns `Result`. If the failure can only arise from a
programming error, the function panics. The rule is enforced by
stdlib convention and surfaces in code review.

**Exception surface.** A top-level supervisor — typically `main` —
wraps its body in `try` and logs every panic before terminating or
re-raising. `assert FALSE, "rationale"` is the documented form for
"this can never happen, panic if reached"; a panic with that payload
is the explicit signal of a defect at a point the programmer marked.

**For readers from Ada.** Ada has one exception system used for both
expected failures and bugs; the choice of exception versus return
code is per-API and per-team. Brava encodes the distinction at the
type level so the boundary is checked by the compiler rather than
documented in commentary.


## 5. Surface differences

The four properties above are the structural ground. Chapter 15
enumerates the surface differences exhaustively — keyword choices,
the unified `type` declaration, the zone-based package structure,
composition-and-contracts for code reuse, and the rest. The surface
changes are real but secondary: a programmer who learned Ada in the
nineteen-nineties can read Brava in an afternoon. The structural
properties take longer to internalise because they shift the locus
of guarantee from programmer discipline to compiler verification.


## 6. What Brava keeps from Ada

The shopping list:

- Range-constrained types with compile-time and runtime checking,
  including named subtypes that participate in conversion checking
  (§2).
- Strong typing with explicit `Type(value)` conversions (§2.10).
- Packages with explicit interface boundaries (§12).
- Contracts on function signatures (`require`, `ensure`) (§11.1).
- Concurrency designed into the language — channels, `select`,
  compiler-checked sendability — rather than bolted on, though the
  task API itself is the `Task` package, ordinary functions with no
  `spawn` keyword (§13).
- Enumerations with exhaustiveness-checked dispatch (§2.5, §10.2).
- Full English keywords (`function`, `return`, `package`, `end`)
  and `end KIND` closers with repeated names.
- The basic insight that the type system is a tool for catching
  defects at compile time, and that this is worth syntactic
  verbosity.

Ada got these right in 1983 and again in 1995, 2005, and 2012, and
Brava inherits them with minor modifications. The four structural
properties in §§1-4 are where the intervening forty years suggested a
structural improvement was available.
