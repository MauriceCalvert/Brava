# 0. General

*Normative specification. For design rationale, see [`rationale/02_types_and_ranges.md`](../rationale/02_types_and_ranges.md) and [`rationale/03_values_and_mutation.md`](../rationale/03_values_and_mutation.md).*

Brava is a pure computational language with a gateway mechanism for
interacting with the outside world. 
Its focus is on safety and reliability.
It is general-purpose; both business applications and operating systems can be written in pure Brava.
Hardware representation is veiled,
the programmer expresses intent; the compiler chooses the implementation.

## 0.1 Verifiability

<!-- R-00-VERIFY-1, normal -->
Every operation in brava has a defined outcome: it produces a valid value, or it
panics. There is no undefined behaviour. No operation can produce a corrupt
value, silently overflow, or access invalid memory.

<!-- R-00-VERIFY-2, normal -->
A program is accepted only if the compiler proves that every possible
execution path produces a defined outcome **and that no logic panic
(R-15-CAT-6) can occur**. Failures fall into three classes:

- **logic** — a defect in the program's own reasoning (`RangeOverflow`,
  `IndexOutOfRange`, `DivisionByZero`, `EmptyCollection`,
  `StepZero`, `AssertError`): proven absent at compile time, or the
  program is rejected (§0.1.1);
- **resource** — the environment could not supply what a correct
  program asked for (`AllocationFailure`, `StackExhausted`, …): a
  defined run-time panic, raised where the resource is acquired —
  allocation, call, collection growth — and never in arithmetic;
- **fatal** — the program cannot go on: a failure inside foreign code
  (`ForeignFault`, R-15-CAT-7) or a task that outlives its kill
  (`KillTimeout`, R-15-CAT-9). The process ends.

A deliberate stop is written as an explicit `panic` statement with a
payload of the program's own (§15.1); it is not a logic panic and is
not an obligation. An explicit `panic` of a logic-class group is a
logic panic like any other, and so an obligation: the class of a group
decides, however the panic is raised (R-15-CAT-6).

<!-- R-00-VERIFY-3, normal -->
Proof is a language rule, not an optimisation. An accepted program
contains no reachable logic-panic site, so `RangeOverflow` always
means a software bug, never a physical limit: memory, stack and the
float exponent surface only as resource panics or compile-time
rejections. A discharged check contributes nothing to a function's
inferred panic set (R-00-PURITY-5), so `panics none` is a
compiler-checked certificate wherever only logic checks remain.

### 0.1.1 Proof of absence of logic panics

<!-- R-00-VERIFY-4, robust, E_UNPROVEN -->
**Every check is an obligation.** Each site at which a logic panic
could be raised must be proven never to raise it:

1. every binding of a value to a range or real type — assignment,
   initialisation, return, parameter passing, and an explicit
   `T(x)` conversion — lies in the type's range (R-02-ARITH-4), and
   the bounds of a non-empty range value bound to a `Range(T)` slot,
   or filling a List or Set of `T`, are `T` values (R-09-RANGE-1);
2. every index lies in its container's valid range, and every
   `first` / `last` / other non-empty operation is applied to a
   non-empty container; a subscript (or element update, `remove`,
   `insert`, `slice` bound) by a `Position(xs)` of the current value of
   `xs` is discharged by typing, not by analysis (R-02-POS-5);
3. every divisor is non-zero, and every computed `step` is non-zero;
4. every `require` of a callee holds at each call site, every
   `ensure` holds at each normal return (R-11-ENSURE-5), and every
   `assert` and loop `invariant` (§10.3.4) holds;
5. no approximate-real operation produces NaN or ±∞
   (R-02-FLOAT-NAN, R-02-FLOAT-INF).

A site that is not proven is rejected with `E_UNPROVEN`, naming the
check and the worst case the analysis found (for a binding, the
computed range against the target's range). The remedy is visible in
the source: a guard, a `require`, a loop `invariant`, a total
narrowing `T'try(x)` (R-02-ATTR-12), or an explicit `panic`. For an
unproven List or String subscript the hint names the position forms:
iterate `xs'range`, narrow with `Position(xs)'try(n)`, or read with
`get(xs, n)` (R-02-POS-3, R-17-LIST-1).

<!-- R-00-VERIFY-5, normal -->
**What the prover may assume.** Declared ranges of every type; the
conditions of the current path (`if` and `case` branches, loop
conditions and `exit when` / `next when` guards narrow ranges where
they hold); the enclosing function's own `require` clauses; callees'
declared return ranges and `ensure` clauses; loop invariants and the
trip-count bounds of §10.3.4; and the length bound `MAX_LENGTH`
(R-07-COLL-6). Nothing else — in particular no knowledge of a callee's
body beyond its signature and contract.

A call of a function with an `ensure` and a numeric result, on variables
or integer literals, that a `return` expression evaluates first (as the
left operand of a comparison or arithmetic operator: `return failed_count(attempts) == 3`) gives the same facts
as binding its result to a local of the result type before the `return`
(`n = failed_count(attempts); return n == 3`): nothing is evaluated before
the call and a variable or literal cannot panic, so the two forms are the
same run, and the callee's `ensure` holds of the call wherever it is written
in the first position. A call evaluated after another operand, or as an argument of another
call, is not read this way; bind it to a local first.

A `return e` of a `Boolean` result whose `e` is a computed condition
(a comparison, `not`, `and` or `or`) is read as
`if e return TRUE end if; return FALSE`: on each side the result is the
literal and the prover assumes the condition (or its negation) as an `if`
branch does, so an `ensure` over the result is proven from the facts
that side narrows. A side the condition cannot take is no return, and
each way `or` and `and` can take a side (`r == Admin or r == Guard` is
`TRUE` when `r == Admin`, or when `r` is not `Admin` and `r == Guard`) is
proven on its own state. A `Boolean` field of a record variable (`bx.flag`)
is a condition like a `Boolean` variable: known on the path where it held,
and a path that knows it otherwise is not taken.

A `return T(f = x, ...)` of a record type whose `Boolean` or enumeration field
`f` copies a variable or a field of a variable (`return Box(latch = bx.latch,
...)`) is proven once per value that copy can take: `TRUE` and `FALSE`, or each
literal of the enumeration. On each alternative the prover assumes
`x == value` as an `if` branch does (an alternative the state excludes is no
return), so the returned field is known exactly there and an `ensure` such as
`result.latch == Locked or bx.latch == Unlocked` is proven alternative by
alternative. The copies are split one after another in the order of the
record type's fields; a copy whose split would pass 64 alternatives is left
unsplit.

A variable of an enumeration type, or a field of a record variable, that
compared unequal to a literal is known as the enumeration's other literals
(`r == Admin or r == Guard` being `FALSE` leaves `r` known as `Guest` or
`User`), so `r <> Admin and r <> Guard` is proven there; a comparison that
leaves no literal is a path the prover does not take. A comparison that is
equal narrows the variable to that literal, and a variable known as a set of
literals that omits it is a path the prover does not take. `not`, `and` and
`or` over `Boolean` operands the prover knows exactly are known exactly too,
`and` (`or`) being `FALSE` (`TRUE`) as soon as one operand is, so
`result == (x and y)` is decided on each alternative of a split return.

The contract of an **expression-bodied predicate** is its expression.
Such a predicate is a function with a `Boolean` result and no `require`
whose parameters are of range, `Integral`, decimal or `Boolean` type, or
groups of these, and whose body is the single statement `return c`,
where `c` is built from the parameters and their fields, literals and
constants with `+`, `-`, `*`, the comparisons and `not`, `and`, `or`,
and contains no call. The function states `c` as fully as an `ensure`
could, so its interface records `c` (R-12-MULTIFILE-9), and where a
condition is assumed or proven the prover reads a call of it on
variables as `c` with the arguments in place of the parameters. No other
body is read.

<!-- R-00-VERIFY-6, normal -->
**Modular at function boundaries.** A callee proves its returns and
`ensure` clauses from its `require` clauses; a caller proves each
callee's `require` clauses at the call site. The proof of a package
therefore needs only the interfaces (`.bravai`) of the packages it
uses. A generic function is proven per instance (R-11-TYPEPARAM-4):
each instance from its own `require` clauses, with the bounds of its
type arguments known, in the unit whose call creates the instance. The
interface of a generic function therefore carries its body
(R-12-MULTIFILE-9), and an obligation of an instance that is not
proven is reported at that call, naming the operation in the generic
body. An `is separate` slot's `ensure` clauses are proved when each
provider is compiled against the slot (R-11-ENSURE-6, R-12-IMPL-2),
not at link time: the link step checks bindings only. An `is external` function's `ensure` clauses
cannot be proven; they are assumptions checked on return, whose
violation is a `ForeignFault` (R-16-EXT-2). No package-level
variables (R-12-PUBCONT-2), no shared mutable state and the absence
of aliasing (R-00-MUTABLE-4) make this modular proof sound without
frame annotations.

<!-- R-00-VERIFY-7, normal -->
**Technique, fixed exactly.** A check is proven exactly when the proof
layer of the reference interpreter of the formal core
([`rationale/27_featherweight_brava.md`](../rationale/27_featherweight_brava.md)) derives it from the
assumptions of R-00-VERIFY-5: the reference interpreter defines the
analysis. The analysis is a path-sensitive abstract
interpretation. It holds an interval for each value; linear facts
between the integer quantities of one function — its variables, their
fields and lengths — taken from conditions, `require` clauses,
invariants and assignments; for a map, the literal keys it certainly
holds (R-07-COLL-3); and for an optional, whether it is present. It
applies the trip-count rule of R-10-INVARIANT-1 and the loop invariants
of §10.3.4. This description informs; the reference defines. The
specified analysis alone defines acceptance: a compiler may not accept
a program it rejects, nor reject one it accepts. Any other prover — a
different domain, an external solver — would make whether a program
compiles depend on which compiler compiles it, so none may be used to
accept a program; a program that needs a stronger argument states it
in the source (a guard, a `require`, an `invariant`, `T'try(x)`).
For a construct the reference does not have, the analysis assumes the
declared type of its value (R-00-VERIFY-5) and nothing else, and an
obligation of that construct is unproven.
Position types (§2.13) need nothing from the analysis: the relation
between a position and its list's length is carried by a type
(`Position(xs)`, R-02-POS-1), so a subscript by a position is
discharged by type checking.

<!-- R-00-VERIFY-8, normal -->
**Identical on every target and compiler.** Proof uses declared ranges and the
target-independent `MAX_LENGTH`, never a target's word width or
memory size, and its power is fixed (R-00-VERIFY-7), so a program is
accepted or rejected identically on every target (x86-64, Cortex-M,
AVR) and by every conforming compiler. A small target runs out of
memory earlier, which is a resource panic (`AllocationFailure`),
never a different proof result.

<!-- R-00-VERIFY-9, normal -->
**Every unit is proven.** The program of R-00-VERIFY-2 is everything
linked into it: its files, its packages, and the packages of the
standard library. Proof stops at gateways (R-16-TRUST-1) and nowhere
else, so no package is exempt because of where it comes from. A unit is
proven once, when it is compiled, and its interface records that it was
(R-12-MULTIFILE-9); a program is accepted when every unit it links
carries that record. A conforming compiler has no mode in which it
accepts a program without this proof (R-00-VERIFY-7).

*Non-normative status note.* The current compiler proves every unit
outside the standard library in each build and the standard library in
its gate. A few units do not yet
prove, and `--prove=false` turns the proof off for a whole build.

<!-- R-00-VERIFY-11, normal -->
**A check is omitted only in a proven program.** An implementation may
omit the run-time evaluation of a check, or rely on the fact the check
establishes, only when both hold:

1. the check is the run-time form of an obligation of R-00-VERIFY-4, and
   the analysis of R-00-VERIFY-7 discharged that obligation;
2. every unit linked into the program, the runtime among them
   (R-00-TIER-4), carries the proof record of R-00-VERIFY-9.

The second condition is about the whole program because a check's proof
rests on the contracts of the functions it calls and on the checks of
its callers, which may lie in any unit. A check with no obligation
behind it is always evaluated, whatever panic it raises: an
implementation limit, a resource panic (R-15-CAT-6), a foreign fault.
The omission must also meet R-00-VERIFY-10 item 2.

*Non-normative status note.* The runtime is proven when it is built,
and the standard library is proven only where it is
compiled into a shared Core cache (`--core-cache`, opt-in), so no program meets the second condition yet; the current
compiler omits no check on this ground. Under R-00-VERIFY-9 a conforming
compiler accepts only programs whose units all carry the record, so the
second condition separates the conforming build from the modes the
status note of R-00-VERIFY-9 lists. Two open gaps, obligations the proof
layer does not raise and units the reference cannot translate,
must be closed before any implementation relies on it.

<!-- R-00-VERIFY-10, normal -->
**Defined on every path.** R-00-VERIFY-1 holds on every path of an
accepted program: in the handler of a `try` or a `with`, in the code
after it, and in a task that is being killed. An accepted program ends
with a value, a resource panic, a payload it raised itself or a fatal
panic (R-15-CAT-6), or it runs without end: acceptance does not concern
termination. Three things follow.

1. *State after a panic.* A panic leaves every binding with the value
   of its last completed binding: an operation that panics has bound
   nothing, and an in-place update never changes what a program
   computes (R-00-MUTABLE-17, R-00-MUTABLE-18). The one exception is a
   binding lent, or rebound from a call that takes its own value, inside
   the construct that catches the panic, which is dead until it is
   reassigned (R-00-MUTABLE-20).
2. *Checks are part of the meaning.* A check the specification places
   at run time — a `require` at entry (R-11-REQUIRE-2), an `ensure` at
   each normal return (R-11-ENSURE-5), an `assert` where it stands — is
   evaluated. An implementation may omit one only where the omission
   cannot be observed: the analysis proved the check, the program
   meets R-00-VERIFY-11, and its evaluation is certain to return. A
   contract that does not return therefore yields no false fact, and
   proof needs no termination argument.
3. *No stack is abandoned.* Every frame a panic leaves runs its `with`
   releases (R-13-KILL-1, R-15-WITH-14). A task that cannot be unwound
   ends the process instead (R-13-KILL-5). Foreign code is covered by
   the trust premise (R-16-TRUST-1).

*Non-normative status note.* A task that outlives its kill ends the
process with `KillTimeout` (R-13-KILL-5), inside a foreign call too.

## 0.2 Purity boundary

<!-- R-00-PURITY-2, normal -->
**What purity is.** The *outcome* of a call is the value it returns or the
panic it raises, together with the new values of its `mutable` arguments,
which belong to the caller's frame (R-00-MUTABLE-17). A function is
**pure** when its outcome is determined by the values of its arguments and
a call leaves behind its outcome alone. Every other function is
**impure**: it reaches beyond its arguments. It takes information from
outside the program (the operating system, a device, a clock, entropy, the
environment, another process, the schedule), or a call leaves something
behind besides its outcome (a write to the outside world, a message on a
channel, a task started, a change of task-current state, §13.2.5), or
both. A program that writes "Hello, world" is impure in this sense, and
§0.2.1 states what remains true of it on every run.

Purity and verifiability (§0.1) are orthogonal properties. Verifiability
means every execution path produces a defined outcome. An avionics system
that reads sensors and clocks is impure and fully verified.

<!-- R-00-PURITY-1, normal -->
**The analysis.** The compiler computes purity over the call graph. The
**impure leaves** are the operations through which a function reaches
beyond its arguments:

| Impure leaf | Stated at |
|---|---|
| A gateway function (§16) | R-16-PURITY-1 |
| An `is separate` function (§11.1.3): a deferred body supplied at link is impure at its declaration, as a gateway call is | R-00-PURITY-3 |
| The task and channel operations of §13 | R-13-DET-2 |
| Registering and releasing a panic sink, and every other operation on task-current state (§13.2.5) | R-15-REG-13 |
| `respond`, and `send` and `receive` on a callback (§16.4) | R-16-CB-9, R-16-CB-10 |
| Reading `utc_microseconds` or `stack` of a `PanicInfo` | R-15-INFO-3 |

A call through a function value, and the advance of an `Iterable`, have
the purity their type declares (R-11-FNTYPE-3, R-06-ITER-EFFECT-1). Any
function that transitively reaches an impure leaf is impure, and every
other function is pure. A function declaration carries no word for its
purity: the compiler computes it. A function *type* states the purity its
values may have (R-11-FNTYPE-1).

<!-- R-00-PURITY-4, normal -->
**The leaves are complete.** Packages declare constants only, in every
zone (R-12-PUBCONT-2), so the only state a function could depend on
besides its arguments is the state the runtime keeps for its task, and
that state is reached only through the operations in the table above.
Machine-level `Hardware` access is confined to gateways
(R-12-PRELUDE-5).

<!-- R-00-PURITY-3, normal -->
An `is separate` function is an impure leaf. Its purity is fixed by the form,
not inferred from whichever provider a build binds: a clock backed by a
deterministic test package and a clock backed by an OS gateway are both impure.
This keeps a consumer's purity identical across every build, so a `require` /
`ensure` condition (§11.1.1) — which must be pure — may never reach an
`is separate` slot.

<!-- R-00-PURITY-5, normal -->
**One analysis, two uses.** Purity and the panic sets that type `try`
handlers (R-15-TRY-1) are computed by one analysis over one call
graph, so they cannot disagree. The graph covers calls through
function values (§11.7):

1. A call through a function-typed **parameter** of the enclosing
   function is a parametric edge: the enclosing function's purity and
   panic set depend on that parameter, and each call site substitutes
   the purity and panic set of the function it passes.
2. A call through any **other** function value — one read from a
   field or a collection, or returned by a call — has exactly the
   purity and panic set its function type declares (R-11-FNTYPE-3).
   The type's effects were checked where the value was created
   (R-11-FNTYPE-2), whichever package created it, so the edge is
   precise under separate compilation; the contributed set is open
   only when the type says `panics any` (R-15-TRY-8).

The analysis is per package and sound under separate compilation: a
package's interface records the result for every public function
(R-12-MULTIFILE-9), and consumers compile against that record.

<!-- R-00-PURITY-6, normal -->
**Cleanup edges are calls.** The release a `with` runs (R-15-WITH-1) on every
exit from its block, normal, early `return` or panic, is a call in the graph
above: the `release` of each binding contributes its purity and panic set to the
enclosing function on every path that runs it, so a function whose `with`
releases through an impure `release` is impure, and one whose `release` panics
carries that panic set.

<!-- R-00-PURITY-7, normal -->
**Capacity stands outside purity.** `StackExhausted` and
`AllocationFailure` belong to every call (R-15-CAT-4, R-11-FNTYPE-2), and
a function keeps its purity whatever storage it uses. The statement that a
pure function's outcome is determined by its arguments holds for a given
capacity, which is why a parallel chain may differ from the sequential one
in these two panics alone (R-09-QUERY-17).

### 0.2.1 What purity enables

Verifiability is the safety mechanism (§0.1). Purity is what lets the
compiler and the runtime work on the programmer's behalf: a pure call may
be repeated, moved, run early or dropped, and the program computes the
same.

- **Automatic parallelisation.** A pure function applied over a collection
  can be distributed across CPU cores without synchronisation (§0.4.1),
  and only then: a query chain runs in parallel only if every operation in
  it is pure (the purity gate, R-09-QUERY-14), and never observably
  differs from its sequential meaning (R-09-QUERY-8).
- **Compile-time evaluation.** Package-level constants may be initialised
  by pure functions, evaluated at compile time (§12.9).
- **Contracts and proof.** A `require`, `ensure` or `invariant` condition
  is pure (R-11-REQUIRE-4), so the fact the caller proves is the fact the
  callee assumes.
- **Keys and formatting.** A key projection is pure (R-06-HASH-8), so
  equality and ordering may be evaluated as often as a container needs.
- **Testability without mocking.** A pure function is fully determined by
  its arguments. No test harness, no fake clocks, no stub filesystems.

**Impure programs and reproducible runs.** Every rule above asks for
purity, so two classes of function serve the whole language. What an
impure program does is determined all the same: for a given capacity
(R-00-PURITY-7), the outcome and the writes of a single-task program
follow from its entry arguments and from the values its impure leaves
return to it (rationale 27, T3). A program that only writes therefore
behaves the same on every run, and a test may compare its output with
what was expected (rationale 30).

### 0.2.2 Tiers: Core and gateway

Purity (§0.2) classifies functions; a *tier* classifies the unit that
declares them, so that a program's imports show whether it can take
input from outside itself.

<!-- R-00-TIER-1, structural -->
Every unit is in one of two tiers. A unit is **Core tier** when all of
the following hold:

1. it declares no `is external` function (either form, R-16-CIF-2,
   R-16-CIF-3), no `callback`, no `is exported` function and no
   `is intrinsic` binding outside the allowlist of R-16-INTR-PURE-1;
2. it declares no `is separate` slot (§11.1.3);
3. it is not a gateway, and it does not `use` a gateway-tier unit.

Every other unit is **gateway tier**: a gateway, a provider
(§12.14), a package that declares `is separate` slots, and every package
that `use`s any of these. The tier is computed from these conditions and
recorded in the unit's interface, as purity is (R-00-PURITY-5); no
declaration states it. A package that mixes operations a Core unit may
hold with operations only a gateway-tier unit may hold is split into one
unit of each tier, the gateway-tier unit using the Core one.

<!-- R-00-TIER-2, normal -->
**Core is deterministic.** A program all of whose units are Core tier
runs as one task, the task and channel packages being gateway tier
(§13.0). It produces, for given entry arguments, the same results, the
same panics and the same outputs on every run and on every conforming
implementation. The outcomes that depend on the machine's capacity are
inputs with a defined result (an `AllocationFailure` is a defined outcome,
R-15-CAT-4), and floating point is reproducible (R-02-FLOAT-REPRO-1). Whatever
else depends on something outside the task — the operating system, a
clock, entropy, another task's timing, another process — is reached
through a gateway-tier unit and is input from outside the task, which is
the sense of "the outside world" in §16.

<!-- R-00-TIER-3, robust, E_CORE_TIER -->
**The standard library's Core packages.** Chapter 17 names the tier of
each standard-library package. A package named Core tier there that does
not compute as Core tier under R-00-TIER-1 is rejected with `E_CORE_TIER`,
naming the condition it fails. The standard library has no exemption from
R-16-EXT-1 or R-16-DISC-1: a standard-library `is external`,
`callback` or `is exported` declaration is legal only in a gateway, as in
any program.

<!-- R-00-TIER-4, normal -->
**How Core reaches the runtime.** A Core unit never binds a runtime
symbol by name. An operation whose meaning the language itself defines
(the collection operations and the operations of R-12-PROVIDED-1) is
*compiler-provided*: the unit declares
its signature, the chapter that defines it gives its meaning, and the
compiler lowers a call to the runtime's code. That code is Brava source
compiled with the rest of the runtime, never hand-written IR, and it is
proven like any Brava unit except where it uses the runtime-only
intrinsics of R-16-INTR-16, at which proof stops (R-00-VERIFY-9). Every
other Core function has a
Brava body, and that body is its definition: the body is proven like any
other (R-00-VERIFY-9), and an implementation that lowers a call to other
code must produce the same result for every input, the same panic, and the
same release effects. The set of compiler-provided operations is closed:
a new member is added by an edit to this specification, not by a unit
declaring one.

<!-- R-00-TIER-5, normal -->
**Hardware and raw memory stay out of Core.** `Hardware` types, raw
memory and the runtime-only intrinsics of R-16-INTR-16 are available to a
gateway (R-12-PRELUDE-5) and to the language runtime, which no program
names; a Core function that needs the speed of a raw loop is therefore a
Brava body over the safe collection operations, or a compiler-provided
operation. A correct Core function that is slower than a runtime kernel is
not a reason to move it out of Core.

*Non-normative status note.* The tiers are specified ahead of
the library, which does not conform yet. Counting `is external`
declarations in `standard_source/`: `Task` (6) and `Channel` (6) bind
runtime entry points by the short form and are gateway tier beside
`Concurrent` (§13.0); `Args` (4), `Clock` (1) and
`RuntimeCollections` (5) declare externals too; `Clock` and `Random` mix
Core operations with `is separate` slots and are to be split
(R-00-TIER-1); `Io`, `File`, `Net`, `Environment`, `Process`, `Shell` and `Concurrent`
are gateway tier by R-00-TIER-1. The `is intrinsic` bindings of `Math`,
`Parse`, `Bits` and `RuntimeCollections` use `brava.*` names
(`brava.math_*`, `brava.as_word`, `brava.ptr_add`, `brava.load_*`, …) that
R-16-INTR-PURE-1 does not list: the pure ones need allowlist entries and
the memory ones need a home in the runtime unit. Until each unit is
migrated, the compiler keeps the standard-library exemption in the
checker; the exemption list only shrinks, and `E_CORE_TIER` is enforced
for a package once it is migrated.

## 0.3 Immutability

<!-- R-00-IMMUT-1, robust, E_IMMUTABLE -->
All shared **data** in brava is immutable. This includes function parameters, group
and class members, collection contents, values sent through channels, and
package-level constants. The shared state that is not data is a named capability:
channel ends, `CancelToken` (a copy observes a cancel made through another copy;
synchronised, deliberate), and handles held by a gateway, whose aliasing is the
gateway author's discipline (§16.6.1). An immutable wrapper may carry a capability
whose behaviour changes; the immutability claim covers the wrapper's data only.

<!-- R-00-IMMUT-2, normal -->
Local variables inside functions may be reassigned — they are private scratch
work visible to nobody else.

<!-- R-00-IMMUT-3, normal -->
Values sent through channels cannot be modified by the sender after sending.
No defensive copying, no ownership transfer, no borrow checking. Concurrency
is safe by construction.

### 0.3.1 Mutable bindings

<!-- R-00-MUTABLE-17, normal -->
There is one model of mutation: a binding is rebound to a new value.
`mutable` never changes what a program computes, only how fast it runs.
A `mutable` binding means exactly what a plain binding means, and a
loan (rule 7) means copy-in/copy-out; what `mutable` adds is the right
to be lent (rule 7) and, on a collection or class, the in-place
guarantee of rule 2. Hence rewriting a correct program so
that every loan becomes an ordinary parameter returned as an extra
result and rebound by the caller, and deleting every other `mutable`,
leaves its results unchanged — only slower.

```brava
function route(grid: Grid, origin: Cell, goal: Cell) return Path
    require none
    ensure none
is
    mutable scores: Map(Cell, Scoring) = Map()
    mutable closed: Set(Cell) = Set()
    mutable open: PriorityQueue(Cell) = priority_queue()
    ...
    current: Cell = dequeue(mutable open)       # loan: element out, queue advanced
    closed = add(closed, current)               # rebinding, in place
    scores = put(scores, current, new_scoring)  # rebinding, in place
    open = enqueue(open, neighbour)             # rebinding, in place
    ...
end route
```

**Rules:**

<!-- R-00-MUTABLE-16, robust, E_DISCARDED_RESULT -->
1. **Meaning.** Every collection operation returns the new collection;
   discarding that result in statement position is a compile error.
   Mutation is rebinding — `items = append(items, item)`,
   `table = put(table, key, value)`, `members = add(members, item)` — so
   a bare `append(items, item)` would silently throw the computed result
   away. Write the rebind, or `_ = op(…)` to discard deliberately (e.g. to
   provoke a bounds panic). On a List, `items[index] = item` is the sugar
   for `items = set(items, index, item)`, Core's element store (§17.1.1);
   on a Map, `table[key] = value` is the sugar for
   `table = put(table, key, value)`. There are no paired persistent/mutating
   overloads (R-17-COLL-2).

<!-- R-00-MUTABLE-18, normal -->
2. **Guarantee.** On a `mutable` binding of collection, class or group type
   the compiler performs every rebinding in place, with no copy. This
   is safe because the binding is the sole holder of its value
   (rule 4): the binding takes its value as its own when it is bound —
   the value itself when nothing else holds it, else a copy. It is a
   guarantee, not a hint. The one other holder a `mutable` binding meets
   is the iterator of a `for` loop over it (R-10-LOOP-4), which keeps the
   value the loop walks: the first rebinding inside such a loop updates a
   copy, after which the binding is again its value's sole holder. A plain
   binding is also updated in place when, at run time, it holds its
   value's only reference (§17.1); that is an optimisation, never a
   promise.

   The guarantee covers a rebinding through any function, a Core
   operation or one the program declares: in `x = f(…, x, …)`, where
   an argument of the call is the binding's own value, the compiler
   hands that value to `f` as its sole holder, so whatever `f` builds
   from it is built in place, and `open = enqueue(open, neighbour)`
   costs what `enqueue(mutable open, neighbour)` costs. A call that names the binding in two arguments shares
   it, and the first update of either copies once. If `f` panics, the
   binding is dead in the handler that catches the panic, as a lent one
   is (rule 10).

   The guarantee reaches into the value:

   - *Taking the value.* A binding bound from another one at that one's
     last use (`mutable work: T = draft`, `draft` never read again)
     takes the value itself: nothing else holds it.
   - *An element rebuilt from itself.* `nodes[p] = Node(from nodes[p], …)`
     and `table[k] = append(table[k], v)` update the element in place
     while the container is its only holder and the container is solely
     held: the old element is dead after the store.
   - *A field rebuilt in a template.* `bag = Bag(from bag, items =
     append(bag.items, e))` updates the field's collection in place too:
     the class value is its only holder.
   - *A field taken out.* A collection field read out of a class value,
     changed and stored into the result is updated in place when the
     class value is solely held and that read is its last use (a value
     handed to `f` as its sole holder, its other fields read before);
     while the class value is still read after the field is taken out,
     both hold the collection and the first update copies it once.
   - *Not a borrow.* The binding's own value passed to the call or
     template that rebinds it (`x = f(…, x, …)`, `x = T(from x, …)`) is
     handed over, not borrowed: rule 5 does not apply to it, since the
     call's result replaces the binding and no other holder remains.

<!-- R-00-MUTABLE-9, robust -->
3. **Where allowed.** `mutable` may qualify a local variable, a function
   parameter, or a `with` binding (R-15-WITH-16), of any type. It is a
   compile error anywhere else: on group and class members, on
   package-level declarations, and outside a function body.

<!-- R-00-MUTABLE-13, normal -->
   **Value types.** On a binding of value type — a scalar, range
   subtype, `delta`, `digits`, `Byte`, `Boolean`, `enum`, a position
   (§2.13) or a group — `mutable` means one thing: the binding may be lent to a
   `mutable` parameter (rule 7), so that a callee updates the caller's
   variable. Reassigning a local never needs `mutable` (R-00-IMMUT-2);
   lending one always does, for every type, at all three sites
   (rule 7). A value is copied wherever it goes, so a value-type binding
   has no storage to share or to update in place: rules 2, 5 and 6 and
   the store, send, copy and return clauses of rule 4 do not apply to
   it, and assigning, storing, sending or returning it copies the value
   and leaves the binding live. The capture clause of rule 4 does apply:
   a nested function reads a captured variable when it is called
   (R-11-NEST-6), so one passed alongside a loan of the variable would
   observe it mid-loan. Rules 7 to 10 apply unchanged. A `String` is a `List(CodePoint)`
   (R-03-STRING-4): a collection here, as every List.

   ```brava
   function bump(mutable n: Tally)
       require n < Tally'last
       ensure  none
   is
       n = n + 1
   end bump

   total: Tally = 0           # plain local; reassigns freely
   total = total + 1
   mutable hits: Tally = 0    # lendable
   bump(mutable hits)         # loan: hits is 1 here
   snapshot: Tally = hits     # a copy; hits stays live
   bump(mutable total)        # compile error: total is not mutable
   ```

<!-- R-00-MUTABLE-4, robust, E_MUTABLE_ESCAPE -->
4. **No aliases.** A `mutable` binding is never shared. No `mutable`
   binding, of any type, may be captured by a nested function
   (R-11-NEST-7), a yield function or a query-chain predicate
   (R-11-YIELD-7, R-11-YIELD-9). One of collection or class type,
   moreover, may not be:

   - stored in a group, class or collection;
   - sent through a channel;
   - copied to another variable — an assignment from it is a move
     (rule 6).

   A store is any of: a group or class constructor, a collection
   literal, an operation that adds the binding to a collection
   (`append`, `put`, `insert`), and an assignment to a field or an
   element. It is refused for the binding itself; the binding is moved
   to a plain local first and that local is stored (rule 7).

<!-- R-00-MUTABLE-7, robust, E_MUTABLE_ESCAPE -->
   **Returning.** `return x` of a `mutable` local `x` hands it to the
   caller: a move (rule 6), and the binding's last use, so nothing can
   change the value afterwards. Each returned value of a multiple return
   moves the same way, so `return x, x` uses `x` after its move. The
   local must be live: one moved before, or dead after a panic during a
   loan (rule 10), cannot be returned. The value returned is the local
   itself; `return Bag(items = x)` stores it, which rule 4 governs
   wherever it appears, so move `x` to a plain local first
   (`kept: List(Small) = x`) and store that. A `mutable` parameter is
   not returned: the caller still owns it (rule 8). A `mutable` `with` binding is returned under R-15-WITH-4.

<!-- R-00-MUTABLE-21, robust, E_MUTABLE_ESCAPE -->
5. **Reading.** A `mutable` binding may be read like any other: in
   expressions, by indexing, and by passing it to an ordinary
   (non-`mutable`) parameter — `count(table)`, `table[key]`,
   `contains(table, key)`, `return Task.join_all(workers)`. Passing it
   to an ordinary parameter is a **read-only borrow**, like the borrow
   of a `Releasable` owner (R-15-WITH-17) and a nested function's
   capture of a `with` binding (R-11-NEST-8): the callee sees the
   binding's current value, the caller is suspended until the call
   returns, and the callee may not *retain* the value — return it,
   store it in a group, class or collection, send it through a channel,
   panic with it, or return or store a part of it that holds a
   collection or class (an element, field, slice, or an iterator or
   lazy query over it). Passing a `mutable` binding to a parameter that
   retains its argument is rejected with `E_MUTABLE_ESCAPE`. A value
   computed from the binding (`count(table)`, a scalar element, a new
   collection built from it) is not a part of it and is free. So no
   reader keeps the value past the call, and the in-place guarantee
   (rule 2) holds without exception: rebinding a `mutable` binding never
   copies.

<!-- R-00-MUTABLE-22, normal -->
   Whether a function retains a parameter is inferred from its body —
   directly (returning or storing it or a part of it, handing it to
   another holder: a channel or callback message, `send`, `try_send` or
   `respond`, or a task's argument pack, `Task.start` / `Task.detach`;
   or building a collection that holds it and returning or storing that;
   the grown copy of a borrowed collection, `append(items, x)`, holds
   `items` only when its elements are themselves collections or classes,
   since a list of scalars is copied with its elements and shares no
   storage with its source),
   or by passing it to a parameter that retains — by the
   checker, once, when the unit that declares the function is compiled.
   Retention is part of the function's interface, like its panic set and
   purity: the unit's `.bravai` records, for each function, the
   parameters it retains (R-12-MULTIFILE-9), and a caller in another
   unit is checked against that record, whether the unit is read from
   its source or from its interface. Functions that call one another
   in a cycle retain a parameter exactly when some path through the
   cycle reaches a retaining use of it: the least solution, found by
   starting from "retains nothing" and growing until nothing changes.
   Retention is an aliasing fact, not an ownership
   one: the callee still borrows its arguments for the call (every
   callable borrows its arguments and returns its result owned), and
   what it keeps it keeps as a shared reference. A
   call through a function parameter takes the passed function's
   record at each call site (as for panic sets, R-00-PURITY-5); a call
   through any other function value counts every parameter as
   retaining: function types carry purity and panic sets but not
   retention (R-11-FNTYPE-4). An `is external` function retains no parameter: what a
   gateway does with a collection or class argument after the call is
   outside what the check can see, and keeping one is against the
   gateway's discipline (§16.6). An `is separate` slot counts every
   collection or class parameter as retaining: the caller cannot see which
   provider is bound, so it assumes the worst, and every provider is safe
   under that assumption.

   ```brava
   function keep(names: List(Name)) return List(Name)   # retains names
       require none
       ensure  none
   is
       return names
   end keep

   mutable roster: List(Name) = List()
   ...
   size: Size = count(roster)        # borrow: count does not retain
   copy: List(Name) = keep(roster)   # compile error: keep retains its argument
   ```

<!-- R-00-MUTABLE-23, robust, E_MUTABLE_ESCAPE -->
   A binding lent to a `mutable` parameter appears in no other argument
   position of the same call: not again as a loan (R-00-MUTABLE-11), not
   as an ordinary argument, and not as a field or element that carries
   a collection or class reference taken from it. This includes a group,
   optional, or union value when a component can carry such a reference.
   Scalar-only group fields or elements may be passed by value.
   The loan is copy-in/copy-out in meaning,
   so a second argument naming the binding would hold the value at the
   call, while the in-place implementation lets the callee update it
   under that argument. A value computed from the binding (`count(work)`,
   a scalar element, a new collection) is free: it is evaluated before
   the call. When the callee needs a value derived from the binding,
   compute it before the call.

<!-- R-00-MUTABLE-6, robust, E_MUTABLE_ESCAPE -->
6. **Moving out.** For a `mutable` local of collection or class type,
   `result: T = table` (or
   `result = table` to an existing `result`) is a move: a zero-cost
   ownership transfer, not a deep copy. `table` is dead afterwards; any
   later use of `table` is a compile error.

   ```brava
   mutable buffer: List(Byte) = List()
   ...  # fill buffer by rebinding and loans
   result: List(Byte) = buffer   # move out; buffer is dead
   return result
   ```

<!-- R-00-MUTABLE-5, normal -->
7. **Loans.** A `mutable` binding may be passed to a parameter declared
   `mutable`. The loan is in/out: copy-in/copy-out in meaning, in place
   in implementation. During the call the caller's binding is suspended
   — it cannot be read or written until the callee returns. After the
   call it holds the callee's final value. Advancing an iterator is the
   standard loan: `next(mutable it)` (§6.4.1), which a `for` loop
   performs for you (§10.3).

   ```brava
   function apply_velocity(mutable entities: List(Entity), dt: Seconds)
       require none
       ensure  none
   # caller:
   apply_velocity(mutable entities, DT)   # entities is on loan
   # entities holds the updated list here
   ```

<!-- R-00-MUTABLE-15, robust, E_MUTABLE_LOAN_MISMATCH -->
   The loan is explicit and symmetric across three sites: the caller's
   `mutable` binding, the `mutable` qualifier on the call-site argument,
   and the `mutable` parameter. A `mutable` argument requires a
   `mutable` parameter and a `mutable` binding to supply it; a `mutable`
   parameter requires a `mutable` argument; any mismatch — a `mutable`
   argument to a plain parameter, a bare argument to a `mutable`
   parameter, or a `mutable` argument that is not a `mutable` binding —
   is a compile error. (A bare `mutable` binding passed to a plain
   parameter is a read, rule 5, not a mismatch.) A binding lent with
   `mutable` appears in no other argument of the same call, as a loan, a
   plain borrow or a part of it (`E_MUTABLE_LOAN_MISMATCH`): the callee reads
   the old value through the borrow, and an in-place update would show it the
   new one.

   ```brava
   mutable scratch: List(Byte) = List()
   fill(mutable scratch)        # loan: mutable at all three sites
   fill(scratch)                # compile error: bare arg, mutable param
   ```

<!-- R-00-MUTABLE-11, robust, E_MUTABLE_ESCAPE -->
   At a call site, the same `mutable` binding must not appear as two
   separate `mutable` arguments. This prevents aliasing inside the
   callee:

   ```brava
   mutable my_account: Account = ...
   transfer(mutable my_account, mutable my_account)  # compile error
   ```

   Distinct `mutable` bindings may be passed to the same call.

<!-- R-00-MUTABLE-19, robust, E_MUTABLE_ESCAPE -->
8. **Inside the callee.** A `mutable` parameter may be rebound and obeys
   rule 4; its final value returns to the caller. One of collection or
   class type may not be moved out (`result = p`, `return p`); one of
   value type is copied by either (rule 3), and still returns its final
   value.

<!-- R-00-MUTABLE-8, normal -->
9. **Purity.** `mutable` does not affect the purity of the function.
   Mutable bindings are private scratch work, invisible to the outside
   world. A function that uses them and reaches no impure leaf
   (R-00-PURITY-1) is still pure. Yield functions take no `mutable` parameters (R-11-YIELD-7).

<!-- R-00-MUTABLE-20, robust, E_MUTABLE_READ_AFTER_PANIC -->
10. **Panics during a loan.** A `mutable` binding lent (rule 7), or
    rebound from a call that takes its own value (rule 2), inside
    the body of a `try`, or of a `with` that has a `when panic` handler,
    is dead from the start of the handler and after the construct, until
    it is reassigned. Copy-in/copy-out says a callee that panics leaves
    the caller's binding unchanged, but the in-place implementation may
    have half-updated it; forbidding the read closes the gap. The rule
    applies to every panic such a construct can recover. A dead `mutable`
    parameter must be reassigned on every path before the function
    returns, since its value goes back to the caller (rule 8). A dead
    `with` binding cannot be reassigned (R-15-WITH-16); it is still
    released by its `with`.

    ```brava
    mutable scores: Map(Cell, Scoring) = Map()
    try
        relax(mutable scores, edge)
    when panic(e)
        log("relax failed")      # scores may not be read here
    end try
    scores = Map()               # reassigned: live again
    ```

## 0.4 Performance as a compiler responsibility

<!-- R-00-PERF-1, structural -->
The compiler and runtime make all representation and scheduling decisions.
This includes but is not limited to:

- Choosing memory layouts for groups and collections
- Deciding whether to copy or share immutable values
- Passing small types by value and large types by pointer internally
- Scheduling spawned tasks across OS threads
- Multiplexing blocked I/O operations via OS facilities

<!-- R-00-PERF-3, normal -->
**Shared reference counts are thread-safe.** Immutable values cross
tasks — over channels and through the task-state snapshot (§13.2.5),
which is a reference-count increment, not a copy. Every reference count
that may be shared between tasks is updated atomically. Plain counts
for values the compiler proves task-local, and biased reference
counting, are permitted optimisations: they are unobservable
(R-00-REPR-1). Reference counting stays compiler-managed and leak-free
without a collector: the compiler inserts every count change, and
references are immutable, so cycles cannot be built (§8.6.1).

<!-- R-00-PERF-4, normal -->
**Release is bounded.** Dropping the last reference to a large
structure does not free it all at once: release work is bounded per
operation (for example, frees are deferred and a fixed amount of
release work is done at each allocation). The bound is published with
the runtime's worst-case timing figures. This holds for every program, with one stated exception: releasing a value that
holds channel ends (a list of `Receiver`s, say) closes each end it holds and
drops what those channels buffered, so its work is linear in the number of ends
it holds. Closure is visible at the drop; the exception is bounded by the
value's own size, not by the program. It benefits a controller's deadline, a game's frame time and a
server's tail latency alike.

*Non-normative status note.* The published bound of the current
runtime: a drop does a
fixed amount of work — a count update, then the free of a value that
holds no references, or the push of the dead value onto the running
thread's release queue (an intrusive list through the value's own dead
count word, which allocates nothing and cannot overflow) followed by *k*
release steps, with *k* = 2. A step gives back one queued value's
direct references (a number fixed by its type, each by a drop as above,
which queues rather than walks on) or one slot of a queued collection,
whose length word is the cursor. An allocation of *n* bytes first does
at most *k* + ⌊*n*/8⌋ release steps. One exception: a value that is, or
can hold, a channel end is released whole at its last drop, because
dropping a channel's last end is observable (R-13-CLIFE-2), still
iteratively through the queue. That drop is not constant-time: its work is linear
in the number of ends the value holds, and the figures below do not apply to it
(the fixture `R-13-CLIFE-7/run_release_many_ends_iterative` drops a
List of 100,000 receive ends and a chain of 20,000 nested holders, with the stack
flat). Release work thus
keeps pace with allocation, so the storage awaiting release stays
bounded (R-00-PERF-6). The queue is drained fully when a task ends, when
a worker thread goes idle and when the program ends. No release walks a
structure recursively: a chain or a nesting of any depth is released in
queue steps and never exhausts the stack. Measured: the drop of a
List of one million counted elements takes 1–2 µs (releasing it all at
once takes 5.4–6.0 ms).

<!-- R-00-PERF-6, normal -->
**Reclamation on every path.** The storage of a value is released when
its last holder drops it (R-00-PERF-3). A frame left by a panic drops
what it held, as a frame left by a return does, so the storage a
program holds does not grow with the number of panics it has recovered
from. Release work may be deferred within the bound of R-00-PERF-4, and
the storage awaiting release is bounded by it.

*Non-normative status note.* The current implementation releases
nothing when a panic leaves a frame, and on panic-free paths some heap
strings, integer boxes and replaced elements outlive their collections.

<!-- R-00-PERF-5, normal -->
**Memory disciplines.** The language and its memory model are the same
for every program; a program declares in its build manifest which
allocation discipline it takes (§14.5): *Unrestricted* (the default —
allocation anywhere; `AllocationFailure` is a resource panic in the
allocating task) or *Static*, the certified no-allocation profile
(allocation at start-up only, so `AllocationFailure` cannot occur in
the steady state).

### 0.4.1 CPU parallelism

<!-- R-00-PERF-2, normal -->
A pure function applied over a collection is embarrassingly parallel. The
runtime may parallelise such operations across CPU cores without any change
to the source code. The programmer writes a sequential query chain; the
runtime decides whether to execute it on one core or many, under the
rules of §9.6.6 (R-09-QUERY-8, R-09-QUERY-14..17): the parallel run is
indistinguishable from the sequential one except for resource panics.

## 0.5 Value domains and operator semantics

Every type in brava has an **abstract value domain** — the mathematical
set its values denote, independent of machine representation. Operators
are defined as functions over these domains. The compiler may choose any
representation whose decoded value agrees with the abstract result
(§0.5.3).

This section fixes what operators *compute*. Chapter 1 fixes their
spelling and precedence; chapter 9 fixes their evaluation order; chapter
6 defines the Equatable and Comparable contracts this section refers to.

It denotes the arithmetic, comparison, equality and boolean operators.
The sequence, indexing, range, reference and attribute operators (`&`,
`[]`, `..`, `@`, `?`, `'`) are denoted where they are introduced
(§3, §8, §9, §17).

### 0.5.1 Value domains

<!-- R-00-DOMAIN-1, structural -->
Each built-in type-class denotes the following abstract domain. A value
of a type is an element of that type's domain.

| Type-class | Abstract domain |
|---|---|
| Integer, range subtype | the mathematical integers (unbounded, exact) |
| Exact real | the decimal rationals (§0.6) |
| Approximate real | the reals, held approximately (§0.6, §2.4.2) |
| Enumeration | its set of literals, in declaration order |
| Boolean | the two-element set `{TRUE, FALSE}` |
| String | `List(CodePoint)`: the finite sequences of Unicode code points (R-03-STRING-4) |
| Group | the product of its members' domains (a record) |
| Union type | the tagged union of its variant domains |
| Class | the domain defined by the class's declaration (§7) |
| Reference `@T` | a value of `T`, or the absent value `NONE` (§8) |

A range subtype shares the integer domain but constrains the permitted
subset to its declared bounds (§2).

### 0.5.2 Operator denotation

<!-- R-00-SEM_ARITH-1, normal -->
On integer and range operands, `+`, `-`, `*` and `**` denote addition,
subtraction, multiplication and exponentiation on the mathematical
integers. The result is the exact mathematical value; it is then range-
checked and narrowed to storage as specified in §2 (an out-of-range
result would be a `RangeOverflow`, a logic panic: the binding must be
proven in range, R-00-VERIFY-4). Real arithmetic is denoted in §0.6.

```brava
type Tally is 0..1000
first: Tally = 2
second: Tally = 2
# first + second == 4 is guaranteed by R-00-SEM_ARITH-1
```

<!-- R-00-SEM_ORDER-1, normal -->
`<` denotes the standard strict ordering of the operand type's domain:
numeric order for integers and reals, declaration order for
enumerations, lexicographic order by code point for strings. `<` is the
single order primitive (§6, Comparable).

<!-- R-00-SEM_ORDER-2, normal -->
The remaining order operators derive from `<` alone, never from
equality:

- `a > b`  is  `b < a`
- `a <= b` is  `not (b < a)`
- `a >= b` is  `not (a < b)`

This derivation holds for every Comparable type whether or not it is
also Equatable (§6.4.3). In particular, `<=` and `>=` on approximate
reals are defined without reference to `==`, which is why they remain
available where `==` is forbidden.

<!-- R-00-SEM_EQ-1, normal -->
`==` denotes the equality relation of the operand type. For a built-in
primitive this is value equality on its domain: equal integers, the same
enumeration literal, the same Boolean, identical code-point sequences for
strings (no normalisation or case folding — see §3). For a programmer
type it is the relation defined by Equatable (§6). `==` is the single
equality primitive.

<!-- R-00-SEM_EQ-2, normal -->
`<>` derives from `==`: `a <> b` is `not (a == b)`. Neither `==` nor
`<>` is defined on approximate reals (§2.4.2; compare with a tolerance, R-02-FLOAT-2) nor
on references `@T` (§8 — test existence with `?`, not equality to
`NONE`).

<!-- R-00-SEM_COMPOSE-1, normal -->
Composite types introduce no new primitive comparisons; their operators
lift from their components. For a group, `==`/`<>` compare members
pairwise and `<` orders lexicographically over the `Comparable` field
list (§4, R-04-CONTRACT-5/6). A union whose members are all Equatable
has derived equality: same member and equal payload (R-05-CONTRACT-3);
brava generates no ordering for a union, because there is no sensible
cross-variant ordering (§5). For class types, equality and ordering
are derived from the class's `equality_key` and `order_key`
projections (§6.4.2); a class never writes `==` or `<` by hand.

<!-- R-00-SEM_BOOL-1, normal -->
The boolean operators denote these truth functions. Evaluation order and
short-circuiting are specified in §9.3; this table fixes only the
results.

| a | b | `not a` | `a and b` | `a or b` | `a xor b` |
|---|---|---|---|---|---|
| TRUE | TRUE | FALSE | TRUE | TRUE | FALSE |
| TRUE | FALSE | FALSE | FALSE | TRUE | TRUE |
| FALSE | TRUE | TRUE | FALSE | TRUE | TRUE |
| FALSE | FALSE | TRUE | FALSE | FALSE | FALSE |

### 0.5.3 Representation correctness

<!-- R-00-REPR-1, structural -->
The compiler may use any machine representation for a value provided
every operator result decodes to the abstract value defined in §0.5.2.
The representation is unobservable; only the decoded value is normative.
This is the general statement of the freedom §0.6 grants for exact
decimals (any representation that yields results identical to decimal
arithmetic is permitted) and §2.4.2 grants for approximate reals.

<!-- R-00-REPR-2, structural -->
**Values have no storage identity.** No program can tell whether two
bindings, fields, elements or messages that hold equal values share
storage or hold copies, or where a value is stored. The compiler may
hold a value inline in its holder (a binding, a field, a collection's
slot, a channel's buffer, registers) or as a reference to shared
storage, and may change between these forms at any point. A `Releasable`
value is moved and released as R-15-WITH-3 and R-15-WITH-4 say, in
either form.

### 0.5.4 Positions and indexing

Brava distinguishes a **position** ("which element / where") from a
**distance** ("how far / how many"). The two have different bases, and the
distinction is what makes every indexing surface unambiguous.

<!-- R-00-INDEX-1, normal -->
**Positions are 1-based.** The first element of a List or String is at
index `1`, the last at index `count`; index `0` (and any index
below `1` or above the element count) is an `IndexOutOfRange`, a logic
panic that each access must be proven free of (R-00-VERIFY-4). This
1-based convention governs every positional surface: List and String
subscripts `s[i]`, contiguous slices `slice(s, lo..hi)`, the selection
`s.at(List(p1, p2, ...))`, enum ordinals (`Variant'ordinal`,
`Discrete.ordinal`), Parse/Match positions (`position(m)`, line, column),
and the index arguments and results of the named accessors `get`,
`insert`, `remove`, and `index_of`. The valid positions of a list
bound to `xs` form a type of their own, `Position(xs)` (§2.13). A search that finds nothing returns
`NONE`, never `0` — `0` is not a valid position, so `index_of` cannot
confuse "found at the start" with "not found". The 1-based→0-based
conversion to the implementation's storage happens exactly **once**, at
the language boundary; user code never sees the bias.

```brava
xs: List(Quantity) = List(10, 20, 30)
# xs[1] == 10, xs[3] == 30, xs[0] is rejected (E_UNPROVEN)
# index_of(xs, 20) == 2          (1-based, an @Position(xs), R-02-POS-3)
# insert(xs, 1, 5) == List(5, 10, 20, 30)   (insert before position 1)
# for i in xs'range: i is a Position(xs) and xs[i] needs no proof
# get(xs, 0) == NONE, get(xs, 3) == 30
```

<!-- R-00-INDEX-2, normal -->
**Distances are 0-based.** A distance counts how far one point is from
another and starts at `0`: byte offsets (`TextPosition.offset`, the `offset`
argument of byte-level readers), bit positions, addresses, and the
value-space of a range type (`type Index is 0..999` describes the *values*
a variable may hold, not positions in a sequence). A distance never
indexes a sequence directly; when a 0-based offset must address a 1-based
sequence, the `+ 1` to convert offset to position is applied at that
subscript, the same single-boundary discipline R-00-INDEX-1 requires.

The discriminator for any new surface: *which / where* → 1-based (a
position); *how far / how many* → 0-based (a distance).


## 0.6 Decimal and approximate arithmetic

<!-- R-00-DECIMAL-1, normal -->
Real types come in two flavours (§2.4). An exact-decimal type
(`delta D a..b`) holds decimal values exactly at the precision `D`. The
compiler may use any internal representation that produces results
identical to decimal arithmetic.

```brava
type Currency is delta 0.01 0.0..999_999.0
first: Currency = 0.10
second: Currency = 0.20
# first + second == 0.30 is guaranteed
```

<!-- R-00-DECIMAL-2, normal -->
An approximate type (`digits N a..b`) is IEEE 754 binary floating point
providing at least `N` decimal digits of precision (§2.4.2).
Approximate types do not guarantee exact decimal equality; no stored
approximate value is NaN, ±∞ or `-0.0` (§2.4.2).

```brava
type Coordinate is digits 6 -1e38..1e38
```

<!-- R-00-DECIMAL-3, robust -->
See §2.4.2 for approximate semantics and the `==`/`<>` prohibition.
Exact and approximate types cannot be mixed, and never convert
directly into one another (§2.4.1, R-02-FLOAT-DELTA-CONV-2).

<!-- R-00-REALPOW-1, normal -->
`**` (exponentiation) is defined on all three numeric families, each by
the arithmetic of its family:

- **Integer and range operands**: exact integer exponentiation
  (R-00-SEM_ARITH-1); `a ** 0` is `1`, `0 ** 0` included. The exponent
  is a natural number: a negative exponent has no integer power, and
  would be a `RangeOverflow`, a logic panic, so an exponent computed at
  run time is proven non-negative at the site (R-00-VERIFY-4,
  `E_UNPROVEN`); a literal exponent is non-negative by its text.
- **Approximate (`digits`) base**: `base ** exponent` is
  `Math.power(base, exponent)` (§17.4), in every respect. The exponent is
  an `Integral` value (an integer literal included) or a value of the
  base's type `T`; the result has type `T`. The result is the exact real
  power, approximated within `2^-140` (relative) and rounded once, to
  nearest with ties to even, at `T`'s precision (R-17-MATH-12,
  R-17-MATH-14, R-17-MATH-15) — one rounding, never a chain of rounded
  multiplications. The domain is `Math.power`'s
  `require`, proven at the site like any obligation (R-17-MATH-4,
  `E_UNPROVEN`): with an `Integral` exponent `n`, `base <> 0.0 or n > 0`;
  with a `T` exponent, `base > 0.0`; and its overflow bound,
  `exponent * ln(base) <= 709.78271289338` (`n * ln(abs(base))` for an
  `Integral` exponent; §17.4: exp's bound less
  the two roundings of the clause, so the exact power is below the
  overflow threshold), stated without
  an operation that can overflow (R-02-FLOAT-CEILING): the product for
  `|exponent| <= 1.0e305`, past it `ln(base) <= 709.78271289338 / exponent`
  (`>=` for a negative exponent), the same condition on every finite
  argument.
  An admitted power is therefore never NaN (R-02-FLOAT-NAN). A power whose
  worst case could overflow the format is rejected with `E_FLOAT_CEILING`
  (R-02-FLOAT-CEILING), and the bound result is proven in `T`'s range
  (R-02-FLOAT-INF).
- **Exact-decimal (`delta D`, `D = 10^-K`) base**: the exponent is a
  non-negative integer literal `n` (R-00-REALPOW-2), and `base ** n` is
  the exact rational power, a decimal with `n·K` places: it stays within
  the decimal-rational domain (R-00-DOMAIN-1). The partial products are
  exact intermediates (R-02-ARITH-5), so no partial product is rounded or
  range-checked. For `n = 0` (the value `1`) and `n = 1` (the base) the
  power is exact at the base's precision and binds like any value of the
  base type. For `n >= 2` the power has more places than `D`
  (`Money(0.15) ** 2` is `0.0225` under `delta 0.01`), so, exactly like a
  product of two delta values (R-02-DELTA-3), it names its destination
  precision and its rounding mode: it appears only as the first argument
  of `round(..., to = T, mode = m)`, which rounds the exact power once, and
  anywhere else it is rejected with `E_DELTA_BINARY_RESULT_PRECISION`. The
  rounded value is proven in `T`'s range where it is bound
  (R-02-DELTA-OVERFLOW). The exact power is evaluated in 256-bit
  arithmetic, the width of every exact delta product: a power whose worst
  case, `(max |base| · 10^K) ** n` over the base type's declared bounds,
  needs more than 255 bits is rejected with `E_INTEGER_CEILING`
  (R-02-INT_RANGE-5); the remedy is a narrower base type or a split of
  the power into rounded factors.
  A power whose base is a literal is a static expression, folded
  exactly (R-02-NAMEDNUM-1): when the folded power is exact at the base
  type's precision (`2.0 ** 3` under `delta 0.01`) it binds directly;
  otherwise it is rounded like any other delta power.

```brava
type Money is delta 0.01 0.0..999_999.0
type Coord is digits 15 -1.0e6..1.0e6
rate: Money = 0.15
sq: Money = round(rate ** 2, to = Money, mode = HalfEven)   # 0.0225 -> 0.02
one: Money = rate ** 0                                        # 1.00, exact
c: Coord = Coord(2.0) ** 3                                    # 8.0, Integral exponent
r: Coord = Coord(2.0) ** Coord(0.5)                           # sqrt(2), base > 0
# rate ** 2 bound directly: E_DELTA_BINARY_RESULT_PRECISION
# x ** y with x: Coord unconstrained: E_UNPROVEN (x may be negative)
```

<!-- R-00-REALPOW-2, robust, E_DECIMAL_FRACTIONAL_EXPONENT -->
Exponentiation of an exact-decimal (`delta`) base requires a
non-negative integer-literal exponent. A fractional, `digits`/`delta`,
negative, or non-constant exponent has no exact decimal result (e.g.
`Money(2.00) ** Money(0.50)` is √2, irrational) and is rejected at
compile time with `E_DECIMAL_FRACTIONAL_EXPONENT`. Approximate real
exponentiation, which admits any real exponent, is the route for
non-integer powers.


## 0.7 Statement boundaries

<!-- R-00-STMT_BOUND-1, normal -->
Brava has no semicolons. The lexer inserts implicit statement terminators
based on the last token of each line. If the last token could end a
statement (identifier, literal, `)`, `]`, `end`, `TRUE`, `FALSE`,
`NONE`), a terminator is inserted. If the last token cannot end a
statement (operator, comma, `(`, `[`, keyword that begins a clause),
no terminator is inserted and the next line continues the statement.

<!-- R-00-STMT_BOUND-2, robust, E_STMT_LEADING_OP -->
This means multi-line expressions must place the continuation operator
at the **end** of the line, not the start of the next line:

```brava
# correct: operator at end of line
total: Price = base_price +
    tax +
    shipping

# incorrect: operator at start of next line — parsed as three statements
total = base_price
    + tax
    + shipping
```

The same rule applies to `and`, `or`, `&`, `.`, comparison operators,
and all other infix operators.

## 0.8 Native code in the Brava process

<!-- R-00-NOC-1, structural -->
The compiler front end and runtime ship without C, C++, or assembly
implementation code. The LLVM code generator and linker run as
separate tools. Qualification and verification tools may be written
in any language and run in separate processes whose results are
consumed as data.

Application-supplied foreign code must run in a separate process with
its own program image and address space.
A Brava executable must neither link such code into the executable nor
load it at run time, including through a host interface. An application
may ship a foreign component as a separate executable. The Brava
application communicates with that component through a gateway over
interprocess communication (IPC). Direct calls to foreign
code are permitted only at specified host operating system interfaces
under R-16-CIF-1 and the trust premise in R-16-TRUST-1.

## 0.9 Examples in this specification

<!-- R-00-EXAMPLES-1, normal -->
**`use` lines in examples.** A code fragment — a declaration or a few
statements shown to illustrate a rule — may omit the `use` lines its
names need (`use Panic` for `Panic.X` or `PanicRecord`, `use Memory`
for `@T`, `use Collections`, …); the surrounding text names the
package. A complete program — one that declares `main` — shows every
`use` line it needs and is valid as written. The rules on `use`
themselves (R-12-USE-5, R-12-PRELUDE-*) are unaffected: in real source
every package other than `Core` is named by a `use` line.

## 0.10 Hostile input

<!-- R-00-INPUT-1, normal -->
**No input is trusted.** Every value that enters a program from outside
it is maximally malicious: bytes from a network peer, a file, standard
input, the command line, the environment, a clock, a time-zone file, an
operating-system answer, and anything a gateway returns (R-16-TRUST-1
fixes what a gateway may be assumed to do; the library still validates
what it consumes). Data has no trust property. A precondition is
*proven* by the program (R-00-VERIFY-4) or *validated* by a check that
returns `Result` or `@T`; a standard-library function whose failure
input can trigger returns `Result` or `@T`, never panics (R-15-RESULT-1).
A logic panic reachable from input is a defect, and an accepted program
has none (R-00-VERIFY-2).

<!-- R-00-INPUT-2, normal -->
**The adversary.** The premise of R-00-INPUT-1 is the strongest one: the
adversary knows the complete source, this specification and every limit
in it, and chooses inputs to hit the worst case; it is adaptive (it sees
every response and error text and tunes the next input to them); it
controls values, lengths, encodings, ordering, fragmentation, repetition
and timing, and in a concurrent program the interleaving of its own
requests; and it aims at any of: a crash or logic panic, a hang,
exhaustion of memory, stack, descriptors or processor time, state
corruption, a wrong result that is accepted, and a leak through timing or
error text. A pure function computes the same result from the same arguments
(R-00-PURITY-2), so no secret random seed is available to a pure
structure: the defence is a bound that holds for every input.

<!-- R-00-INPUT-3, normal -->
**Worst-case cost and fixed limits.** Every standard-library operation
that consumes input states its worst-case time and space as a function
of the input size, and that worst case is linear in the input size
unless its section states and justifies a larger bound. An operation
that is super-linear on adversarial input is a defect, however fast it
is on average. Every package that parses or decodes input states a
**limit** for each of: nesting depth, length, and count (elements,
attributes, records, errors recorded). A limit is a documented constant
of the package, not a value the input supplies, and exceeding it has a
defined outcome: `Err` for an operation that returns `Result`, a
recorded error for a parser that records errors (R-00-INPUT-4), a
defined panic otherwise. Memory is sized only after the length has been
checked against its limit. A resource panic (`AllocationFailure`,
`StackExhausted`) is the outcome of a program that runs out of a
resource it asked for, never the way a limit is enforced. Each limit
has a fixture that exceeds it.

<!-- R-00-INPUT-4, normal -->
**No silent acceptance.** A parser that records an error and continues
bounds the errors it records and the work it does per input byte, so
that a hostile document costs at most a fixed multiple of its length.
Input that is malformed or over a limit is never accepted as if it were
valid: it is an `Err`, or it yields a recorded error of severity Error.
(Duplicate and ambiguous input is settled by R-00-INPUT-5.)

<!-- R-00-INPUT-5, normal -->
**One spelling, one value.** Where two spellings denote one value (letter
case, Unicode normalisation, number forms, an overlong or otherwise
non-canonical encoding, duplicate keys), the section for the operation
states the rule, and the operation either rejects the non-canonical
spelling with `Err` or maps every spelling to one defined value. A
duplicate or ambiguous input has `Err` or one defined winner. The empty
input, the maximum length and every boundary of every range are
accepted or rejected by a stated rule.

<!-- R-00-INPUT-6, normal -->
**Fragmentation, replay and check-then-use.** An incremental parser or
decoder returns the same result for every partition of its input. A
duplicated, reordered or truncated message is `Err` or has one defined
effect. A value that was validated is used from the validated copy; a
value read again from outside the program after validation (a file, an
environment variable, a clock, a gateway answer) is validated again.

<!-- R-00-INPUT-7, normal -->
**Error text and timing.** An error reason is a fixed string, or is built
from a bounded, escaped excerpt of the input; it never exposes internal
state. A comparison of secret data takes time independent of the data
(`Hash.constant_time_equal`, `Crypto.constant_time_select`), and so does
every other path that decides authenticity.

*Non-normative status note.* The per-package limits that R-00-INPUT-3
requires are not yet stated for every package; a
package whose section states no limit yet is a known gap, listed in
[`docs/tightness.md`](../tightness.md) row 6.
