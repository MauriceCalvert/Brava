# 15. Rejected alternatives

Brava is defined as much by what it excludes as by what it includes.
Each feature below is a serious candidate, and each is rejected because
it violates a core principle: verifiability, visible control flow,
deterministic performance, or the rule that features must earn their
place. This chapter catalogues the rejections, the reasoning, and what
Brava provides instead.

The chapter is organised by theme. Rejections of features from other
languages sit alongside rejections of shapes particular to Brava.


## 1. Rejections from general language design

These are features present in mainstream languages that Brava
deliberately leaves out.


### 1.1 Closures and full lambdas

**The feature.** First-class anonymous functions that capture variables
from their enclosing scope. The standard mechanism in JavaScript, Python,
Rust, and Swift for configured callbacks — a comparison function that
uses a runtime weight, an event handler that remembers its context.

**Why proposed.** Closures are the most ergonomic way to pass behaviour
with context. A sort-by-weighted-score is one line.

**Why rejected.** Closures that escape their defining scope break purity
tracking. If a function captures a mutable local and is passed to another
task, the compiler can no longer verify that the mutable variable does
not escape. The call graph becomes invisible: a closure stored in a data
structure can be invoked anywhere, at any time, making it impossible to
prove purity, absence of aliasing, or absence of concurrent modification.

**What Brava does instead.** Nested functions exist (Chapter 05 §6) but
cannot escape. They may read enclosing parameters and locals but cannot
be returned, stored, or sent through a channel. For cases that would
traditionally use closures, Brava offers two patterns: pre-compute the
derived value into a projection row, or use a class whose fields hold
the captured state explicitly (the strategy pattern, but written out).

```brava
# Pre-computation
weighted: List(WeightedStudent) = students
    .select(WeightedStudent(
        student = student,
        weighted_score = score * weight))
    .order_by(weighted_score)

# Strategy
class WeightedComparator is
public
    function less(c: WeightedComparator, a: Student, b: Student)
        return Boolean
        require none
        ensure  none
    is ...
private
    weight: Weight
end WeightedComparator
```


### 1.2 Inheritance

**The feature.** Single or multiple class inheritance, where a subclass
extends a superclass and inherits its fields and methods.

**Why proposed.** Inheritance is the dominant reuse mechanism in Java,
C++, C#, and Python. It is what most programmers reach for first when
two types share behaviour.

**Why rejected.** Inheritance conflates code reuse and polymorphism. It
creates invisible coupling — a change to a base class silently alters
every subclass. It encourages deep hierarchies where the behaviour of a
method depends on which level overrides it. The fragile base class
problem is well documented and unsolved.

**What Brava does instead.** Code reuse is achieved through composition
— a class contains an instance of another class and delegates. Polymorphism
is achieved through contracts — unrelated types satisfy the same contract.
Both mechanisms are explicit and independent.


### 1.3 Higher-kinded generics

**The feature.** Higher-kinded types, associated types, generic
specialisation, conditional conformance, and the rest of the generics
machinery found in Rust, Haskell, or advanced C++ templates.

**Why proposed.** Advanced generics enable highly abstract libraries —
a monad type class, a generic serialisation framework, a type-level
state machine.

**Why rejected.** Brava's type parameters are deliberately simple:
`List(T)`, `Map(K, V)`, `Result(T, E)`. Parameters may be
constrained by a contract. This covers the real-world cases: generic
containers, generic algorithms, generic error handling. The advanced
machinery adds complexity to the type system, to error messages, and to
compile times without serving Brava's audience. If the abstraction
cannot be expressed with `T implements Comparable`, it is restructured
or handled through union types.


### 1.4 Shared mutable state

**The feature.** Mutable variables, objects, or memory regions
accessible from multiple concurrent tasks — mutexes, locks, atomic
variables, `synchronized` blocks.

**Why proposed.** Shared mutable state is the default concurrency model
in C, C++, Java, and C#. It is familiar, and for some patterns
(counters, caches) it appears simpler than message passing.

**Why rejected.** Shared mutable state is the single largest source of
concurrency bugs: data races, deadlocks, priority inversion, torn reads.
Correct use requires discipline that no compiler can verify in general.
Brava's foundational rule — all shared state is immutable — eliminates
these bugs by construction. Mutable locals exist but cannot escape the
function or be shared between tasks. Concurrency safety is structural,
not behavioural.

**What Brava does instead.** Tasks communicate through channels
(Chapter 10). A value sent through a channel cannot be modified by the
sender after sending. No defensive copying, no ownership transfer
protocol, no borrow checking across task boundaries. The structural
mechanism that makes this a theorem rather than a stated rule — class
field immutability and the sendable predicate — is documented in
Chapter 16.


### 1.5 Async/await

**The feature.** Language-level coroutine syntax that splits every I/O
operation into start and resume halves, with a compiler-generated state
machine managing suspension points.

**Why proposed.** Async/await is the dominant pattern for concurrent I/O
in JavaScript, Python, Rust, C#, and Kotlin. It enables thousands of
concurrent connections without thousands of OS threads.

**Why rejected.** Async/await creates a function-colour split: every
function is either sync or async, every caller must match, and
refactoring between the two rewrites the entire call chain. It also
leaks implementation details — whether a function blocks is a scheduling
concern, not a semantic one.

**What Brava does instead.** All I/O calls block from the programmer's
perspective. The runtime multiplexes blocked tasks onto OS threads using
the same techniques that back async runtimes (epoll, kqueue, io_uring).
The programmer writes straight-line blocking code; the runtime handles
the concurrency. A function that reads a file and a function that adds
two numbers have the same calling convention.


### 1.6 Goto

**The feature.** Unconditional jump to a labelled statement.

**Why proposed.** Goto has legitimate uses in generated code, finite
state machines, and cleanup sequences in C.

**Why rejected.** Goto makes control flow invisible. A function with
goto statements cannot be read top-to-bottom; the reader must trace
every label to understand execution order.

**What Brava does instead.** Structured control flow with `exit when`
and `next when` for early exits and skipped iterations within loops. State
machines use enumerations and `case` dispatch, which the compiler checks
for exhaustiveness (Chapter 07 §4). Jumping out of arbitrary scope
depths is not supported; if the algorithm requires it, a state-machine
decomposition is cleaner.


### 1.7 Operator overloading beyond the defined set

**The feature.** User-defined semantics for arbitrary operators, as in
C++, Kotlin, or Haskell.

**Why proposed.** Operator overloading enables DSLs and mathematical
notation — matrix multiplication with `*`, vector addition with `+`,
custom comparison with `<`.

**Why rejected.** Unrestricted operator overloading makes code
unreadable. When `+` might flush a database or `*` might launch a
network request, the reader cannot trust the meaning of any expression.

**What Brava does instead.** Types participate in standard operators by
satisfying the appropriate contracts or by being numeric range types.
Arithmetic operators come with numeric range and real types; `==`/`<>`
follow from `Equatable` and `<`/`>`/`<=`/`>=` from `Comparable`
(Chapter 02, spec §6.4). `&` concatenates strings and sequences — and
the standard library may extend it for closely analogous compositions
(`Parser` sequencing, spec §17.22.1), but user code cannot give any
operator new semantics. Named functions cover the rest: `cross(a, b)`
is clearer than `a ** b` for a cross product.


### 1.8 Implicit conversions

**The feature.** Automatic type coercion — assigning an integer to a
float variable without a cast, or passing a `String` where a `Path` is
expected.

**Why proposed.** Implicit conversions reduce verbosity in arithmetic
expressions and mixed-type operations.

**Why rejected.** Implicit conversions hide information loss and type
mismatches. Brava has many user-defined numeric range types with
overlapping bounds; implicit conversions between them would create
ambiguities the compiler cannot resolve, and silent truncations the
programmer cannot see.

**What Brava does instead.** Explicit conversion uses the type name as a
function call: `y: Coordinate = Coordinate(x)`. Numeric literals are the
only exception: the literal `50.0` takes the type of its declaration
context (Chapter 02 §3).


### 1.9 Heterogeneous collections

**The feature.** A collection whose elements satisfy a contract but have
different concrete types at runtime — `List(Drawable)` where `Drawable`
is a contract and elements are circles, rectangles, and text.

**Why proposed.** Heterogeneous collections enable plugin architectures
and open-ended polymorphism without enumerating every concrete type at
the definition site.

**Why rejected.** Brava's contracts are compile-time only
(monomorphised). A `List(Drawable)` would require vtables, type erasure,
and runtime dispatch — machinery that hides which code actually runs and
introduces runtime type failures.

**What Brava does instead.** Union types handle the closed-set case
(Chapter 02 §9). Adding a new variant forces every dispatch site to be
updated — the compiler enforces this. For genuinely open plugin
architectures, a gateway (Chapter 12) exposes the extension point over
a stable ABI.


### 1.10 Exception hierarchies

**The feature.** A class hierarchy of exception types with inheritance,
catch-by-superclass, and re-throw — as in Java, C#, Python, and C++.

**Why proposed.** Exception hierarchies allow catching broad categories
(`IOException`) without listing every specific subtype.

**Why rejected.** Exception hierarchies suffer from the checked-exception
problem: adding a new exception type deep in a library forces `catch`
updates in every distant handler. They also encourage using exceptions
for expected failures (file not found, parse error), blurring the line
between bugs and anticipated conditions.

**What Brava does instead.** Brava separates the two concerns: expected
failures use `Result(T, E)`, and bugs use panic (Chapter 11). Panic
payloads are ordinary values; the handler dispatches with `case`. The
distinction between `Result` and panic is enforced by convention backed
by specification guidance: if untrusted input can trigger it, it must be
`Result`, not panic.


### 1.11 Null

**The feature.** A special value inhabiting every reference type,
representing absence — as in Java, C#, C, Python, and most mainstream
languages.

**Why proposed.** Null is the default way to represent absence in most
languages.

**Why rejected.** Tony Hoare called null his billion-dollar mistake.
Null inhabiting every type means every value might be absent, every
dereference might fail, and the compiler cannot help. Null pointer
exceptions are the most common runtime error in Java and C#.

**What Brava does instead.** Optionality is explicit through the `@T`
reference type. A `@String` might be `NONE`; a `String` cannot be.
The compiler requires a `?` check before dereferencing; chains are `?`
guards joined with `and` (Chapter 04; Brava has no `?.`, §9.27).


### 1.12 Variable shadowing

**The feature.** Allowing an inner scope to declare a variable with the
same name as an outer scope, with the inner declaration hiding the outer.

**Why proposed.** Shadowing is convenient — reusing `i` in a nested
loop, rebinding a name to a narrowed type after a check.

**Why rejected.** Shadowing creates bugs where the programmer believes
they are modifying the outer variable but are actually writing to a
fresh inner variable that is discarded. The reader must trace scope
boundaries to know which `i` a given line refers to.

**What Brava does instead.** Every name in a function is unique across
all scopes. The programmer must choose distinct names, which makes every
reference unambiguous (Chapter 08 §2).


### 1.13 Anonymous tuples

**The feature.** Ad-hoc product types written as `(Quantity, String)` or
`Tuple<int, string>` — used as return values, dictionary keys, and
throwaway aggregates.

**Why proposed.** Anonymous tuples allow multi-valued returns without
declaring a named group for every shape.

**Why rejected.** Anonymous tuples carry no semantic information. A
function returning `(Quantity, Quantity)` tells the caller nothing about which
component is which. Names are documentation, and the documentation
belongs in the type.

**What Brava does instead.** Functions return multiple values by
listing the types after `return`, and the caller destructures into
named variables without parentheses (`quotient, remainder =
divide(17, 5)`, spec §11.2) — or they return a named group when the
aggregate deserves a name of its own. A group declaration is two
lines and can be reused.


## 2. Type-system rejections

These are type-system features Brava does not adopt.


### 2.1 The `Char` type

**Brava's character type** (decision "glyph enumerations and String
as List(CodePoint)"; §9.30). Brava's character type is `CodePoint`, an
ordinary enumeration of the Unicode scalar values, and `String` is
`List(CodePoint)` (spec §2.5.2, §3.6). Indexing returns a `CodePoint`.

**What is rejected.** A character type that pretends to be a
grapheme cluster, and a character type standing apart from the
enumerations. `CodePoint` names exactly what it holds, a code point;
clusters are text-processing work done by named functions. Byte-level
work uses `Byte` and the `Utf8` codec (spec §17.30), never a character
type pressed into service as a byte.


### 2.2 The Countable / Integral integer split

**The feature.** Two integer contracts — `Countable` (non-negative, for
sizes and indices) and `Integral` (signed, for deltas and measurements)
— with every range type tagged as one or the other.

**Why proposed.** It mirrors the cardinal/ordinal distinction from
mathematics and Ada's `Natural` versus `Integer`.

**Why rejected.** The tagging propagates through every generic
constraint. Contracts have to be written twice, once for each flavour.
When a range straddles zero (a temperature range `-40..60`, a coordinate
`-10..10`), the type is forced into `Integral` even though most uses are
unsigned-like. The distinction is a classification scheme, not a safety
mechanism.

**What Brava does instead.** A single built-in courier type, `Integral`
(spec §2.2) — the implicit supertype every integer range subtype narrows
from, written only in parameter and return types, never stored. The
name denotes one type for all integers, not a signed contract beside a
`Countable` one; the split described here is rejected. Named range types
(`type Amount is 0..1_000_000`) for all stored integers, and
`Hardware.Int*` / `Hardware.Uint*` for exact bit-width integers
(gateway-only). Range types are constrained intervals of the number
line, not tagged representations (Chapter 02 §2).


### 2.3 Disjoint ranges

**The feature.** Range types whose values lie in the union of several
intervals — `type ValidPressure is 0.0..10.0 | 20.0..30.0`.

**Why proposed.** Some physical sensors have a dead zone in the middle
of their reported range; disjoint ranges could reject values that fall
in the gap.

**Why rejected.** Every range operation — arithmetic, comparison,
iteration, slicing — has a simple closed-form rule on a contiguous
interval. Disjoint ranges break these rules: what does `iterate over
0..10 | 20..30` mean? What is the predecessor of 20? The complications
multiply without a compelling real use case. Disjoint acceptance is
straightforwardly expressed as a validation function.

**What Brava does instead.** Range types are always contiguous (Chapter
02 §3). Multi-interval validation is an ordinary function that returns
`Boolean`.


### 2.4 Refinement types

**The feature.** Types constrained by arbitrary predicates — `type
PrimeCount is Quantity where is_prime(value)`.

**Why proposed.** Refinement types enable extremely precise
specifications. SPARK and Liquid Haskell use them for proof obligations.

**Why rejected.** General refinement requires an SMT solver in the
compiler and an error story when the solver cannot decide. Compile times
become unpredictable. Error messages become incomprehensible to anyone
not fluent in first-order logic. The benefit does not reach Brava's
audience — engineers who want obvious static guarantees on numeric
ranges, not a theorem prover.

**What Brava does instead.** Range types handle the numeric case
declaratively. Richer preconditions live in `assert` statements and
contract clauses (Chapter 05 §5) that execute at runtime.


### 2.5 The `Unit` type

**The feature.** A type with exactly one value, used as the return type
of procedures that return nothing. Present in Haskell, Rust (`()`), ML,
and many functional languages.

**Why proposed.** It makes "no return" uniform with other return types;
every function becomes an expression.

**Why rejected.** Brava distinguishes the two cases at the declaration
site: a function either declares `return T` or has no return clause at
all. A no-return function is called as a statement; a value-returning
function is called as an expression. The two are never confusable and
never interchangeable. A `Unit` type would add ceremony (`return unit`)
to no-return functions for a uniformity benefit that Brava does not
pursue.

**What Brava does instead.** A function without a `return` clause
returns nothing. The call site is a statement, not an expression.
Chaining requires a named intermediate.


### 2.6 C types and C-derived representations

**The feature.** Importing C types — `char*`, `NUL`-terminated strings,
`size_t`, packed structs with the C ABI — directly into Brava.

**Why proposed.** Interop with existing C libraries is a reality for
most languages.

**Why rejected.** C types carry C's failure modes: unbounded strings,
integer promotion surprises, alignment traps, ABI fragility across
platforms. Letting them into pure Brava code would let those failure
modes through.

**What Brava does instead.** C interop lives exclusively in gateway
packages (Chapter 12). The gateway uses `Hardware.Uint8`,
`Hardware.Pointer`, and explicit length fields. At the boundary, the
gateway translates to pure Brava types (`Byte`, `String`, `List`). No
pure-side Brava code ever sees a C-shaped type.


## 3. Syntactic rejections

Several keywords and syntactic forms are candidates for Brava's
surface. Each has a sensible motivation; each fails the elegance test
when measured against Brava's uniform compound-statement shape (Chapter
07 §2).


### 3.1 The `begin` keyword

**The feature.** Ada uses `begin` to mark the start of the executable
section in every function, procedure, and package body.

**Why proposed.** `begin` disambiguates declarations from statements
visually.

**Why rejected.** In Brava, declarations may appear at any point in a
function body (Chapter 05 §3). There is no section boundary to mark.
The keyword adds a line of ceremony for no parse benefit.

**What Brava does instead.** A function's body starts immediately after
the `is` line. Declarations and statements interleave freely.


### 3.2 The `then` keyword in `if` statements

**The feature.** `if condition then ... end if` — the Ada/Pascal/Algol
form.

**Why proposed.** `then` reads like English.

**Why rejected.** Every compound statement in Brava has the shape
`header / newline / indented body / end KIND`. Retaining `then` would
leave `if` the only exception with a middle keyword on the header line.
The header runs to the end of the line, the indented block follows,
`end if` closes.


### 3.3 The `loop` keyword as a statement introducer

**The feature.** Ada's `loop ... end loop` unconditional-loop form, and
`while c loop ... end loop`.

**Why proposed.** Historical precedent from Ada.

**Why rejected.** The uniform shape does not need a middle keyword; the
body is already set off by indentation. `while c` / body / `end while`
is complete. The infinite-loop form is `while TRUE` — one keyword
(`while`) covers both cases.


### 3.4 The `do` keyword

**The feature.** A middle-of-header keyword marking the body of various
compound statements, as in `for i in 1..10 do`.

**Why proposed.** Reads naturally after the header.

**Why rejected.** Same reason as `then` and `loop`: a middle keyword
between the header and the body is redundant when indentation and a
labelled closing keyword already delimit the block.


### 3.5 The `=>` symbol (arrow in case branches)

**The feature.** `when Red => handle_red` — the Ada-style case arm.

**Why proposed.** Visual separation of label from body.

**Why rejected.** Case arms are multi-statement blocks in Brava. The
arrow suggests a single-expression body, which case arms are not. The
uniform compound-statement shape applies here too: `when Red` on a line
of its own, indented body, no separator.

```brava
case card.suit is
    when Clubs
        score = score + 3
        trump_count = trump_count + 1
    when Hearts
        score = score + 1
    when Diamonds | Spades
        pass
end case
```


### 3.6 The `subtype` keyword

**The feature.** Ada's `subtype X is Integer range 0..100` form.

**Why proposed.** Following Ada's precedent for range-constrained types.

**Why rejected.** Brava does not distinguish types and subtypes in the
way Ada does. A `type Score is delta 0.1 0.0..100.0` declaration
produces a real type in its own right, not a decoration on some base
`Real`. A second keyword serves no purpose.

**What Brava does instead.** Every named type declaration uses `type`,
whether the right-hand side is a range, a group, an enum, a union, or
a class.


### 3.7 The `derives` and `implements` keywords

**The feature.** Two separate keywords — `derives` for composition-like
inheritance, `implements` for contract satisfaction.

**Why proposed.** They document intent at the declaration site.

**Why rejected.** Brava has no inheritance, so `derives` has nothing
to refer to. A dedicated `implements` keyword on type declarations is
rejected separately because `is` already introduces everything a type
is — a second introducer for the contract subset of that list is
ceremony.

**What Brava does instead.** A type declares the contracts it
satisfies in its list after `is` (`group Customer is Equatable,
Formattable`), and the compiler verifies the required functions are
present at the definition site (spec §6.5). One introducer covers
structure and contracts alike.


### 3.8 The `if` expression

**The feature.** `x = if c then a else b end if` — a conditional
expression, distinct from an `if` statement.

**Why proposed.** Conditional assignment is a common pattern.

**Why rejected.** The `if` statement and `if` expression are
grammatically ambiguous in several positions. The expression form also
invites the no-else variant (`if c then a end if` yielding an optional),
which is the source of many real bugs. A `choose(cond, a, b)` prelude
function as a substitute is also rejected: it evaluates
both branches eagerly (it is an ordinary call), which silently breaks
the short-circuit intuition every conditional carries.

**What Brava does instead.** `if` and `case` are statements only (spec
§9.1, R-09-PREC-4). A conditional value is a plain local, reassigned by
an `if` statement (reassigning a local needs no `mutable`, R-00-IMMUT-2):

```brava
label: String = ""
if count == 1
    label = "one"
else
    label = f"{count}"
end if
```


### 3.9 Comparison chaining (`a < b < c`)

**The feature.** Python-style chained comparisons that read as the
mathematical statement.

**Why proposed.** The notation is familiar to every engineer.

**Why rejected.** Chained comparisons have non-obvious semantics in C
and derivatives (`a < b < c` means `(a < b) < c`, which is usually a
bug), and even in Python they confuse readers about whether `b` is
evaluated once or twice. Brava rejects the form as a parse error and
requires the programmer to write what they mean.

**What Brava does instead.** Explicit conjunction: `a < b and b < c`, or
a range predicate if `b` is bounded: `b in 0..100`. For the common
case of testing a value inside a range, the `in` form is preferred.


### 3.10 Arithmetic on enumerations

**The feature.** Ada allows `Red + 1` to get the next colour, relying on
enumerations' internal numbering.

**Why proposed.** Convenient for wrap-around iteration and state
machines.

**Why rejected.** Enumeration numbering is an implementation detail.
Exposing it invites code that depends on the compile-time order, which
silently breaks when variants are reordered or inserted. Arithmetic on
enums is a type error.

**What Brava does instead.** The `Discrete` package (spec §17.6)
provides `succ`, `pred`, `ordinal`, and `val`. `succ(colour)` returns
the next variant; `pred` the previous; each requires a value with a
neighbour (proven at the call, R-17-DISC-2). `ordinal(colour)` gives the
1-based position as an `Integral`,
and `val(Colour, 3)` returns the variant at position 3.

```brava
use Discrete
next_colour: Colour = succ(current_colour)   # requires current_colour <> Colour'last
```


### 3.11 `when others` in union and enum dispatch

**The feature.** A catch-all arm in `case` blocks that match enumeration
variants or union variants.

**Why proposed.** Reduces ceremony when a handler wants to group
remaining variants.

**Why rejected.** `when others` defeats exhaustiveness checking — the
key benefit of closed-set dispatch. When a new variant is added, every
`case` block that did not explicitly list it should fail to compile.
`when others` swallows the new variant silently, often with incorrect
behaviour.

**What Brava does instead.** All variants must be listed explicitly in
`case` blocks that match enums or unions. An empty arm is written
`pass`. Two exceptions. In `try` blocks (Chapter 11), `when others` is
permitted because the set of user payloads is open; it catches resource
panics and user payloads only, never logic or foreign ones (§9.11). In a
`case` over a `code` enumeration such as `CodePoint` (spec R-02-CODE-5),
whose members are too many to list, `when others` is allowed too.


### 3.12 Infinite loops with `loop ... end loop`

**The feature.** A dedicated unconditional-loop form.

**Why proposed.** Standard in Ada, Rust, and many languages.

**Why rejected.** The `while` form covers it. `while TRUE` is two
tokens; the saving from `loop` is marginal and not worth a second
keyword.

**What Brava does instead.** Infinite loops use `while TRUE`. Exit via
`exit when`. This is the only recommended form.


### 3.13 Same-kind nested loop escape

**The feature.** Labelled `exit` that refers to a specific outer loop
of the same kind, as in Java's labelled break.

**Why proposed.** Occasionally useful when a nested loop wants to break
out of an outer loop of the same kind.

**Why rejected.** The pattern is rare, and when it does occur the
intent is clearer as a state-machine refactor or a helper function with
an early return. Labelled exits compete with the uniform `end KIND`
closing form — the closing keyword already identifies the loop kind,
and adding label names creates two ways to refer to the same construct.

**What Brava does instead.** `exit when` applies to the innermost
enclosing loop. Breaking out of multiple loops uses an early return
from a helper function, or a mutable flag and `exit when` on each
level.


### 3.14 Anonymous aggregates at call sites

**The feature.** Creating a group value inline without naming its type,
as in C++'s `{1, 2, 3}` struct initialiser.

**Why proposed.** Convenience for one-off aggregates.

**Why rejected.** Every value in Brava has a named type. Anonymous
aggregates would require inference that can drift across refactors.

**What Brava does instead.** The group type's name is the constructor:
`Point(east = 1, north = 2)`, with named arguments only (spec
R-04-NAMED-1; there is no positional form, §9.26). The
type is always written explicitly (Chapter 05 §8).


## 4. Package and module rejections

These rejections concern how code is organised and imported.


### 4.1 Ada-style specification / body split

**The feature.** Each package in two files: a specification file (`.ads`)
giving the public interface, and a body file (`.adb`) containing the
implementation.

**Why proposed.** The split allows clients to compile against the spec
without seeing the body; it also enforces a declarative boundary.

**Why rejected.** Brava uses zones within one file: `public`,
`internal`, `private` (Chapter 09 §2). A zone header serves the same
purpose as a spec file — it declares what is visible at which scope —
without requiring two files per package, duplicated signatures, and
cross-file synchronisation work. Each declaration appears once, in its
zone.

**What Brava does instead.** Zones in one file, or — when a package
outgrows one file — partitioned across files of the package directory
(spec §12.11). Each declaration appears once, in its zone. No separate
spec/body files; no signature duplication; no cross-file
synchronisation work for the programmer. Tools that generate
documentation or stub files work from the zones directly.


### 4.2 Selective imports and import aliases at the symbol level

**The feature.** Python's `from math import sin, cos`, or C++'s
`using std::vector`.

**Why proposed.** Reduces verbosity when many names from a package are
used repeatedly.

**Why rejected.** A package's public zone is its contract — importing a
package means accepting that contract whole. Symbol-level selection
fragments the contract: two files importing different slices of the
same package behave differently, and adding a use of one more name
means editing the import line. Symbol-level renaming is worse: the
same function carries different names in different files.

**What Brava does instead.** `use Math` imports the whole public zone;
its names are available unqualified (`sqrt(9.0)`). When two imported
packages export the same name, unqualified use is a compile error,
resolved with the qualified form (`Math.distance(a, b)` versus
`Physics.distance(a, b)`, spec §12.5). There is no symbol-level
selection and no aliasing, at either the package or the function
level.


### 4.3 Re-export

**The feature.** A package re-exports names imported from another
package, so that clients of the facade package see the union.

**Why proposed.** Facade packages and barrel files are convenient for
building large subsystems.

**Why rejected.** Re-export makes the true origin of a name opaque. A
client importing `MyLibrary` sees `MyLibrary.parse_json`, but the
implementation might actually live in `SomeVendor.Json42`. Renames
and version changes in the vendor package become invisible.

**What Brava does instead.** Every import is direct. A package can
forward a function by defining its own wrapper, which is explicit in the
source. The compiler's import graph is literal.


### 4.4 Cyclic package imports

**The feature.** Package A imports package B, and B imports A.

**Why proposed.** Convenient when two packages share type definitions.

**Why rejected.** Cyclic imports make type checking and compilation
order non-trivial, create initialisation hazards, and are almost always
a symptom of a missing third package.

**What Brava does instead.** Cyclic imports are a compile error
(Chapter 09 §3). The fix is to extract the shared types into a third
package that both A and B import.


### 4.5 Package-level `begin ... end` entry

**The feature.** Ada packages may contain a `begin ... end` block at the
end of the body that executes at program start, for module
initialisation.

**Why proposed.** It allows modules to set up state before anything else
runs.

**Why rejected.** Hidden initialisation runs before `main`, in an order
the source does not make obvious. Initialisation order bugs across
modules are hard to debug and non-local to reason about.

**What Brava does instead.** All initialisation is explicit. The
`main` function — `function main() is`, optionally
`return ExitCode` for an exit code, with arguments read through the
`Args` package (spec §14) — is the sole entry point; any setup the
program needs is called from there, in an order the source defines.


## 5. Concurrency rejections

These rejections concern the shape of concurrent constructs.


### 5.1 Block-form `spawn`

**The feature.** A `spawn ... end spawn` statement block — body runs
in a new task, closing over the enclosing scope.

**Why proposed.** Ergonomic for small one-off tasks: the body reads
like the task's code.

**Why rejected.** The block form hides the function boundary. A spawned
block captures enclosing variables, which re-introduces the
closure-escape problem the language is designed to prevent. It also
requires a unique parsing form that differs from every other compound
statement.

**What Brava does instead.** `Task.start(scope, f, args)` is an
ordinary function call (spec §13.2.2) — there is no `spawn` keyword at
all. The function being started is named and defined elsewhere;
arguments are passed explicitly and each must be sendable. There is no
capture, no escape, no ambiguity about what runs concurrently.


### 5.2 Mandatory timeout on `join`

**The feature.** A `join(t, timeout)` whose `Duration` argument is
mandatory, returning a value that distinguishes completion from
timeout — on the theory that unbounded waits hide deadlocks and every
production system reintroduces timeouts anyway.

**Why proposed.** Forcing a timeout decision at every join site looks
like it makes stalls impossible to ignore.

**Why rejected.** The mandatory parameter taxes every join for a
problem that scope ownership already bounds: a task lives inside a
`TaskScope`, and releasing the scope kills every child and awaits its
unwind, so no task can outlive its `with` block regardless of what the
parent joined. Meanwhile the timeout-result union forces every caller
— including the overwhelming majority that just want the result — to
dispatch on a case that cannot occur in their design, and the "rare
genuinely infinite wait" needs a magic forever constant.

**What Brava does instead.** `Task.join(t)` blocks until the task
completes, returning its result or re-raising its panic (spec
§13.2.3). A bounded wait is composed explicitly where the design
calls for one: `select` on the result channel with a `when timeout(d)`
branch, then `Task.kill` the worker (spec §13.3.2, §13.7). Lifetime
is bounded structurally by the owning scope, not by per-call
parameters.


### 5.3 Select with send arms

**The feature.** A `select` statement whose arms could mix receive and
send operations — wait for a message from any of several channels, or
try to send to any of several channels, whichever is first ready.

**Why proposed.** Go's `select` allows both; it is occasionally useful
for flow-control handshakes.

**Why rejected.** Mixing sends and receives in `select` makes the
semantics surprising and the implementation complex. The common case is
"wait for the first available input"; bidirectional select is rarely
what programmers actually want, and the cases that do want it are
readable as explicit sequential code.

**What Brava does instead.** `select` waits only on receives (spec
§13.3). Each arm binds a receive from one channel with a body to
handle the message, plus at most one `when timeout(d)` branch.
Non-blocking sends use `try_send`, which covers the flow-control
handshakes that select-with-send existed for.


### 5.4 Transfer of `Releasable` through channels

**The feature.** A `Releasable` value (one with a `release()` function
such as a file handle) could be sent through a channel, with ownership
transferring to the receiver.

**Why proposed.** It enables pipelines where one task opens a resource
and another uses it.

**Why rejected.** Ownership transfer through channels is the
borrow-checker problem in disguise: the sender must be forbidden from
using the value after sending. Within one task Brava tracks moves of
`Releasable` values (§15.4.1) — a per-path count, like definite
assignment — but across tasks the tracking would add a whole layer to
the type system; the transfer is deferred. Every real use case — file
handles, sockets,
compiled patterns — can be handled with the Releasable in a `with` block
owned by the opening task, and messages across the channel carrying data
(bytes read, parsed records) rather than the handle.

**What Brava does instead.** `Releasable` values are used within the
function that opens them, inside a `with` block. The compiler forbids
sending them through channels or passing them as `Task.start` /
`Task.detach` arguments — they are not sendable (spec §13.1.1) — and
the `with` discipline pins their lifetime (Chapter 11 §4). Multi-task
access to a single resource uses the resource-actor pattern (Chapter
16 §8): a single task owns the resource and serves requests on a
channel.


## 6. Error-handling and memory rejections

### 6.1 Reference syntax without an import

**The feature.** Reference operations (`@T`, `NONE`, `?`) always
in scope, with no `use Memory`.

**Status.** Rejected: only `Core` is implicit,
and references come through `use Memory` (spec R-12-PRELUDE-3;
Chapter 04 §1). The case against the import is in §9.33.


### 6.2 A marker contract for panic payloads

**The feature.** Requiring panic payloads to satisfy a `Panickable`
marker contract — a way of saying "this type is approved as a panic
payload."

**Why proposed.** It signals intent at the type declaration.

**Why rejected.** Marker contracts without semantic content are
ceremony. Every type that wants to be thrown would need a boilerplate
line. In practice the marker would always be satisfied; the compiler
would never reject any candidate. Nothing is gained that the type
itself does not already convey.

**What Brava does instead.** Any `Formattable` value except a
`Releasable` one can be used as a panic payload (Chapter 11 §5; §15.1).
`Formattable` is a real contract (it gives the value its text), not a
marker; see §9.14. The `try` block infers the union of types that can
reach the handler.


### 6.3 An uncatchable panic tier

Partly adopted: failure inside foreign code is fatal and
uncatchable (`ForeignFault`); every other panic class keeps its own
rule. The case for an all-catchable model is in §9.9.


## 7. Decisions catalogued from individual chapters

The rationale chapters in `docs/rationale/` describe Brava's
positive design choices. The alternatives considered for each
chapter's decisions are catalogued below, gathered here so the
per-chapter prose can stay focused on the positive form.


### 7.1 Packages (from chapter 09)

- **Ada-style spec/body split.** See §15.4 above.
- **Selective imports** (`use Math (sqrt, pi)`). The public zone is
  the package's contract.
- **Re-export.** A package that uses another does not automatically
  re-export its names. A wrapping package declares its own facade
  functions that delegate internally — explicit, auditable, and the
  wrapping package's own documented surface. Re-export blurs API
  ownership and complicates `.bravai` interface generation.
- **Package-level top-level statements as entry.** Every program has
  one designated `main` function. Top-level statements are not a
  kind of package content.
- **Nested packages inside a single file.** A package is a
  directory whose `.brava` files all declare the same package name
  (spec §12.6, §12.11; there is no one-file form,
  §9.18). Nesting `package` declarations inside another
  package's source would complicate tooling without providing any
  capability that hierarchical names do not already provide.


### 7.2 Concurrency (from chapters 10 and 20)

From chapter 10:

- **Block-form spawn** (`spawn block ... end spawn`). Hides
  dependencies on enclosing scope. The call form
  (`Task.start(scope, f, args)`) makes them visible.
- **Mandatory timeout on `join`.** Taxes every join site;
  scope-owned kill already bounds task lifetime, and `select` +
  `timeout` + `Task.kill` composes the bounded wait explicitly.
- **`select` with send clauses.** Semantic complexity without
  enough benefit. `try_send` covers the real cases.
- **Releasable transfer through channels.** A `Releasable` value
  sent through a channel would need ownership transfer semantics
  that cross a concurrency boundary. Out of scope.
- **async / await.** Two-colour functions. Tasks+channels cover
  the same cases uniformly.
- **Cooperative-only cancellation via `CancelToken` polling.** §C-7
  is a structural theorem: with mutable state confined to one task,
  the standard objection to async preemption (corruption of shared
  state) does not apply, so cancellation need not wait for a poll.
- **Built-in supervisor trees.** Policy varies too much by domain.
  `panic_to` + channels provide the primitives.

From chapter 20 (async preemption):

- **A sixth privileged-package slot for cancellation.** A
  `Cancellation` package alongside `Panic`/`Locale`/`Random`/
  `Logging`/`Tracing`, snapshot-copied on `Task.start`. Solves
  *propagation* of a cancel signal but not *delivery* to running
  code. Stack-map preemption solves delivery directly.
- **Function-prologue cancel checks.** Insert a one-instruction
  load-and-branch at every function entry. Cheap (~1 ns
  predicted-not-taken) but mandatory regardless of whether the
  function is cancellable.
- **Loop back-edge cancel checks.** Insert a check at every loop
  back-edge. Already covered by stack-map safe points.
- **OS thread kill (`pthread_cancel`, `TerminateThread`).** Unsafe.
  Reserved as a last resort if a task that catches
  `TaskCancelled` then refuses to exit.
- **Erlang-style per-task isolated heap.** Correct but expensive. A
  separate runtime; not feasible for a one-person project. Brava's
  §C-7 isolation gives most of the safety benefit without the
  runtime cost.


### 7.3 Error handling (from chapter 11)

- **Checked exceptions** (Java-style). Produced `throws Exception`
  noise and tight coupling between caller and callee. `Result` in
  signatures does the same job without the boilerplate.
- **Panic marker contract** (`Panicable`). Required `derives
  Panicable` on every error group without adding information. Any
  `Formattable` value that is not `Releasable` is a valid payload
  (§6.2, §9.14).
- **`try/finally`.** Conflated error handling with resource
  release. `with` handles resources; `try` handles panics.
- **Uncatchable panic tier.** Partly adopted: failure in
  foreign code is fatal (`ForeignFault`), and logic panics are
  proven absent rather than caught (§6.3, §9.9, §9.15).
- **Automatic error context injection.** A panic's `PanicInfo`
  carries source location automatically; anything more (stack
  trace formatting, cause chain walking) is library territory, not
  language.
- **Exception hierarchies** (`catch (IOException | SQLException)`).
  Panic dispatch on payload type covers the same cases; explicit
  groups replace inherited hierarchies.
- **Global error handler.** Each task has its own panic boundary
  via `try`; the `panic_to` channel on `Task.start` / `Task.detach`
  (spec §13.2.4) handles task-level propagation.
- **Sink resumption.** A sink saying "I handled it, please
  continue" is rejected; see chapter 11 §12 on sink delivery.


### 7.4 Gateways (from chapter 12)

- **Per-function purity annotations.** Would require every
  signature to carry "pure" or "impure" tags. Place-based
  impurity does the job with less noise.
- **Monadic IO.** Effect-system elegance, but the infection
  through signatures conflicts with Brava's readability goal.
- **`unsafe` blocks at arbitrary call sites.** Rust-like approach.
  Brava's gateway-as-package puts impurity at the top level where
  it can be audited by file.
- **Automatic C header parsing.** Too many failure modes
  (preprocessor macros, conditional compilation, platform-specific
  defines). `is external` declarations are written once and kept
  stable.
- **Hidden I/O in ordinary package calls.** Every function that
  touches the outside world lives in a gateway.


### 7.5 Time (from chapter 13)

- *Adopted* ("clocks and timers"): an epoch-based `Timestamp`,
  sub-millisecond precision, leap-second-aware time and a split
  unsigned/signed `Duration` are part of Brava; the cases against them
  are in §9.19–§9.21, and the case against a monotonic clock in
  `Clock` is in §9.22.
- **IEEE float for fractional seconds.** Rounding errors in time
  arithmetic are intolerable. An integer count of microseconds is exact.
- **Time zones in the storage format.** Conversion-time concern;
  doing it right at storage time costs complexity everywhere.
  `Zone` enters only through explicit `to_utc`/`from_utc`/`convert`.
- **C's `time_t` as the representation.** Precision inadequate,
  epoch arbitrary, signedness implementation-defined.


### 7.6 Structured text (from chapter 14)

- **Backtracking parser combinators** (Haskell Parsec, Rust nom).
  Compositional but built on backtracking; run into the same
  performance traps as regex. Parse keeps the combinator surface
  and gives every parser one meaning, its language: rule-free
  parsers compile to automata, and grammars run on a chart parser
  with a stated cubic bound and defined limits.
- **Grammar DSL** (Yacc-style). Productive for large grammars but
  overkill for the 80% case of validating small patterns. Parser
  values handle the small cases directly.
- **External regex library** (PCRE). Drags in a parallel type
  system, a distinct error model, and a non-deterministic matching
  engine. Parse is simpler and more predictable.
- **String-based regex patterns** (`match("\\d+", input)`). Opaque
  at compile time, refactor-hostile, runtime-error-prone.
  Parser-value patterns solve all three.
- **Lazy/greedy quantifiers.** Exist only because backtracking
  engines need them. Parse is deterministic — leftmost-longest DFA
  semantics; `repeat(p, n)` and `between(p, min, max)` are
  unambiguous, and extent is limited by stating what is accepted
  (`none_of`).
- **Lookahead / lookbehind.** Multi-pass semantics incompatible
  with streaming DFA. The real use cases are covered by compound
  parsers or post-match predicates.
- **Unicode class syntax** (`\p{L}`). Parse pins no Unicode tables
  (§17.3) and classifies no code points: a program matches the glyph
  subset it declares with `member_of` (R-19-CLASS-1). Parse has no
  atoms for Unicode categories, as the core has no character classes
  (§9.44).


### 7.7 Floating-point (from chapter 21)

- **Silent IEEE NaN/∞ propagation**, with a panic only on NaN
  ordered comparison (`NanCompare`). The compare-site panic blames
  the consumer rather than the producer, loses stack context, and
  leaves a class of bug (NaN flowing silently through many
  operations) only partially mitigated. Brava proves the absence of
  NaN and ±∞ at compile time instead (§9.16).
- **`approximate fast` as a distinct type.** Once a faster type
  exists, performance-conscious code drifts to it; the slow strict
  type becomes an academic curiosity; reproducibility-by-default
  is lost.
- **`relaxed_fp` block syntax.** Same drift profile as the type —
  once the syntactic opt-in exists, hot loops migrate into it, and
  the default becomes the rare case.
- **A configurable rounding mode.** Interacts badly with
  reordering: a compiler that doesn't know the rounding mode at a
  call site has to assume the worst, which inhibits even the
  legitimate optimisations strict mode allows.
- **Exposing FP exception flags.** The flags are sticky across
  operations unless explicitly cleared, which creates an invisible
  per-thread state — the kind of hidden mutable global Brava
  concentrates inside gateways elsewhere.
- **FMA as opt-in primitive.** Adopted: explicit `fma` is an
  allowlisted intrinsic — see §9.12.
- **`-ffast-math`-equivalent compiler flag.** Same drift profile —
  the flag exists once per-package or per-build, and the strict
  mode becomes a local choice that compositional tools forget
  about. Reproducibility must be a *language* property to be
  trustworthy.


### 7.8 Documentation (from chapter 22)

- **Mandatory single-line doc on every public declaration.** Empty
  calories, no checking surface, addresses the wrong problem.
- **Mandatory structured doc with parameter listings, return
  descriptions, etc.** Same problem at higher overhead. The
  parameter listing repeats what the type signature says. The
  return description repeats what the return type says.
- **Doc comments parsed by the compiler.** A candidate for the
  specific case of recognised tags (e.g. `@returns`, `@throws`).
  Parsed-but-unchecked text has the same drift profile as ordinary
  comments — the compiler can confirm the tag exists but not that
  its content is true.
- **Mandatory `example` declarations.** Premature; the
  design wants the doc generator's use case to be concrete.
- **Coupling docs to `#` comment syntax.** Brava's `#` comments
  are implementation commentary. Overloading them with
  public-surface documentation conflates two roles — implementation
  comments explain *how* the body works for a future maintainer;
  public-surface documentation explains *what* the function does
  for a caller.


## 8. Summary

| Category | Rejected | Brava's alternative |
| -------- | -------- | ------------------- |
| Callbacks | Closures | Nested functions without escape; strategy classes |
| Reuse | Inheritance | Composition + contracts |
| Generics | HKT, refinement types | Simple parameterisation with contract constraints |
| Concurrency | Shared mutable state, async/await, select-send, mandatory join timeouts | Channels, blocking I/O, receive-only select, scope-owned task lifetime |
| Control flow | Goto, labelled exit, if-expression | Structured loops, a local reassigned by `if`, `exit when`, helpers |
| Operators | User-defined, implicit conversions, comparison chains | Contract-driven operators, explicit conversions, `and` |
| Types | Null, a `Char` apart from the enumerations (§2.1, §9.30), Countable/Integral, refinement, disjoint ranges, Unit, C types, anonymous tuples | `@T` + NONE, `CodePoint` enumeration and `String` = `List(CodePoint)`, single `Integral` courier + `Numeric`, contiguous ranges, procedure form, gateway ABI, named groups |
| Errors | Exception hierarchies, marker contract, uncatchable tier beyond foreign faults (§9.9) | `Result` for expected, panic for bugs, `Formattable` payload; panic classes (logic proven, resource catchable, foreign fatal) |
| Syntax | `subtype`, `derives`, `implements`, `then`, `loop`, `do`, `begin`, `=>`, `loop` infinite form | One `type` keyword, uniform header/body/`end KIND` |
| Packages | Spec/body split, selective imports, re-export, cyclic imports, package entry blocks | Zones (optionally partitioned across files of the package directory), qualified imports, DAG imports, explicit `main` |
| Memory | Ambient reference syntax (§6.1, §9.33), `Releasable` through channels | `use Memory` for references, `with`-bound lifetimes |

Every rejection follows from the same two principles: the compiler must
be able to see what the code does, and features must serve Brava's
audience rather than library designers or language theorists. Each item
is rejected because it obscures one or the other.


## 9. Alternatives with a recorded argument

Each entry below sets an alternative that has a serious argument behind
it beside the rule Brava adopts. The rationale chapters argue for the
rule; each entry here states the alternative's argument and why Brava
does not adopt it. A rule id marked retired names the alternative's
rule; retired ids are not reused.

### 9.1 Loan, not transfer, for `Releasable` values

**Brava's rule:** "Releasable ownership" (§15.4.1; chapter 11 §10).

**The alternative.** A `Releasable` passed to another function is
always *loaned*: the callee may use it but never keep or move it, and
the `with` owner stays responsible. The argument: transferring
ownership through function calls creates action at a distance, since
the caller's `with` block cannot know whether the resource is still
alive; loan semantics keep the `with` owner always responsible, always
visible, always in the frame that declared the resource.

**Why Brava does not adopt it.** A pure loan rule cannot hold: passing
a `with`-bound value to a constructor that stores it, without killing
the source binding, releases the value twice. Building a `Releasable`
collection or composite needs a move. Brava keeps the argument's core —
a `with` always knows statically what it owns — by making moves
explicit and checked per path (branches must agree), so there is no
run-time flag and no action at a distance. Borrowing to ordinary
parameters is a loan.

### 9.2 The constructor exception to mandatory annotation

**Brava's rule:** "every declaration is annotated" (§4.7, §11.3.2;
chapter 08 §5).

**The alternative.** Every declaration requires a type annotation
except when the right-hand side is a named constructor call, on the
ground that the constructor name is the type name, so the type is
unambiguous; `home = Location(lat = 51.5, lng = -0.1)` is the idiom.

**Why Brava does not adopt it.** The exception makes declaration and
assignment indistinguishable: `home = Location(...)` declares or
assigns depending on whether `home` exists, so a misspelt target
silently creates a new variable. It also leaves `cmd =
Command.Move(...)` ambiguous between the union type and the variant
group. One rule without exception removes both hazards at the cost of
repeating type names.

### 9.3 Integer arithmetic at the target's word width

**Brava's rule:** "exact integer arithmetic" (§2.1, §2.8; chapter 02
§4).

**The alternative.** Integer arithmetic is evaluated at the machine
word width (`Hardware.Pointer'bits`: 64 bits on x86-64, 16 on AVR);
intermediates are not range-checked, and the one limit on an
intermediate is word-width representation overflow, which panics.
`Count` arithmetic runs at `Count`'s width with an overflow panic, and
compile-time arithmetic runs at the target's word width regardless of
host (R-02-COUNT-11).

**Why Brava does not adopt it.** Fixed widths give wrong or
target-dependent answers: `Math.quotient(a * 3, 4)` panics at the
multiply when `a` is large though the true answer fits, and the same
program panics on AVR but not on x86-64. "A machine integer" also says
neither signed nor unsigned. Every operand has a declared range, so
exact evaluation costs nothing the compiler cannot bound statically; a
128-bit ceiling, checked at compile time, takes the place of run-time
overflow.

### 9.4 `Count`: two flavours, word-width storage, no arithmetic

**Brava's rule:** "UniversalInteger and named numbers" (§2.2, §2.12;
chapter 02 §4); the type is named `Integral` (§9.23).

**The alternative.** The courier `Count` comes in two flavours spelled
alike and resolved from context — non-negative
`0..Hardware.WORD_MAX_UNSIGNED` and signed `WORD_MIN_SIGNED..
WORD_MAX_SIGNED` — stored at `Hardware.Pointer'bits`. It is a nameable
type whose storage is forbidden (`E_COUNT_STORAGE`), and arithmetic on
it is forbidden (`E_COUNT_ARITHMETIC`): arithmetic happens within a
named subtype, at the target's word width.

**Why Brava does not adopt it.** The chain places non-negative `Count`
under signed `Count`, whose upper half the unsigned range does not fit,
yet narrower→wider assignment is implicit and unchecked; "resolved from
context" cannot be formalised. The ban on arithmetic makes
`length(s) - 1` illegal although exact intermediates make it safe. A
nameable-but-unstorable type needs a rule to forbid what the name
invites; an unnameable exact type needs none.

### 9.5 Implicit half-to-even rounding in conversions

**Brava's rule:** "conversions are exact; rounding is named" (§2.4.1,
§2.10, §17.4; chapter 02 §2).

**The alternative.** A conversion names the destination precision and
therefore the rounding: `T(a * b)` and `T(a / b)` between delta
operands round half-to-even to `T`'s scale. The argument: this is not
silent rounding, because the programmer named the destination
precision in the surrounding conversion, and the `delta` clause is the
rounding specification. Delta narrowing and delta-to-integer
conversion round half-to-even; float-to-delta multiplies as a double
and truncates through `fptosi`; `Math.round` defaults to `HalfAway`.

**Why Brava does not adopt it.** Naming a precision is not naming a
rounding: the mode is a domain decision (statistics, EU conversion,
Swiss cash, pixels, pages each want a different one), and a default
hides it. The float paths are also wrong (truncation of 28.999… gives
0.28) or undefined (`fptosi` out of range is poison). `round(...,
mode)` with no default makes every loss of precision visible; `T(x)`
keeps the exact cases.

### 9.6 Operators never wrap; `wrap_*` named functions; export by signature

**Brava's rule:** "explicit C export; defined Hardware arithmetic"
(§16.8, §17.21; chapter 12 §12).

**The alternative.** All `Hardware` fixed-width types obey the normal
rules — overflow panics, explicit conversion is required, nothing
wraps silently — and over-wide shifts panic. Modular arithmetic is
available only as `wrap_add`, `wrap_sub`, `wrap_mul`, so that the
operators (`+`, `-`, `*`) never silently wrap; Go's silent wrapping is
rejected as undefined behaviour by another name. Separately, any
gateway function with a Hardware-types-only signature is exported to C
automatically, without annotation (R-16-CEXP-3).

**Why Brava does not adopt it.** The panicking semantics cannot hold
where `Hardware` arithmetic lives: C-export code has no Brava range
checks and is `panics none`, so overflow would be LLVM poison. Defined
modular arithmetic is the honest semantics for fixed-width machine
types, and since `Hardware` types are confined to gateways the wrap
never reaches ordinary code, whose integers are exact. Export by
signature exports helpers by accident and makes them clash at link.

### 9.7 Hand-written class equality with `hash_fields`

**Brava's rule:** "equality and ordering by key" (§6.4.2; chapter 06
§6).

**The alternative.** When equality is not field-by-field comparison,
the type is a class that provides its own `==`, with a `hash_fields`
function returning the values to hash; `==` and `hash_fields` must
agree, which the compiler cannot verify and the programmer must
ensure. There is no `Hashable` contract, because `hash_fields` has a
polymorphic return type, and the custom-equality exception is
deliberate friction.

**Why Brava does not adopt it.** The responsibility is too easy to
miss: a perceptual "distance below 10" is not transitive, and a
bucketed `hash_fields` disagrees with that `==`. Such violations
silently corrupt `Set`, `Map` and sorting. A key projection
(`equality_key`, `order_key`) makes equality an equivalence, ordering
a total order, and hashing consistent with both, by construction;
similarity is an ordinary function.

### 9.8 `Equatable` keys with unspecified (or insertion) order

**Brava's rule:** every `Set` element and `Map` key is `Comparable`
(§7.8; chapter 06 §6).

**The alternatives.** The visible constraint on `Set` elements and
`Map` keys is `Equatable` alone, on the argument that "can this value
live in a set?" should have one answer, "can I compare it for
equality?", with hash-map backing for `Equatable`-only keys and an
unspecified iteration order (R-07-BACKING-2). A variant gives
`Equatable`-only keys insertion order, with order-insensitive
equality.

**Why Brava does not adopt them.** Unspecified order makes a pure
function's output depend on hash layout. Insertion order fixes that
but leaves equal collections distinguishable — `first(s)` differs for
equal sets — which breaks purity, substitution, memoisation and proof.
Requiring ordered keys makes iteration a function of the contents
alone. Hashing is unobservable, trivially.

### 9.9 All panics are catchable; no uncatchable tier

**Brava's rule:** "foreign failure is fatal" (§15.6 R-15-CAT-7, §16.7;
chapter 11 §8).

**The alternative.** Every panic is catchable, with no uncatchable
tier, argued from immutability: a panic cannot corrupt any Brava value,
and external state is a gateway concern. A top-level supervisor task
needs to catch every panic it can, and a split would be an
optimisation on a rare path. Gateway trampolines turn platform
exceptions into the catchable `GatewayError` (R-16-TRAP-3/4).

**Why Brava does not adopt it.** The immutability argument covers
Brava's own failures only. After a fault in foreign code, Brava's heap
may already be corrupt and the foreign code's cleanup (locks, buffers)
has been skipped; resuming makes later behaviour undefined,
contradicting R-15-PANIC-1. `ForeignFault` is therefore fatal: only
the allocation-free, `panics none` floor sink runs, and the process
exits with the deployment's foreign-fault code (§9.43). Brava's own
resource panics, `StackExhausted` among them, are catchable, so the
supervisor argument holds for every failure that leaves the process
trustworthy.

### 9.10 Automatic `NONE` default for `@T` fields

**Brava's rule:** "no silent fall-throughs" (§4.1.1
R-04-OPT_NONE-1/2; chapter 04 §4).

**The alternative.** A field declared `@T` in a group, class, or union
variant has the implicit default `NONE`, since writing `second_line =
NONE` at every construction site is noise; groups that contain only
`@T` members are always extensible.

**Why Brava does not adopt it.** The convenience hides additions: a new
`@T` field compiles at every existing construction site with `NONE`,
the silent fall-through Brava forbids for enumerations. Declaring `=
NONE` once, in the type, keeps the convenience where it is wanted and
makes it a decision.

### 9.11 `when others` in `try` catches everything

**Brava's rule:** "no silent fall-throughs" (§15.3 R-15-TRY-4;
chapter 11 §6).

**The alternative.** `when others` in a `try` handler catches
everything else — string panics, overflow and the rest — because a
general catch is a legitimate need.

**Why Brava does not adopt it.** A general catch also catches bugs —
assertion and contract failures — and turns them into fallback values.
Failures (resource panics, user payloads) are catchable by `when
others`; bugs are logic-class panics, proven absent at compile time,
so there is nothing for a catch-all to absorb.

### 9.12 FMA stays behind the gateway

**Brava's rule:** "package intrinsics from a Brava allowlist" (§16.9.9
R-16-INTR-PURE-3, §2.4.2; chapter 21 §5).

**The alternative.** Gateway code that needs the single-rounding fused
multiply-add reaches the FMA intrinsic directly. The argument: an
`fma()` primitive would either assume FMA hardware or silently degrade
to the unfused form; once `fma()` is a Brava primitive, programmers
will reasonably ask for compiler-inserted fusion; and until that
workload exists, the primitive need not.

**Why Brava does not adopt it.** A correctly rounded software fallback
makes explicit `fma` bit-identical on every target, so it never
degrades silently. The fusion question is answered by
R-02-FLOAT-STRICT itself: the compiler may not fuse because source
order is observable; an explicit call is the programmer's choice.
Brava-specified intrinsic semantics (the allowlist) let pure packages
use it without a gateway.

### 9.13 Debug-only postconditions and named results

**Brava's rule:** "postcondition semantics" (§11.1.4; chapter 22 §6).

**The alternative.** In debug builds every `ensure` is evaluated; in
release builds `ensure` clauses are candidates for compile-time proof,
and the harder classes get debug-only checking. Results are named
`result` (single) and `result1, result2, …` (multiple), and
multi-return functions may also name their returns in the signature.

**Why Brava does not adopt it.** A contract that holds only in debug
builds documents nothing about the shipped program. Postconditions are
logic-class obligations, proven or rejected, and the ones that cannot
be proven (externals) are checked in every build. One naming scheme
takes the place of three: `f'result(n)`, which cannot collide with a
local named `result`.

### 9.14 Any value is a panic payload; the record carries it as `Any`

**Brava's rule:** "panic sinks are pure functions of the record"
(§15.1 R-15-PANIC-6, §15.8.2; chapter 11 §5, §12).

**The alternative.** Any value except a `Releasable` one is a valid
panic payload; the sink record holds `payload: Any` and a `mutable
annotations` map that sinks update in place; sinks override the exit
code with `Panic.set_exit_code`.

**Why Brava does not adopt it.** `Any` would be the only dynamic type in
the language, with nothing to define its use; a mutable group field
contradicts the value model; an exit code set by side effect depends on
timing. Payloads are `Formattable` and rendered at the panic site, the
record is immutable, and a sink's annotations and exit code are its
result. The marker-contract rejection (§6.2) stands: `Formattable` has
content.

### 9.15 Run-time range checks, elided where proven

**Brava's rule:** "proven ranges; resource limits at acquisition"
(§0.1 R-00-VERIFY-2..8, §2.8 R-02-ARITH-4, §2.10 R-02-CONV-2;
chapter 11 §15).

**The alternative.** A program is verifiable if every possible
execution path produces a defined outcome, and a guaranteed panic is a
verified outcome; static analysis proves that certain panics cannot
occur. A value outside its range panics `RangeOverflow` at the point it
is bound; delta overflow panics `RangeOverflow` at the narrowing site,
and the range check is elided at compile time when the compiler proves
the result in range. Proof is an optimisation; the run-time check is
the meaning.

**Why Brava does not adopt it.** A run-time `RangeOverflow` is both a
bug and, for a sum over a long enough list, a physical limit; and a
check that fires in the field is a bug found too late for certified
code. Extending "proven or rejected" from integer intermediates (the
128-bit ceiling) to bindings leaves no implicit overflow. Lengths are
bounded by `MAX_LENGTH`, and running out of memory is an
`AllocationFailure` where the memory is acquired. Run-time narrowing
exists only as the explicit, total `T'try(x)`.

### 9.16 NaN and ±∞ panic at the producing operation

**Brava's rule:** "proven ranges; resource limits at acquisition"
(rule 17) (§2.4.2 R-02-FLOAT-NAN, R-02-FLOAT-INF,
R-02-FLOAT-CEILING; chapter 21 §4).

**The alternative.** Every FP operation whose mathematical result is
NaN or ±∞ panics at the operation site, with a catalogue entry
`NanProduced` for NaN; the math functions' `require` clauses are
primary and a run-time NaN check in their bodies is the backstop, so
that a domain error is `NanProduced`, not `AssertError`.

**Why Brava does not adopt it.** Panic at source fixes the locality of
blame but still lets the failure reach a running program. With
bindings proven, a float NaN or overflow is a logic failure like any
other, and proof gives the same locality before the program runs.
Domain limits are `require` clauses proven at each call site; a
backstop behind a proven `require` is dead code, so `NanProduced` is
not in the catalogue and the math bodies need no domain checks.

### 9.17 Faithfully rounded maths from an FDLIBM port

**Brava's rule:** "correctly rounded maths" (§2.4.2
R-02-FLOAT-REPRO-2, §17.4 R-17-MATH-12; chapter 21 §8).

**The alternative.** The standard math functions are Brava code ported
from FDLIBM, faithfully rounded at FDLIBM accuracy (typically within
1 ulp), not correctly rounded in the IEEE 754-2008 §9 sense; CORE-MATH
or CR-libm is an option for later, because the performance cost is
substantial and almost no production code is gated on 0.5-ulp
transcendentals.

**Why Brava does not adopt it.** Faithful rounding admits two answers,
so the bits are fixed only by naming one implementation; correct
rounding fixes them in the specification, makes conformance a
bit-equality test, and yields monotonicity and symmetry for free.
Brava's audience is the safety community, for whom a published
worst-case time is the accepted price of the right answer.

### 9.18 Two disk forms, ordered search roots, case-insensitive names

**Brava's rule:** "the namespace is the source tree" (§12.6
R-12-HIER-1/-4, §12.11.7 R-12-DISK-6..10; chapter 09 §13).

**The alternative.** Dotted package names are organisational, not
semantic. A package lives as either `Name.brava` or `Name/`, both on
one root being an error (R-12-DISK-1/-2); `use Name` searches each
configured root in turn and the first hit wins, so a `Name.brava` on
one root and a `Name/` on another are resolved by search-path order
(R-12-DISK-3); the leaf match is case-insensitive
(R-12-DISK-CASEFOLD).

**Why Brava does not adopt it.** Two forms need an ambiguity rule and
a precedence rule; search order lets a user package silently shadow
the standard library's; case folding makes one tree mean different
things on different file systems; and "not semantic" contradicts
children's `internal` access, which anyone could obtain by adding a
child directory on another root. One form, exact names, a disjoint
unordered root set and sealed subtrees make the namespace a function
of the tree.

### 9.19 No `Timestamp` type

**Brava's rule:** "clocks and timers" (§17.14.3 R-17-CLOCK-15;
chapter 13 §4). R-17-CLOCK-9 is retired.

**The alternative.** Brava provides no `Timestamp` type: application
state carries a `Date` and a `Time` separately, or bundles them in a
domain-specific group. The argument: a built-in instant would have to
commit to an epoch, a precision and a serialisation that every program
inherits whether or not they fit, and an epoch-based scalar invites
arithmetic that crosses calendar boundaries silently.

**Why Brava does not adopt it.** A `Date` + `Time` pair has no exact
difference and no defined order across a leap second or a zone, so
every program that records events would reinvent a timestamp. Fixing
one — TAI microseconds from year 1, the epoch of the proleptic calendar
itself, not an operating system's — makes differences exact and keeps
the civil breakdown a pure function.

### 9.20 Leap seconds ignored: civil time with `Second` in `0..59`

**Brava's rule:** "clocks and timers" (§17.14.3, §17.14.5
R-17-CLOCK-16/-19; chapter 13 §4).

**The alternative.** Brava uses civil time in which every minute has
exactly 60 seconds: `Second` is the range `0..59`, so the leap-second
reading `23:59:60` is unrepresentable and the arithmetic holds without
an externally maintained table. Leap-second-aware arithmetic, the
argument runs, breaks every `seconds(1)` + `seconds(1)` identity for a
benefit most applications cannot use.

**Why Brava does not adopt it.** Ignoring leap seconds makes a
recorded difference across one wrong by a second and leaves the
reading during one undefined. Doing the arithmetic on TAI keeps every
Duration identity exact; only the civil breakdown consults the table,
and the table is versioned library data, so its maintenance is a
library update rather than a language concern.

### 9.21 One signed millisecond `Duration`

**Brava's rule:** "clocks and timers" (§17.14.1 R-17-CLOCK-10/-11,
§13.4 R-13-DURATION-1; chapter 13 §2). R-17-CLOCK-2 is retired;
there is no `Concurrent.Duration`.

**The alternative.** A single `Duration` class, signed, stored as total
milliseconds. A second, magnitude-only duration would buy one
invariant at the cost of a parallel constructor and accessor set and a
conversion at every boundary between the two; the signed
representation keeps subtraction total. Sub-millisecond precision
serves instrument timing, not calendars and schedules.

**Why Brava does not adopt it.** Concurrency needs a wait duration as
well, so the single signed type would in practice sit beside a second
one, and the signed type lets a timeout be negative. Waits and measured
intervals are never negative, so the one Duration is unsigned;
totality comes from `elapsed` and `remaining` instead of subtraction,
and the only signed difference — between Timestamps — has its own type
that cannot reach a wait. Milliseconds are too coarse for control loops
and recorded timestamps; integer microseconds over the Timestamp span
fit in 59 bits, where nanoseconds would need 69 (chapter 13, section
2).

### 9.22 No monotonic clock in `Clock`

**Brava's rule:** "clocks and timers" (§17.14.2 R-17-CLOCK-12;
chapter 13 §1).

**The alternative.** The wall-clock surface stays minimal; interval
timing against a monotonic source is a profiling and instrumentation
concern that belongs with the platform gateway layer, not in the
calendar package.

**Why Brava does not adopt it.** Every timeout and every `sleep` is
interval timing, so leaving the monotonic clock to gateways would leave
the language's own waits without a defined clock. `Instant` makes the
monotonic clock the one waits run on, with its properties (never
stepped, slewed within a declared bound, counts suspend) fixed by the
specification.

### 9.23 The integer courier's name visible only to the standard library

**Brava's rule:** "Integral" (spec §2.2 R-02-COUNT-4; chapter 02 §4).

**The alternative.** The courier is named `UniversalInteger` and only
the standard library may write it; user code that writes the name is
rejected with `E_UNIVERSAL_INTEGER_NAME`. The argument: under Brava's
convention a capitalised name is a type, so documentation showing
`return Integer` would lead readers to write `a: Integer`;
`UniversalInteger` says what it is, is recognisably Ada's term, and is
long enough that nobody types it casually; and an invisible name needs
no rule.

**Why Brava does not adopt it.** It gives the library a privilege users
lack: `length()` can return any integer while a user function has to
pick one range type and force conversions on its callers. `Integral`
may be written in parameter and return types by any code, and is never
stored (`E_INTEGRAL_STORAGE`). `UniversalInteger` is the library's own
spelling of the same type. A ban on run-time arithmetic over
`Integral` values (`E_INTEGRAL_OP`) is not adopted: arithmetic is
exact, with checks only at binding.

### 9.24 Bare variant names resolved by the expected type

**Brava's rule:** "type-name calls and bare names" (spec §5.2.1
R-05-BARE-1/-2, §7.8.1 R-07-LIT-7; chapter 02 §15).

**The alternative.** When the expected union type is known from
context — the declared type of a variable, the return type of a
function, an argument's parameter type — variant names may be used
unqualified; and type parameters (capitalised) and value arguments
(lowercase or literals) are told apart by Brava's naming conventions.

**Why Brava does not adopt it.** The same bare name is legal in one
place and ambiguous in the next, depending on an expected type the
reader has to work out; and variants are spelled like types, so
spelling never tells types from values. Names resolve by lookup alone
(unique, or fixed by a `case` scrutinee); only literals take their
type from context.

### 9.25 Factory functions and the internal field-list constructor

**Brava's rule:** "constructors" (spec §7.4 R-07-CTOR-*; chapter 05
§9a).

**The alternative.** Inside a class body, the group-style constructor
`ClassName(member = value)` sets private members, and the class
provides public factory functions that validate inputs and return a
value built with that internal constructor; externally, classes
construct through factory functions.

**Why Brava does not adopt it.** Nothing marks a factory as
construction, and the internal form skips every precondition. A
declared `constructor`, called by the class name, assigning each field
once at top level, is the only path to an instance; its `require`
clauses always run. A class with a `Releasable` field has no template
constructor, which is stricter than letting a template constructor
*consume* its template (R-15-WITH-19).

### 9.26 Positional group construction and the positional template

**Brava's rule:** "one spelling for copy with changes" (spec §4.1
R-04-NAMED-1, §4.1.2 R-04-TEMPLATE-1; chapter 05 §8–9).

**The alternative.** Both forms are available for every group: values
may be supplied positionally in declared member order, the same call
convention functions have. A leading positional argument of the
group's *own* type triggers a template reading, "fill the rest from
this instance"; the form reuses existing punctuation with no new
operator or keyword and is no special case in the parser.

**Why Brava does not adopt it.** Classes copy through `from`, so groups
would have a second spelling for the same idea, and a positional first
argument that silently means "template". `from` means one thing
everywhere, and group construction is named-only, so no position
carries meaning in a group call.

### 9.27 Safe navigation `?.` and `value_or`

**Brava's rule:** "one mechanism for absent values" (spec §8.3
R-08-CHECK-6, §8.4 R-08-ONE-1; chapter 04 §2).

**The alternative.** A `?.` safe-navigation operator extends the `?`
check to chains: `order?.customer?.name` short-circuits to `NONE` if
any link is absent, without nested `if` blocks. A `value_or` function
supplies a default that is evaluated only if the reference is `NONE`
(retired id R-08-VALUE_OR-2).

**Why Brava does not adopt it.** No Brava function can leave an
argument unevaluated, so `value_or`'s signature would misdescribe it;
made ordinary it is five lines any user can write. Without it, a `?.`
chain still yields an `@T` that must be guarded, and a guard joined
with `and` already narrows each link. Two spellings for one test is
one too many.

### 9.28 Default parameter values

**Brava's rule:** "no default parameters" (spec §11.4
R-11-NODEFAULT-1; chapter 05 §9c).

**The alternative.** Function parameters may have default values;
parameters with defaults follow parameters without; default values are
compile-time constants or literals (retired ids R-11-DEFAULT-1..3).

**Why Brava does not adopt it.** Defaults duplicate overloading and
interfere with it; one mechanism (overloads for short calls, option
groups for many settings) is enough, and puts every default in visible
code.

### 9.29 Auto-derived compound assignment

**Brava's rule:** compound assignment is shorthand for its long form
(spec §1.5.3 R-01-OP_COMPOUND-6, R-01-NEQ-1; chapter 07 §6; §9.49);
R-01-OP_COMPOUND-5 is retired.

**The alternative.** A class implementing `+` automatically gets `+=`,
every compound operator being derivable from its underlying binary
form, with `/=` as divide-assign on `delta` and `digits` operands.

**Why Brava does not adopt it.** Per-type derived operators need four
rules and a caveat for a one-name saving, and `amount *= rate` hides
the conversion a `delta` product must name. `/=` means only the
rejected inequality.

### 9.30 Text is one type; a character is a one-character `String`

**Brava's rule:** "glyph enumerations and String as List(CodePoint)"
(spec §2.5.1–§2.5.4, §3.6 R-03-STRING-1; chapter 02 §8; §2.1 above).

**The alternative.** A single character in Unicode is not a
fixed-width value, and a `Char` type that covered code points but not
clusters would lie about what it represents, so `String` is the only
text type and indexing returns a one-character `String`. A character
is a `String` of length one and carries all of `String`'s operations;
code-point construction uses an explicit `String.from_code_point`
function. `String` is a UTF-8 class with its own indexing, iteration
and a checked constructor.

**Why Brava does not adopt it.** A one-character `String` is a code
point by another name, minus the type. Text would be a special type
with its own rules, other symbol sequences would get none of them, and
validity would need an invariant. As an enumeration, `CodePoint` is
exactly a code point — it claims nothing about clusters, which answers
the objection — and it has no invalid members. `String` is
`List(CodePoint)`, so text shares the one sequence mechanism, and
Featherweight Brava's string is the surface string.

### 9.31 `String` has two lengths; `from_bytes` panics on invalid input

**Brava's rule:** "glyph enumerations and String as List(CodePoint)"
(spec §3.7, §16.3.2 R-16-STR-1, §17.30 R-17-UTF8-15; chapter 02 §9).

**The alternative.** One `String` type with two explicit length
functions — `length` (code points) and `byte_length` (UTF-8 bytes) —
with `to_bytes`, a panicking `from_bytes` for byte content the program
already trusts, and `try_from_bytes` for untrusted data.

**Why Brava does not adopt it.** With strings as lists of code points
there is no byte representation to measure: bytes are one encoding
among several, made by a named codec (`Utf8.encode`,
`Utf8.byte_length`). A panicking decode is a data-dependent run-time
failure no proof can exclude; the one decode returns a `Result`, and
lossy decoding is named (`decode_replacing`).

### 9.32 `Initial_capital_snake` type names and single-letter type parameters

**Brava's rule:** "mixed-case type names and name skeletons" (spec
§1.1, §1.1.2 R-01-SKELETON-1..4, §11.3.1 R-11-SHADOW-2; chapter 08
§1).

**The alternative.** Type, package and contract names have an initial
capital and the remainder lowercase, with underscores between words
(`Half_way_point`); `Half_Way_Point` and camelCase are compile errors;
a single uppercase letter is a type parameter (`T`, `K`, `V`)
(R-01-IDENT_CASE-3/-4/-6/-9). The argument: the underscore convention
has exactly one interpretation, while CamelCase creates parsing
problems where an uppercase letter could signal a type boundary or
just a new word.

**Why Brava does not adopt it.** The underscore does double duty: it
separates words in values, constants and types alike, so only the
initial letter tells a type from a variable. Mixed case makes the
category visible in every letter of the name, and classifying by
letters alone, digits caseless, leaves no case like `D2` that is a
constant by one clause and a type parameter by another. The one
guarantee underscores give — two legal type names never differ only in
case, which matters because package names are directories on
case-insensitive file systems — is kept, and extended to underscore
confusables, by the skeleton rule. Type parameters are treated in
§9.47.

### 9.33 Reference syntax without `use Memory`

**Brava's rule:** "only `Core` is implicit" (spec §12.7.1 R-12-USE-5,
§12.12 R-12-PRELUDE-3; chapter 04 §1).

**The alternative.** Reference operations (`@T`, `NONE`, `?`) are
always available, with no import needed. The argument: reference types
are not a package but part of the core language, and requiring an
import amounts to ritual.

**Why Brava does not adopt it.** An implicit prelude grows into a
second, implicit import list whose contents a reader has to know by
heart. With `Core` alone implicit, every other capability a unit uses
is named at its top: a unit that deals in optional references says so
with `use Memory`, as a unit that deals in collections says `use
Collections`, and a unit that uses no indirection imports nothing.

### 9.34 `mutable` as a loan marker, with loan-only operations

**Brava's rule:** "one model for mutable" (spec §0.3.1 R-00-MUTABLE-7,
R-00-MUTABLE-17..21; chapter 03 §2).

**The alternative.** The `mutable` qualifier on a local marks the
*loan*: the variable may be lent, in place, to a function whose
parameter is declared `mutable`. A handful of operations exist only in
loan form (`clear`, `Priority_queue`'s `enqueue`/`dequeue`, the bulk
`[]=`), and a `mutable` variable may not be returned, sent through a
channel, stored in a group or class, passed to a plain (non-`mutable`)
parameter, or aliased. Side-effecting operations come as paired
persistent and mutating overloads beside rebinding.

**Why Brava does not adopt it.** It makes two models of mutation
coexist, and their rules contradict each other (one forbids `mutable`
parameters while another defines the loan; one forbids passing a
`mutable` to functions while another defines it). With one model,
`mutable` is no part of a program's meaning: rewriting each loan as a
parameter returned and rebound and deleting every other `mutable`
leaves the results unchanged. `mutable` is a guarantee that rebinding
happens in place; `clear`, `enqueue` and the bulk `[]=` return values;
only operations that both return an element and advance a collection
(`dequeue`, `Iterator.next`) are loans; and a `mutable` binding may be
read through an ordinary parameter, the caller being suspended.

### 9.35 Sinks as class instances dispatched through `method_address`

**Brava's rule:** "panic sinks are pure functions of the record" and
"no method_address; register function values" (spec §15.9.1
R-15-REG-2, §17.26; chapter 11 §12).

**The alternative.** A sink is an instance of a class implementing the
`Panic_sink` contract, registered as an object; the manifest's
deployment sink is a class implementing `Panic_sink` under the
C-export discipline of §16.8, and the runtime calls sinks through
`method_address`, a privileged intrinsic returning a code address typed
`@Byte`, on the claim that user code has no first-class function
values.

**Why Brava does not adopt it.** `method_address` steps outside the
type system in a language that has no `unsafe` escape hatch, and its
justification is false: Brava has function values. A stack of function
values is homogeneous and needs no run-time contract dispatch. A sink
is a top-level function of the record, registered by value with an
optional explicit configuration value; it carries no captured state,
consistent with nested functions, whose data must also be explicit.

### 9.36 Type parameters introduced by naming no visible type

**Brava's rule:** spec §11.4 R-11-TYPEPARAM-2, R-11-TYPEPARAM-3;
§11.3.1 R-11-SHADOW-2; chapter 08.

**The alternative.** With mixed-case names, where no spelling marks a
placeholder, a type parameter is recognised by its introduction form
or, elsewhere in a signature, by naming no visible type: a name that
names none introduces a type parameter, which every later occurrence
in the signature and body denotes. Generic free functions such as
`first(s: List(Element))` rely on it.

**Why Brava does not adopt it.** It makes a misspelt type name silently
introduce a generic placeholder: `List(Ammount)` compiles as a generic
function and the error, if any, appears at a distant call. An unknown
type name is an undeclared-name error, and a type parameter is
recognised by its spelling (§9.47).

### 9.37 Value semantics for reads of a `mutable` binding

**Brava's rule:** spec §0.3.1 R-00-MUTABLE-21, R-00-MUTABLE-22; §12
R-12-MULTIFILE-9.

**The alternative.** A `mutable` binding passed to an ordinary
parameter is read with value semantics: whatever the callee returns or
stores is an independent value, unaffected by later in-place
rebinding. A callee may keep what it reads, so the implementation has
to copy before the next in-place update whenever a read might have
retained the value, and the in-place guarantee of `mutable` becomes
"no copy unless a read retained it".

**Why Brava does not adopt it.** The point of `mutable` is a guarantee,
not a hint; a guarantee with a data-dependent exception is a hint. A
read is a read-only borrow, the rule `Releasable` owners and captured
`with` bindings also follow: the callee may use the value but not keep
it — no return, store, send or panic with it or a collection or class
part of it. Whether a function retains a parameter is inferred and
exported in `.bravai`, so the check is static and modular, and
rebinding a `mutable` binding never copies.

### 9.38 A minimum proof power that implementations may exceed

**Brava's rule:** spec §0.1.1 R-00-VERIFY-7, R-00-VERIFY-8; chapter
11.

**The alternative.** The minimum proof power is specified (interval
analysis, trip counts, invariants) so that an accepted program does not
depend on a cleverer compiler; an implementation may prove more, with
any solver running as a separate, checked process.

**Why Brava does not adopt it.** A minimum guarantees only one
direction: every program the minimal analysis accepts is accepted
everywhere, but a program accepted by a stronger compiler may be
rejected by another, so portability between compilers is lost exactly
where proof matters. Acceptance is what the specified analysis proves,
no more and no less; the reference interpreter of the formal core is
to define it.

### 9.39 `sum` of an empty sequence panics

**Brava's rule:** spec §17.2 R-17-QUERY-5, R-17-QUERY-33; chapter 02.

**The alternative.** `sum` and `average` on an empty sequence panic.
`Numeric` does not require a zero element, because numeric-like user
types (arbitrary-dimension Matrix, arbitrary-rank Tensor) may have no
natural zero, and an empty fold has no answer to invent. With logic
panics proven absent, the panic is a proof obligation, `require
count(s) >= 1` on every `sum`.

**Why Brava does not adopt it.** `Numeric` is satisfied only by integer
ranges, `digits` and `delta` types, every one of which has a zero, so
the argument's premise does not hold; and the obligation forces a
non-emptiness proof on every total, where the empty total is 0 by the
usual convention of mathematics. `sum` of empty is the additive
identity; `average`, which genuinely has no answer, keeps the
obligation.

### 9.40 Optional annotation on `with` and `select` bindings

**Brava's rule:** spec §15.4 R-15-WITH-23, §13.3 R-13-SELECT-6, §4.7
R-04-ANNOT-2, §11.3.2 R-11-ANNOT-3; EBNF `with_stmt`,
`select_branch`.

**The alternative.** Every declaration is annotated, but two forms
beside the `for` variable are inferred: a `with` binding's annotation
is optional (needed when the expression has no type of its own, e.g.
`List()`), and a `select` branch binding takes the channel's element
type without one.

**Why Brava does not adopt it.** An exception that depends on whether
the expression happens to fix a type is the
inference-with-disambiguation rule chapter 08 §5 rejects. A `with`
binding owns a resource for a whole block, so its type is exactly what
a reader wants stated, and a `select` binding is a declaration like
any other. Only the `for` variable, whose type is fixed by its
iterable in the same line, is inferred.

### 9.41 Integral real values printed without a decimal point

**Brava's rule:** spec §17.5 R-17-FORMAT-2, R-17-FORMAT-3; chapter 02.

**The alternative.** The ECMAScript Number-to-String rule taken whole
(decision 2.14), including its integral case: a value with no
fractional digits prints without a decimal point (`3` for `3.0`), and
a `delta 1.0` type prints no places.

**Why Brava does not adopt it.** ECMAScript has one number type, so it
has no reason to mark a value as real. Brava keeps integers and reals
apart (no implicit conversion, §2.10), and its output is often read
back — by people, by other programs, by `Discrete.parse`-style readers
— where `3` names an integer. A real always shows a decimal point
(`3.0`, `1.0e+22`); the shortest-digits and exponent rule otherwise
applies.

### 9.42 `Map.merge` where the second map wins

**Brava's rule:** spec §17.1.3 R-17-MAP-4, §7 R-07-MERGE-2; chapter
06.

**The alternative.** `merge(a, b)` lets `b` win on a key conflict, with
`merge(defaults, overrides)` as the idiom: the argument order is the
policy.

**Why Brava does not adopt it.** A last-one-wins merge discards a value
with nothing in the source to say a value was discarded — the same
silent choice decision 2.15 rejects for duplicate keys in literals. The
policy is a required argument, `merge(a, b, resolve = f)` with `f(key,
value_a, value_b)`, so a reader sees how each conflict is decided and
an accidental argument swap cannot change results silently. Keeping
one side is a two-line function.

### 9.43 A fixed exit code for `ForeignFault`

**Brava's rule:** spec §15.1.1 R-15-EXIT-3, §14.3.2 R-14-MANIFEST-19;
chapter 11.

**The alternative.** A fixed exit code, 139 (`128 + SIGSEGV`), not
overridable by `set_exit_code` (no user sink runs): one code on every
host and every deployment.

**Why Brava does not adopt it.** The run-time half holds — after a
fault no user code runs, so nothing may change the code then. But which
number a supervisor, CI system or watchdog expects is a property of the
deployment, not of the language, and the manifest is where a build
states such facts. The code is the manifest field
`foreign_fault_exit_code` (default 139, never 0), fixed at build time.

### 9.44 ASCII-named case and class operations in the core

**Brava's rule:** spec §3.7 R-03-OPS_GLYPH-1, §17.22.1 R-17-PARSE-7
(R-19-CLASS-1 is retired); chapter 14.

**The alternative.** The core keeps case, trim and character-class
functions as pure functions with the restriction in the name —
`ascii_trim`, `ascii_upper`, `ascii_lower`, `ascii_equal_ignore_case`
(retired id R-03-OPS_ASCII-1) — and Parse keeps the atoms `digit`,
`letter`, `upper`, `lower`, `word_char` (ASCII) with `utf_digit`,
`utf_letter`, `utf_upper`, `utf_lower`, `utf_word_char` (Unicode
categories).

**Why Brava does not adopt it.** What a letter, a digit or a capital is
depends on the script, the language and the Unicode version; an
ASCII-only answer is wrong for most of the world's text and a Unicode
answer drags a versioned table into every program. The core states
neither. Brava lets a program say exactly which glyphs it means — a
subset such as `type Digit is "0".."9"` (§2.5.4) — so Parse matches
any declared subset with `member_of` (and `boundary_of` in place of
`word_boundary`), and case mappings are ordinary functions over those
subsets, written by the program or taken from a non-core package that
pins its tables. `whitespace()` is in the core: it is four named code
points, not a category.

### 9.45 Calls through stored function values impure and open

**Brava's rule:** spec §11.7.1 R-11-FNTYPE-1..4, §0.2 R-00-PURITY-5,
§15.3 R-15-TRY-8; EBNF `type_expr`, `fn_type_panics`; chapters 05, 11.

**The alternative.** A call through a function-typed parameter is
parametric (resolved at each call site, recorded as such in the
interface); any other function-value call (field, collection, call
result) is impure and makes the `try` union open (`when others`
required). Panic sets in function types are rejected as more precise
but making every function-typed parameter carry panic notation —
Java's checked-exceptions route.

**Why Brava does not adopt it.** The open rule makes every stored
callback infect its caller: a pure, non-panicking handler read from a
table makes the calling function impure and forces `when others` on
every surrounding `try`, and with it the loss of an exhaustive handler.
A function type states its effects, with the strictest as the default,
and the check is made where a value is created — locally, in whichever
package creates it — so the precision survives separate compilation.
The notation objection is answered by the default: the common callback
is written without any, and a library that accepts anything says
`panics any` once, while its callers keep the parametric precision of
R-00-PURITY-5. Retention is deliberately not part of function types
(R-11-FNTYPE-4): it matters only for passing a `mutable` binding to a
stored function value, a rare case the conservative rule rejects
safely.

### 9.46 Layout decoding only in gateways

**Brava's rule:** spec §16.11 R-16-LAYOUT-11, R-16-LAYOUT-12, §17.32;
chapters 02, 12.

**The alternative.** `Raw` exists only inside gateways: gateways decode
before returning and encode after receiving, Brava-facing signatures
carry only domain types, and no generic byte type exists. `Raw`,
`decode` and `encode` live in `Hardware`, gateway-only.

**Why Brava does not adopt it.** Bytes reach ordinary code anyway: a
file's contents, a message payload, a hash input. With decoding
confined to gateways, a program holding bytes would have to send them
back through a gateway to parse them, so pure parsing would become
impure by placement. Brava has `Byte`, and `Hardware.Raw` is
gateway-only, but the same layouts work over `List(Byte)` everywhere
(`Layout.decode` / `Layout.encode`), so parsing bytes in hand is pure,
verified Brava. The principle holds as a preference, not a
prohibition: Brava-facing APIs pass typed values; `List(Byte)` is for
opaque content and byte algorithms.

### 9.47 Type parameters as words, introduced by declaration

**Brava's rule:** spec §1.1 R-01-IDENT_CASE-13, R-01-SHORT_NAME-1;
§11.3.1 R-11-SHADOW-2; §11.4 R-11-TYPEPARAM-3, R-11-TYPEPARAM-4
(R-11-TYPEPARAM-2 is retired); chapter 08 §1.

**The alternative.** Type parameters are words that follow the type
rule — `Element`, `Key`, `Value`, `Target` — with `T`, `K` and `V`
legal nowhere. A word is told from a type only by context: by naming
no visible type (§9.36), or by explicit introduction — a type-parameter
list after a free function's name (`function first(Element)(items:
List(Element)) return Element`), a `type` parameter, or `Name:
Contract`. Single-character names are legal only as `for` variables and
parameters.

**Why Brava does not adopt it.** Generic functions rarely have more
than two or three type parameters, and `T`, `K` and `V` are universally
understood. With the single-capital-letter spelling reserved for type
parameters, a generic is obvious at every use, and typo safety needs no
scope lookup: every type name has two or more characters, so
`List(Strng)` is an undeclared-name error, and no import can change a
signature's meaning — under word names a package declaring `Element`
would capture every signature that uses the word (the XML package's
element type is `XmlElement` for this reason). No declaration grammar
is needed, as with OCaml's `'a`. The other alternatives are rejected:
word names recognised by elimination (typos silently generic, imports
change meaning); the list after the function name (its double
parentheses read as currying); a leading `generic Element function …`
(a new keyword, two styles, the name pushed right); a sigil plus a
word, `!Element` or `$Element` (noisy, and `!` reads as "not").

### 9.48 Subscripts proven by interval analysis alone

**Brava's rule:** spec §2.13 R-02-POS-1..7; §0.1.1 R-00-VERIFY-4,
R-00-VERIFY-7; §9.5 R-09-RANGE-5, R-09-RANGE-8; §10.3 R-10-LOOP-5;
§11.4 R-11-POSPARAM-1; §17.1.1 R-17-LIST-1, R-17-LIST-3,
R-17-LIST-12; chapter 02 §17.

**The alternative.** An index has to be proven in `1..count(s)`, and
the ranged loop `for i in 1..count(list)` with `list[i]` in its body is
the idiom, with the prover assumed to relate `i` to the list's length.
The prover is fixed to interval analysis and may not use relational
domains (R-00-VERIFY-7).

**Why Brava does not adopt it.** The two cannot both stand: intervals
know `i` and `count(list)` each lie in `1..MAX_LENGTH`, never that one
is at most the other, so the idiom is unprovable. Three answers are
possible. (A) One fixed relational fact, `x + k <= count(c)`, built
into the analysis: it works, but it is an admitted exception to
R-00-VERIFY-7, and fixed proof power is what makes acceptance
identical across compilers. (B) Intervals only, with `get` and
iterators for everything else: minimal, but index algorithms — binary
search, swaps, two-pointer scans — then carry `NONE` branches that
cannot happen. Forbidding `for i in 1..count(list)` is rejected too:
the loop is harmless; the unproven subscript is the issue. Brava's
answer: positions as types (`Position(xs)`, the `Fin n` solution of
dependent type theory, Ada's `A'Range`, Scala's path-dependent types),
restricted to dependence on a list binding and killed on reassignment,
so the relation lives in a type, the analysis stays interval-based,
and a subscript by a position needs no proof. `insert` takes a
position in `1..count(s)` like every other index (inserting at the end
is `append`).

### 9.49 No compound assignment

**Brava's rule:** "compound assignment as shorthand" (spec §1.5.3
R-01-OP_COMPOUND-6; chapter 07 §6).

**The alternative.** There are no compound assignment operators:
`+=`, `-=`, `*=`, `**=` and `&=` are not operators of Brava
(retired id R-01-OP_COMPOUND-5).

**Why Brava does not adopt it.** Programmers expect the update idiom,
and the objections to compound assignment (§9.29) are to a per-type
design, not to the shorthand: defined as exactly its long form,
compound assignment has no rules of its own and hides no conversion.
`/=` is excluded, so `/=` keeps its one meaning (§9.29).
