# 01. Philosophy

Brava has a handful of load-bearing principles that determine every other
decision. None of them are original. All of them have been compromised by
mainstream languages in ways that produced the bugs Brava exists to prevent.


## 1. Purity is a place, not a type

A Brava function is either pure or it isn't, and which one it is can be
decided by the compiler without any annotation from the programmer. The
mechanism is structural: impurity lives in gateways (§16). A gateway is a
top-level construct that holds every `is external` and `callback`
declaration in the program and every impure `is intrinsic` binding
(verified-pure intrinsics may also sit in ordinary packages, §16.9.9).
The impure leaves are the gateway functions and the build-bound
`is separate` functions (§0.2, §11.1.3); the compiler marks every
function that transitively calls an impure leaf as impure; everything
else is pure.

We considered Haskell's `IO` monad (pervasive type infection), Koka/Frank
effect systems (explicit effect rows on every signature), and "just trust
the programmer" (C, Go). The first two make every signature carry
information about which libraries the body calls; the third gives the
compiler nothing to work with. A gateway is a place. Place-based impurity
keeps the function's type signature clean, gives the compiler a whole-program
call-graph analysis without annotations, and lets a reader find every
impurity in a codebase by listing the gateway files.

The consequence that matters: the compiler can reorder, memoise,
parallelise, and offload pure functions freely. A pure function with a
mutable local is still pure (§0.3.1) because the mutation is private scratch
work, invisible outside the function. Purity analysis fires automatically and
is cheap to run.


## 2. Safety is structural

A class of failures that most languages leave to programmer discipline
— data races, out-of-range values, null dereferences, resource leaks,
iterator invalidation, stale authentication tokens — is handled by
Brava's type system or its grammar. The compiler enforces the
guarantee whole-programme; the failure either fails to compile or
surfaces at a defined point at runtime.

- **Tasks own their mutable state** (§0.3.1, §13). Mutable variables
  are local to the function that declares them; values sent through
  channels are immutable; class fields are immutable from the
  perspective of every caller (§7.4.1).
- **Range types check at binding, at compile time** (§2.1, §2.8,
  §0.1.1). A `type Score is 0..100` accepts a computed value only where
  the compiler proves it lies in `0..100`; an unproven binding is a
  compile error naming the worst case, so `RangeOverflow` never
  reaches an accepted program.
- **Optional values use `@T`** (§8.2, §8.3). `NONE` inhabits only `@T`
  types; access to an `@T` value passes through the `?` guard.
- **Releasable values bind to `with`** (§15.4). A `Releasable` value
  is consumed by a `with` block at its receiving call site, which
  bounds its lifetime structurally.
- **Iterators capture snapshots** (§7.8). Collections are value types;
  an iterator sees the value at the moment of its creation, unaffected
  by later assignments to the underlying variable.

The common pattern: build the guarantee into the type system or the
grammar so the compiler verifies it whole-programme.


## 3. Performance is the compiler's problem

Brava's types describe the values the program uses, not the registers the
CPU happens to have. A `Score` is a number between 0 and 100, not a `uint8`.
A `Currency` is a decimal with two fractional digits, not a `double`. A
`List` is a growable ordered collection, not a heap-allocated slice.

The programmer declares intent. The compiler chooses the representation.
Range types compile to the narrowest machine integer that fits. Persistent
collection operations compile to in-place mutation when liveness analysis
proves the old value is dead (§0.4, §7.8's dead-value optimisation).
Reference counts are elided when escape analysis proves they would always be
zero. Generic types monomorphise in the production backend.

The programmer who needs hardware-level control writes a gateway and uses
`Hardware.Int32`, `Hardware.Float64`, `Hardware.Vec4F32`, and platform
intrinsics (§16, §17's Hardware package). Outside gateways, the machine
representation is invisible.

This is a sharp departure from C and C++, where the representation *is* the
type. It is a closer parallel to Ada, which also defines types by their
range and lets the compiler choose the machine width. Brava goes further than
Ada by hiding pointer semantics, allocation strategy, and integer width
uniformly, behind one abstraction surface.


## 4. Features must earn their place

Brava starts small and adds a feature only when its absence causes
real harm. The surface — types, gateways, contracts, tasks, channels,
ranges, the four collection families, `Result`, panic with `try` and
`with` — covers the design space directly. Chapter 15 enumerates the
alternatives that were considered and the reasoning for each
decision.

The dual principle is that *every feature that exists must be
complete and single-purpose*. `try` handles panics. `with` handles
resources. Channels carry values. Functions return values or named
groups. Each construct does one thing thoroughly and composes with
the others through explicit interfaces.


## 5. Verifiability over cleverness

Brava's surface is designed to be read by a human at code review and by the
compiler at compile time, with the same unambiguous meaning to both. This
produces several recurring patterns:

- Every name within a function refers to exactly one declaration
  (§11.3.1). A reader never has to ask which `x` is meant.
- Every declaration has a type annotation (§11.3.2), except `for` loop
  variables, whose type is inferred from the iterable (§10.3).
- Every call graph is visible. All functions are named at their
  definition site; a nested function passed as an argument is referred
  to by name (§11.6).
- Every compound statement uses the same shape: header, newline,
  indented body, `end KIND` closer.
- Every operator has a fixed precedence and associativity, stated once
  in an eight-tier table (§9.1). Mixing any two of `and`/`or`/`xor`
  requires parentheses, and comparison chaining (`a < b < c`) is a
  compile error; the precedence table is the only operator dispatch
  table in the language.

Clever parses, clever type inference, and clever operator precedence all
produce code that compiles but cannot be safely refactored. Brava's surface
is boringly uniform on purpose.


## 6. Swiss intellectual lineage

Wirth — Algol-W, Pascal, Modula, Oberon — wrote languages with full English
keywords (`PROCEDURE`, `BEGIN`, `END`, `RECORD`), small surfaces, clear
separation between interface and implementation, and a bias toward single-
pass compilability that produced very fast compilers on very small
machines. Ada extended the tradition with range types, package structure,
tasks, and strong typing. Brava continues the line with modifications that
the intervening fifty years of programming experience suggests:

- Full English keywords (`function`, not `func`; `return`, not `ret`).
- Explicit `end` closers with repeated names (`end Vector`, `end open_port`).
- Standard library names spell in full (`byte_length`, `code_point`).
- Ranges as first-class types (Ada's contribution, kept).
- Packages with `public`/`internal`/`private` zones (Ada's `with` and
  `package body`, refactored; §12).
- Tasks with typed channels instead of Ada's rendezvous (borrowed from
  Go/Erlang, adapted to the immutable-values regime).
- Declarations at point of use rather than top of function (departure from
  the Wirth/Ada tradition; the readability benefit of putting the
  declaration next to the first use outweighs the single-pass benefit that
  modern compilers no longer need).

The bullets above describe surface and module changes. Four deeper
properties are structural to the language:

- **Purity is inferred from gateway placement** (§16). Every
  `is external`, `is intrinsic`, and `callback` declaration lives in a
  gateway file. The compiler marks every function transitively
  reachable from a gateway as impure and every other function as pure.
  The analysis runs on every compile, covers the whole programme, and
  lets the optimiser reorder, memoise, parallelise, and offload pure
  functions freely.
- **Tasks own their mutable state.** Cross-task communication is
  through channels carrying immutable values (§13); class fields are
  immutable from the perspective of every caller (§7.4.1); mutable
  locals are confined to their declaring function (§0.3). Concurrency safety
  follows from the construction and the compiler verifies it
  whole-programme without any annotation from the programmer.
- **Collections are values.** An iterator captures a snapshot at
  creation; later assignments to the underlying variable produce a new
  value and leave the snapshot intact (§07.8). The compiler's liveness
  pass rewrites persistent operations to in-place mutation when the
  old value is dead, so the snapshot abstraction costs the same as
  direct mutation in the common case.
- **Expected failures return `Result(T, E)`; bugs panic.** The boundary
  is whether untrusted input can trigger the failure: if it can, the
  function returns `Result` and the caller destructures it; if it
  cannot, the function panics, and a `try` block can catch the panic
  payload as an ordinary value (§15). The distinction shapes every
  stdlib signature.

The four properties share a structure: each is a consequence of the
gateway/non-gateway split and the value/reference split, both verified
whole-programme on every compile. The gateway is the single exception
surface — every external call, every machine-level type, and every C
interop point sits inside a gateway file, and the compiler treats
anything reachable from a gateway accordingly.

The lineage is deliberate. Brava is a language for people who liked Pascal
and Modula, found Ada's discipline admirable, and have spent decades since
working in languages that lost that discipline for reasons that now look
small compared to the bugs they introduced.


## 7. The target audience

Brava is for experienced engineers writing applications in domains where
wrong answers cost real money, real time, or real safety: embedded control,
robotics, audio DSP, financial systems, hardware simulation, game engines,
scientific instruments, long-running services. It is not a teaching
language (though its surface is simple enough to teach), not a scripting
language (though it compiles fast enough to feel scripted), and not a
research vehicle for type-theoretic experiments.

The programmer Brava is aimed at knows what a hash map is, understands why
`0.1 + 0.2 != 0.3`, has at least one scar from a data race, has written
production code in a language with a garbage collector and another without,
and treats the compiler as a collaborator who catches the bugs the
programmer would otherwise write. The language design is calibrated for
that reader.
