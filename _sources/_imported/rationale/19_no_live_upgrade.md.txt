# 19. No live upgrade

A Brava programme runs one fixed code version for its lifetime. New
code arrives by replacing the process. This chapter records the
assumptions Brava's design rests on — whole-programme analyses at
link time, reference-counting discipline, value semantics,
compile-time contract dispatch, closed panic-type inference,
syntactic resource lifetimes — and walks through why Erlang-style
hot swap, OTP-style supervised replacement, and Smalltalk- or
Lisp-style image mutation are incompatible with each of them.


## 1. One process, one code version

A running Brava process executes the code it was launched with for
its entire lifetime. Replacing the code means terminating the
process and starting a new one.

The `.bravai` linkage format, fixed in v2.2, encodes this commitment:
a binary's package set is determined at link time and stable for the
process lifetime. The runtime serves one fixed code image, and every
call site resolves to that image's address at link time.


## 2. What live upgrade would require

To make this concrete, the capability Brava is *not* building has
the following moving parts:

- **Indirection at every call site.** Calls into a hot-swappable
  package go through a per-package vtable or jump table that the
  runtime can rewrite. The first version of Erlang's hot swap
  worked exactly this way, with the dispatcher consulting a code
  server at every external call.
- **Old-version retention.** The previous version of a module
  cannot be unloaded immediately on swap, because in-flight calls
  are still executing it. Erlang keeps the previous version
  available until every process has either finished or made a
  fully-qualified call to the new version. This is two generations
  of code, simultaneously, in the same address space.
- **State migration.** Long-running processes hold state. New
  code typically expects state in a different shape. Either the
  language provides a structured migration story (Erlang's
  `code_change/3` callback, Akka's persistence event-sourcing) or
  upgrades silently corrupt state. Both approaches are large
  design surfaces.
- **A trusted reload mechanism.** Code arrives from somewhere —
  a build server, a deployment tool, a development REPL — and the
  runtime must decide whether to accept it. This is a security
  surface most languages punt on; it cannot be punted on for
  high-integrity systems.
- **Loss of whole-programme analysis.** Optimisations that depend
  on the global call graph (panic-type inference, escape analysis,
  in-place mutation, monomorphisation, auto-parallelisation) are
  invalidated by code that can be replaced. Either the optimiser
  conservatively assumes any external call may behave arbitrarily
  (large performance loss) or each swap forces re-optimisation
  (large latency cost).

This is a coherent feature when it's present. It is not something
that can be retrofitted to a runtime that wasn't designed for it.


## 3. Brava's link-time commitments

Each of the following is a Brava design commitment that depends on
the call graph being closed at link time. Live upgrade would
invalidate the assumption.

**Whole-programme purity classification.** Purity is computed by
gateway-reachability across the entire call graph. A package
loaded after the binary was built has not been classified, and
classification cannot be done locally. Either the new package's
purity is unknown (defeating the parallelisation, memoisation, and
reordering claims) or the entire binary must be reanalysed against
the new package (which means stopping the world, which means
restart-equivalent semantics).

**Reference counting.** RC requires every reference produced or
discarded to be paired with a counter update. The compiler emits
these updates inline, threaded through the optimiser. Replacing a
function changes which references it produces, but the RC
operations on the *callers* are baked into the callers' code. New
code interacting with old data, or vice versa, can leak references
or double-decrement them. Tracing GC tolerates this naturally; RC
does not.

**Value semantics.** Erlang's hot swap works in part because
processes share nothing — every cross-process reference is a copy.
A new module version has no live data structures to be compatible
with; only message formats need migrating, and even those can be
versioned at the protocol level. Brava also forbids shared mutable
state, which sounds similar but is not the same: Brava's structures
are passed by value within a process, and many in-flight values
would be live across an upgrade. State migration becomes per-call-
stack, not per-process.

**Compile-time contract dispatch.** Polymorphism is via contracts,
resolved by monomorphisation at compile time. Every polymorphic call
site lowers to a direct call. Adding runtime indirection across
those sites for upgrade purposes would invert the design — contracts
are compile-time precisely so that polymorphism costs the same as a
direct call.

**Closed panic-type catalogue.** The set of panic types raised by
a `try` block is computed by call-graph reachability. New code
introduces new panic types invisible to the existing `try` block,
which means either the existing `try` block silently fails to
catch them (correctness bug) or every `try` block must be
recompiled when any reachable code changes (restart-equivalent).

**`with` and Releasable.** Resource lifetimes are bound to syntactic
scopes. A live upgrade that changes the resource-acquisition pattern
of a function leaves existing stack frames running the old pattern;
their `release` calls expect the old data layout. Crash-free
unwinding through mixed-version stack frames is a research
problem, not a feature.

**Local reasoning rests on compile-time invariants.** Optional values
through `@T` and the `Result`/panic split give the programmer strong
local reasoning, and that reasoning assumes the code in scope is the
code it was compiled against. A swap breaks the assumption silently —
the runtime carries no check that the callee on the wire is the same
shape as the callee the caller was lowered against.

The pattern in this list: every one of Brava's safety claims rests
on whole-programme analysis or compile-time invariants. Live
upgrade is the operation that invalidates whole-programme analysis
and bypasses compile-time invariants. The two cannot coexist
without weakening one.


## 4. The class of systems Brava covers

Brava's model fits a broad class of programmes: batch jobs,
command-line tools, build systems, compilers, parsers, analysis
pipelines, scientific computing, embedded controllers, operating
system kernels, code generators, data converters, web applications
behind a process supervisor, anything that can tolerate restart on
change. This is most software.

Modern container orchestrators restart processes in milliseconds.
Most "uptime" requirements turn out to be about availability of
*service*, not of *process*: process churn behind a load balancer
satisfies the service-availability requirement directly.

The systems that need language-level hot swap are a narrower class:

- **Carrier-grade telecom switches.** Five-nines availability with
  rolling code updates. The Erlang use case.
- **Long-running interactive sessions.** A REPL that retains its
  history across edits. Smalltalk and Lisp images.
- **Trading systems with sub-second deployment requirements.** Some
  firms genuinely need to push code without dropping a market
  connection. Most use C++ with bespoke loaders.
- **Game servers with persistent worlds.** Same family of
  requirements; usually solved with sharding and proxy layers.

For each of these, Erlang, Elixir, Smalltalk, or Lisp are the right
answer — they have decades of dedicated runtime evolution behind them
on exactly this axis.


## 5. Why this is the honest answer for a one-person language

Live upgrade is one of the most expensive features a language can
take on. Erlang/OTP took decades and a dedicated language design
for telecom. Smalltalk and Lisp grew it organically over decades
of mutation-friendly runtime evolution. Both required the runtime
team to maintain it as a primary concern, with extensive testing
and tooling, for the entire life of the language.

Brava is one person. Claiming live-upgrade compatibility would be
asserting that a future Brava operator at a telecom company —
running carrier-grade infrastructure on a language designed by
one retired engineer — would find the implementation reliable
enough to bet on. That assertion is not credible at v1, will not
be credible at v2, and will likely never be credible in this
project's foreseeable lifetime.

The honest position is: "Brava is a careful language for
restart-tolerant programmes. If your problem requires hot swap,
use Erlang or Elixir; they are excellent at exactly that, and
nothing this project produces will compete with them on that
axis."


## 6. The BrOS escape hatch

One context where live upgrade can be revisited: BrOS, the
operating-system project Brava is intended to support eventually.

OS kernels have requirements that differ from application code.
Running kernels can need to load modules (drivers, filesystems)
without rebooting. The "process restarts" answer does not apply to
the kernel itself. A kernel-specific module loader, with explicit
versioning and explicit ABI between modules, is a reasonable
extension to the BrOS-targeted variant of the runtime.

This is allowed because it is bounded:

- It applies only to BrOS targets, not general Brava deployments.
- It is module loading, not module replacement (no swap of
  running code).
- The module ABI is hand-designed and explicit, not derived from
  whole-programme analysis.
- It is opt-in per build target; an application Brava binary
  cannot accidentally inherit kernel-style module loading.

If BrOS work surfaces concrete pressure to extend this further,
the question can be reopened — but for the BrOS variant only, and
the reopening must address every item in §3 above with a concrete
proposal, not a wave at "we'll figure it out".


## 7. What this binds

The decision binds the following:

- **`.bravai` format** is whole-programme-link-time-final. No
  field reserved for module replacement. No vtables emitted that
  could be redirected.
- **The runtime** has no code-loading API. No `load_package`,
  no `replace_function`, no eval. The build produces the binary;
  the binary is the programme.
- **Whole-programme analyses** (panic inference, escape
  analysis, auto-parallelisation, in-place collection update) may
  assume the call graph is closed at link time. They do not need
  to defend against post-link code changes.
- **The rationale stays here.** When a future contributor
  asks "could we add hot reload for development?",
  this chapter is the answer. The answer is no, and the reason is
  not arbitrary.


## Summary

Brava is for restart-tolerant programmes. The class of programmes
this covers is most of them: batch jobs, command-line tools,
services behind a process supervisor, embedded controllers,
kernels, scientific computing, and so on.

The link-time commitments — whole-programme purity classification,
RC discipline, value semantics, contract-based polymorphism,
panic-type inference, and `with`-bound lifetimes — depend on the
call graph being closed at link time. Erlang and Elixir target the
narrower class of systems that need carrier-grade hot swap; their
runtime evolution is decades deep, and Brava does not compete on
that axis.

The BrOS target may revisit a bounded form of module loading for
kernel use, with an explicit per-module ABI rather than
whole-programme analysis.
