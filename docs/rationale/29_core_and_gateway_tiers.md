# 29. Core and gateway tiers

Purity tells a reader what a function does. A tier tells a reader what an
import does. This chapter explains why Brava classifies units as well as
functions, where the line between the two tiers falls, and what the line
costs and buys. The normative text is §0.2.2 (R-00-TIER-1..5); the
concurrency split it relies on is §13.0 (R-13-DET-1..7).


## 1. The question a reader asks

A reviewer opening a Brava program asks a plain question: can this program
take input from anywhere but its arguments? Purity answers it for one
function at a time, by following the call graph. A reviewer facing forty
packages wants the answer from the import list.

The answer has to be reliable for the reader to lean on it. A convention
("packages named `*Pure` are pure") drifts; a declaration drifts a little
more slowly; a computed fact does not drift at all. Brava already computes
purity from the call graph (R-00-PURITY-5), so the tier is computed the
same way and recorded in the unit's interface.


## 2. What others did

Ada's categorisation pragmas (`Pure`, `Preelaborate`) classify whole
units, and the classification restricts what the unit may `with`. Brava
adopts the shape: a unit-level property, closed under imports. Haskell
places effects in the type of the function, which gives the same
guarantee at finer grain and at the price of threading the effect through
every signature. Brava keeps signatures free of effect annotations
(function *types* state them, R-11-FNTYPE-1) and reads the effect from the
call graph, so the tier gives the coarse answer while purity keeps the
fine one.


## 3. What Brava chose

Two tiers. A unit is **Core tier** when it declares nothing that reaches
outside the task (`is external` of either form, `callback`, `is exported`,
an intrinsic outside the allowlist, an `is separate` slot) and `use`s only
Core-tier units. Every other unit is **gateway tier**, which includes
every package built on a gateway.

Three consequences follow, and each is the point of the design:

- **A Core-only program is deterministic.** It runs as one task, and for
  given entry arguments it yields the same results, panics and outputs on
  every run and every implementation (R-00-TIER-2). The machine's capacity is an input with a
  defined outcome (`AllocationFailure`), and floating point is reproducible
  (R-02-FLOAT-REPRO-1), so neither weakens the claim.
- **The import list is the audit.** `use Clock` or `use Concurrent` marks
  a program as taking input from outside its task; its absence from the
  list is a statement the reviewer can rely on.
- **The standard library is held to its own rule.** A package the library
  names Core tier either computes as Core tier or is rejected
  (`E_CORE_TIER`, R-00-TIER-3). The library has the same obligations as
  any program.


## 4. Why the tier is computed

A declared tier would need a keyword, a place in the grammar and a check
that the declaration matches the body. A computed tier is the check. It
also tracks refactoring: moving one `is external` into a package changes
the tier of that package and of everything that imports it, which is the
information the reader needs.


## 5. Where tasks fall

Concurrency is the hard case. Core is single-task: `Task`, `Channel` and
`Concurrent` are all gateway tier (§13.0, R-00-TIER-2), so a program that
starts a task names a gateway-tier package in its imports. In this chapter
the phrase "the outside world" therefore means the operating system and the
other tasks, not only foreign code.

An earlier design drew the line inside concurrency, by one question: does
the result depend on the schedule? A channel with one sender and one
receiver, both single-holder, and blocking operations only, yields the
same final state on every schedule, because an enabled operation stays
enabled until its owner acts (R-13-DET-3); fork-join has the same
property. That design kept `Task` and `Channel` in Core and sent only the
timing-dependent operations — `try_send`, `try_receive`, `select` and its
timeout, shared ends, `kill`, `panic_to` and remote links — to
`Concurrent`. It was withdrawn because the values being the same on every
schedule is not enough: the schedule still reaches a program with tasks
through its panics — where a cancellation lands, whether a child's sink
walk runs before it, and which task meets an `AllocationFailure`. Those
gaps could be closed rule by rule; a single-task Core closes them by
construction ([chapter 30](30_purity_and_effects.md), section 6). The
schedule argument survives as the reason the restricted channel forms are
easy to reason about, not as a tier boundary.

A single-task channel is a stand-in for sharing a value and adds only the
possibility of waiting for oneself; the one single-task channel end Brava
keeps is a gateway callback's receive end (§16.4), which is by definition
fed from outside.


## 6. Mixed packages are split

Clock and Random each hold two kinds of operation: value arithmetic
(`Duration`, `Instant`, seeded generators) and contact with the machine
(`now()`, system entropy). One unit per tier keeps the rule exact: the
arithmetic lives in a Core-tier package, and the slots live in a
gateway-tier package that `use`s it (§12.14).

The alternative considered was to let a Core package hold `is separate`
slots and to reason per function. That keeps `use Clock` as one line in
every build, which §12.14 prizes, but it makes "Core" a property of
functions again and returns the reviewer to the call graph. The split
costs a second `use` line and restores the import list as the audit. Brava
accepts the cost: the one-line promise protects the build manifest, and the
tier protects the reader.


## 7. API packages over gateways

`Io`, `File`, `Net`, `Args` and `Environment` are packages that present a
Brava interface over a gateway (§17). They stay as they are: the gateway
holds the machine contact, the package holds the typed API, and application
code names the package. Both are gateway tier, since the package `use`s the
gateway. The two-layer shape keeps the foreign surface small and reviewable
while the API remains ordinary Brava.


## 8. How Core reaches the runtime

Core units bind runtime symbols by no name at all. Two cases cover every
operation:

- **A Brava body.** This is the canonical answer for any operation
  expressible in the safe language, including every operation that once
  bound a runtime helper. The body is the definition, it is proven like
  any other unit (R-00-VERIFY-9), and an implementation may lower a call to
  something faster only if the result, the panic and the release effects
  are the same.
- **A compiler-provided operation** (R-12-PROVIDED-1). Collection
  primitives and the task and channel operations of §13.0 are defined by
  the language chapters, not by a library body. The unit writes the
  signature, the chapter gives the meaning, and the compiler lowers the
  call to the runtime, which is itself Brava source, never hand-written
  IR. The set of
  such operations is closed and grows by a specification edit.

The consequence worth stating is the one about speed. A Core function that
a runtime kernel would execute faster remains a Brava body over the safe
collection operations. Raw memory and the runtime-only intrinsics
(R-16-INTR-16) belong to gateways and to the runtime unit, and the
guarantee that Core is checkable end to end is worth more than the cycles
(R-00-TIER-5). Cases of a correct but slower Core function are recorded and
improved later; they never decide the tier.


## 9. No library exemption

Before this chapter the checker exempted the standard library from the
gateway rules (R-16-EXT-1), because the library's own packages bound
runtime entry points by the short form of `is external`. The exemption
served the bootstrap. It also meant that the claim "Core is deterministic"
rested on a convention. With R-00-TIER-3 the claim rests on the checker.

The library does not conform yet. Task and Channel bind the scheduler
through short-form externals (they are gateway tier, so this is a
question of form, not of tier); Args, Clock and
RuntimeCollections declare externals; Clock and Random mix tiers; several
`brava.*` intrinsics used by Math, Parse, Bits and RuntimeCollections are
absent from the allowlist of R-16-INTR-PURE-1. The status note in §0.2.2
lists them. The exemption shrinks as each unit migrates and `E_CORE_TIER`
applies to a package from the day it migrates.


## 10. Alternatives considered

| Alternative | Why Brava chose otherwise |
|---|---|
| A `core` keyword on the unit | A declaration needs a check that it matches the body; the computed tier is that check. |
| Per-function tier inside one package | Returns the reader to the call graph; the import list stops being the audit. |
| Core packages may hold `is separate` slots | Keeps `use Clock` stable, but "Core" no longer implies "deterministic" at the unit level. |
| Merge API packages into gateways | Application code would name gateways, which R-16-DISC-1 steers it away from. |
| Keep short-form externals in Core | Core would reach the runtime by name, and the determinism claim would rest on the runtime's implementation instead of on Brava source. |
| Channels as Core regardless of holders | Several senders interleave and several receivers divide the stream, so the result depends on the schedule. |
| Single-holder blocking channels and fork-join in Core | The values are the same on every schedule, but cancellation, sink order and capacity failures still depend on it; a single-task Core is deterministic by construction. |


## 11. Open points

- The allowlist of pure `brava.*` intrinsics (`brava.math_*` and similar)
  and the home of the memory intrinsics (`brava.load_*`, `brava.ptr_add`).
- Linearity of channel ends held in groups and messages, and the final
  spellings of `SharedSender` and `SharedReceiver` (R-13-DET-6).
- Wire rules for remote links. §16.11 supplies default layouts for most
  types; `Set`, `Map` and classes need layouts before a remote link can
  carry them.
- The Clock and Random split itself: which names stay in the Core package,
  and the migration of existing `use Clock` lines.
