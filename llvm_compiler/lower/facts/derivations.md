# Derivations: why each promise holds

One argument per promise the lowerer makes to LLVM: an attribute, flag or
metadata that lets the optimiser assume something about the program. A
promise without an entry here is not emitted. Each entry names the fact (the
labels L1–L6, C1–C8, R1, B2 and V1 are the fact names used in `facts.go`),
the constructor in `facts.go`, the emitting sites, and what the validator
(`lower/ir/validate.go`) checks independently.

## L2 — no operand is undef or poison

*Constructor*: none: L2 is a property of the text, enforced by the printer
(`ir.Module.resolve` panics on an `undef` or `poison` operand, always on).

*Argument*: the lowerer writes no `undef`/`poison` operand (every aggregate is
built from `zeroinitializer`, `f1a`); the flags that could make poison from a
defined operand (`nsw`/`nuw` resting on L3) are not emitted. The remaining
flag, `nuw` on widened arithmetic, cannot wrap (Width, below).

## L4 / Typed — `inbounds`

*Constructors*: `facts.Inbounds(L4|R1|Typed)`; sites through `pInb`,
`pInbStatic`, `pInbRaw` (`lower/promises.go`).

- **L4** (`pInb`): a field or element address of a Box value, or of a slot
  of the addressed type, at a constant or checked index. A Box value's
  payload is at least `size(T)` bytes (L4) and its header lies 16 bytes
  before it in the same allocation, so field offsets, header offsets (-16,
  -8) and checked element indexes (or one past the end, which `inbounds`
  allows) stay inside the allocation. An alloca of the addressed type holds
  every constant field offset of that type.
- **Typed** (`pInbStatic`): a constant offset inside a static global's own
  layout (`@.strh.N + 16`, a static List's payload): the global's type gives
  the size. *Validator*: the address is inside a global (`ptr @`).
- **R1** (`pInbRaw`): `brava.ptr_add` in the runtime unit only, whose raw
  code keeps each address inside its allocation (trusted: part of the runtime's reference-counting design).
  In user and Core gateways `brava.ptr_add` is a plain `getelementptr`
  (R-16-INTR-15 promises neither bounds nor alignment). *Validator*: R1 only
  when the module is the runtime unit.

## Typed — explicit alignment

*Constructor*: `facts.Align(n, Typed)`; sites through `pAl1..pAl16`,
`pAlign(n)`.

*Argument*: every explicit alignment on an access is at most the ABI
alignment of the accessed type, which LLVM implies for a typed access
anyway; so the promise adds nothing a typed access does not carry, and mode
`none` keeps it (dropping it would let LLVM assume the type's own
alignment, a stronger promise). *Validator*: on a load, store, atomicrmw or
cmpxchg, `n` at most the type's ABI alignment. Allocas and globals carry an
alignment request, not a promise; the lint does not count them.

## Width — `nuw` on widened arithmetic

*Constructor*: `facts.NoWrapWidened()`; site `pNuwWide`
(`wide_builtins.go`: multiply_wide, add_with_carry).

*Argument*: operands zero-extended from i64 into i128: a product is below
2^128, a sum of three below 2^66. *Validator*: each register operand is a
`zext` from at most half the width.

## K1 — nsw/nuw on a counted loop's counter

A range `for` keeps its position in a cursor (and, with a `step`, a trip
counter k against the trip count t). The step is taken only after the value
just yielded has been tested against the last one:

- unit step: the block of `cur + 1` is the false edge of `icmp eq cur, hi`,
  so `cur < hi` there and `cur + 1 <= hi`: no signed wrap (`nsw`), and no
  unsigned wrap when cur is not negative (`nuw`, only where the cursor's
  range type has a non-negative `'first`, or for an unsigned cursor);
- stepped: t = floor((hi - lo) / |step|) is computed in the unsigned word
  from the span, which cannot exceed 2^W - 1, and the block of the step is
  the false edge of `icmp eq k, t`, so `k < t`: `k + 1` does not wrap
  unsigned (`nuw`) and `cur + step` stays between lo and hi, since it is the
  value after k + 1 steps of at most t: `nsw` on a signed cursor, `nuw` on an
  unsigned word's ascending cursor.

The count of values (t + 1) is never formed, so the full word's span
(2^64 - 1) does not wrap. K1 is structural: it follows from the emitted
branch, in every build, and no operand of the add is an unchecked
arithmetic result. The validator (`ir.validateCounters`) checks the shape:
the add's block has one predecessor, which ends with a branch to it on the
false edge of an `icmp eq` whose operand is the add's counter (or a sibling
add's: the trip counter's).

## L5 — `nounwind`, the status slot

*Constructors*: `facts.NoUnwind()`, `facts.StatusSlot()`.

- `nounwind` on the lowerer's own helpers and the naked stubs: a panic is a
  status return; nothing unwinds through a Brava frame (P6 ABI). At the foreign
  boundary, a foreign exception under Brava frames on a
  Brava-started thread ends the process in the search phase
  (`fault_filter`). A foreign entry (callback trampoline, C export) runs
  its body inside an SEH scope whose filter is the same `fault_filter`
  (`lower.foreignEntry`), so a foreign handler above the entry is
  never reached: the search phase stops at the entry and the process
  ends. The entry wrapper is the one definition without `nounwind`; every
  other Brava and runtime definition, and every `@brava_` declaration,
  carries it. Linux: a static image links no foreign unwinder, and a
  fault is a signal whose handler ends the process.
- Status slot `noalias captures(none)`: the slot is the caller's fresh
  alloca, passed to the callee alone, written through and never stored.
  *Validator*: on the first parameter, a `ptr` named `%p6.st`.

## The runtime facts record

`lower/facts/record.go`. The runtime unit derives, after its status pass,
for each exported function: C4 (raises nothing: its kind is `@f.nr`,
from p6Infer's fixed point), C5 (a raise entry: a status function every
reachable `ret` of which returns the set status, `deriveRaise`), C6 (never
returns: a no-raise function no path of which reaches `ret` past the calls
of C6/C8 callees, `deriveNoReturn`), and its plain signature. bravac writes
it as `runtime.facts` beside the object (`runtime_debug.facts` beside the
debug-heap runtime); every other unit reads the record of the runtime it
links (`--runtime-facts` overrides), and its digest keys the object cache.
The record is the only source of these facts: a runtime function absent
from the record, or a unit without one, may raise and may return.

*Bootstrap* (the runtime unit has no record while it lowers itself): the
emitter marks each raise call (`; p6.raise`) and each edgeless call of one
of the runtime's own functions (`; p6.claim`); p6Infer refuses a claim
whose callee may raise, and after the status pass every raise mark must
name a C5 function. Calls taken as raising nothing where emitted (a record
C4 function, a text-defined helper, a held walk, a C8 entry, an LLVM
intrinsic) are checked by p6Infer the same way.

*Agreement*: extern.go's table keeps the call types the lowerer emits; a
table signature that differs from the record's plain signature panics
(`declSig`).

## C5 — `cold` on a raise entry

On the declaration of a C5 function: a raise is the unlikely path. A hint,
dropped in mode `none`.

## C6 / C8 — `noreturn`

*Constructor*: `facts.NoReturn(C6|C8)`.

- C6 on each runtime declaration the record states C6 (fatal, fatal_end,
  panic_unwound, panic_walk, sched_terminate, fault_filter).
- C8 on `ExitProcess` (`facts.ForeignNoReturn`, the closed list of foreign
  entries that end the process): its declaration on Windows, its Linux
  definition (the exit_group system call).

## `unreachable`

*Constructor*: `facts.Unreachable(why, at)`. Each site cites one of:

- C6: right after a call of a C6 function or a C8 entry (`pUnreachNoRet`):
  the status pass's unwound exits, emitFatal, the program's ExitProcess,
  the check helpers. *Validator*: the line before is a call whose callee
  is in `Module.NoReturn` (the record's C6, the runtime unit's own
  derivation, the C8 list, the check helpers), or the block's one
  predecessor ends `br label` right after such a call. Irreducible.
- C8: in a C8 entry's own definition, after the system call that ends the
  process. Irreducible.
- Naked: the terminator of a naked stub (its asm ends every path).
  Irreducible; the validator checks the function is naked.
- C7: a point the lowering proves no path reaches: a `select`'s pick
  (below the count of ready arms) and the OIR switch default (the index
  is an arm the OIR chose). Kept in mode `normal`; in modes `none` and
  `check` it prints as a call of `@brava_check_unreachable` (ends the
  process through fatal, kind 0) and an `unreachable` that rests on C6.

- V1: the discharged edge of a ProofGuarded check (`pUnreachDischarged`): the check's failure block loads `@brava.proven` and branches here
  when it is true, which the link defines only for a program that meets
  R-00-VERIFY-11 (currently no check kind is ProofGuarded).
  *Validator*: the block's one predecessor branches on a load of
  `@brava.proven`. In modes `none` and `check` it prints as C7's does;
  mode `none` emits no ProofGuarded check at all.

A raise call's `unreachable` is consumed by p6Text and never printed.
The lint refuses an uncited `unreachable`.

## L1 / L2 — `!nonnull`, `!noundef` on a field load

*Constructors*: `facts.NonNullLoad(empty, at)`, `facts.NoUndefLoad(empty, at)`
(`empty`: the module's `!{}` node); site `fieldLoad` (`promises.go`), at
the OIR's field reads: a group or class field (`member`), a clause's
field (`clauseField`), a union variant's field.

*Argument*: a field is written at construction before any read
(R-04-INIT-1), from a defined value (L2), so its load is `!noundef`.
A field whose type is a Box (`repOf`) holds a Box value, non-null (L1);
an optional field is `OptBox`, a type parameter's `Poly`, and gets none.
Frame slots are out of L1's scope (they start null and are nulled after a
move). A debug build carries neither: the debugger may write a field.
*Validator*: on a load; `!nonnull` on a `ptr` load; never on a load from
an alloca of the function; naming the empty node. *Check*: mode `check`
calls `@brava_check_nonnull` with the loaded pointer, after the load.

Every load the builder emits goes through `ir.Load` (`EmitLoad`,
`LoadLine`); a helper written whole as text keeps its own loads and gets
no load promise.

## B2 — the target record: `"target-features"`

*Constructor*: `facts.Target{Triple, Set}` (`target.go`); `Features()` is
the set's LLVM feature string, `Mattr()` opt's and llc's argument.

*Argument*: the image runs on processors of its instruction set, the
build manifest's `instruction_set` (R-14-MANIFEST-23): `Level3` (x86-64
level 3, the default) or `AvxFma` (SSE4.1,
AVX, FMA). Every definition carries the features, the
lowerer's built functions and its text definitions alike (the printer
adds them), and opt and llc take the same `-mattr`, the runtime's build
too (rt.bat asks `bravac --print-target-flags`), so code is selected and
vectorised for the set and inlining sees one set throughout. No
`target-cpu`: a CPU name brings a scheduling model the facts do not ask
for. Every set includes FMA, so `llvm.fma` is always an instruction,
never a call of a C library; no contraction flag is emitted, so a
multiply and an add stay two roundings on every set (R-02-FLOAT-STRICT).
The set is in the object hash and in the runtime's facts record; a
program links only the runtime of its set (`Runtime\avxfma` for AvxFma,
mode normal only).

## Checks — one emitter

Every run-time check goes through `lower/check.go`: `emitCheck`,
`emitCheckNot` or `checkBranch` (`checkBrLine` where a function's text is
built whole: the stack check, a closure adapter). Each names its kind
(`facts.CheckKind`) and asks `facts.Check` for its form:
Keep (the failure edge raises) or ProofGuarded (the failure edge loads
`@brava.proven` first; see V1 above). The allow-list is currently empty,
so every check is Keep, and the runtime's checks are Keep always.

The branch carries a failure-weight hint of its own (`check.passes` /
`check.fails`, the weights of likely / cold). *Validator*
(`validateChecks`): a branch with either hint has a cold edge that
raises, ends the process, or reads `@brava.proven`. *Test*
(`TestNoFailureBranchOutsideEmitCheck`): no function of the lowerer
reaches a raise (emitPanicMsg, emitRaise, emitFatal, the raise mark) but
the emitter and the named non-checks (a `panic` statement, a stub of an
unimplemented path, which `emitPanicStub` enters unconditionally).

`@brava.proven` is declared `external constant i1` by each module that
reads it, and defined once, false, in the program unit's module on the
link path (`defineProven`, beside the floor sink).

## L4 — `!tbaa` on header and payload accesses

A Box value is its 16-byte header (descriptor at -16, count at -8) and the
payload behind it; a payload layout (`%T`, a named struct) holds the
fields only, and every frame or inline block puts its header before the
layout (`{ [2 x i64], %T }`). A header word and a payload field are
therefore different bytes of one allocation, and the tree's two sibling
types (`header`, `payload`, one root `Brava TBAA`) promise only that.

- **Header** (`storeHelpers`): the count loads and updates of
  `@brava_store_dup/drop/unique/immortal`, through `getelementptr i8,
  ptr %v, i64 -8`. W2 (storecheck.go) keeps every other header access in
  the Store. When `%v` is an inline block, its header sits inside the
  outer payload: it is still a header word, and the outer value's
  accesses of those bytes (initialisation, bulk copy) carry no tag.
- **Payload** (`fieldLoad`): a load of a non-inline, first-class field (the three
  callers refuse an inline field) through `getelementptr %T, ptr %o,
  i32 0, i32 N`.
- **Untagged**: everything else (header initialisation, field stores,
  collection elements, bulk copies), which may alias anything. The
  runtime unit carries no tag (R1's raw memory, and records at raw
  addresses).

The validator (`ir/tbaa.go`) reads the line defining each tagged
access's address in the same function, built or text-defined: a header
tag needs a -8/-16 byte offset, a payload tag a constant field index of a
named struct and a first-class access, and no tag stands in the runtime
unit. Mode `none` drops the tags; mode `check` keeps them (nothing to
assert at run time). Field stores stay untagged for now: tagging them
would let LLVM move a count update across a field write, which is
correct but not yet needed (a recorded case, not a defect).

## L6 — `!tbaa` on a seq's words and its slots

The tree's two types under `payload`: `seq` and `slot`. A seq's words are
the first 24 bytes of its payload (length @0, capacity and slot tag @8,
data @16; `seqHeaderBytes`). Its slots are behind the data pointer, in a
block the runtime acquired or behind the words of an inline or static
block, never at a seq's words. A slot holds a word or a narrow scalar,
never a Store header or a seq's words: an inline bounded List holds no
references, and a heap List of Boxes holds their pointers.

- **seq** (`seqWord`): the length before a bounds test
  (`emitSeqSlotCheckedK`, `emitSeqPositionCheck`, the OIR `for` step),
  the data and capacity words of a checked slot (`seqSlotInRange`), and
  the words a loop pins in its frame (`storePin`). Each goes through an
  explicit `getelementptr i8, ptr %seq, i64 0|8|16`. A checked slot reads
  its data and capacity words before the bounds test (always readable,
  L4), so a loop runs them on every iteration and LICM may hoist them.
- **slot**: a checked slot's load or store (`slotRef`, `slotLoadP` /
  `slotStoreP`) and the slot helpers' accesses (`brava_slot_load/store`,
  text, `SLOTTBAA`), through `getelementptr iN, ptr %data, i64 %i` at the
  tag's width.
- **Untagged**: writes of a seq's words, a frame or static block's
  initialisation and slot copies (`emitCopySlots`, oir_frame, oir_p6), the
  runtime unit, debug builds.

The validator (`ir/tbaa.go`) requires a `seq` tag on an `i64`/`ptr`
access through a +0/8/16 byte offset, and a `slot` tag on an `iN` access
through an `iN` element address of the same width, both resting on L6.

Measured (probe: a loop reading one List and writing another, `opt -O2`
on the IR as emitted and with the seq and slot tags stripped): the source
List's three words are reloaded on every iteration without the tags, and
hoisted before the loop with them (in-loop loads 8 → 5). The hoist also
rests on two further properties: the slot helpers are tagged, since their
stores on the dynamic width path would otherwise alias everything, and
the words are read before the bounds test.

## C1 — `noalias` on a `mutable` parameter

*Constructor*: `facts.MutableLoan(c1, i, ti)`; site `functionSig`
(`decl.go`).

*Argument*: the loan's cell is reached through this pointer alone while the
call lasts: the caller's binding is suspended (R-00-MUTABLE-5), one binding is
never lent twice to one call (R-00-MUTABLE-11), no nested function captures it
(R-00-MUTABLE-4). The rules run in every unit but the runtime's, so
`c1 = !RuntimeUnit`. *Validator*: on a `ptr` parameter, never in the runtime
unit.

## R1 — `noalias` on acquire's result

*Constructor*: `facts.AcquireResult()`; site `declSig` (`@brava_rt_acquire`).

*Argument*: acquire returns fresh storage no other pointer reaches, as
malloc's does. *Validator*: on a `ptr` result.

## S1 — a plain read of the stack-bound word (R-15-CAT-8)

*Constructor*: `facts.StackBoundVolatile` (false but in mode `none`); site
`emitStackChecks` (`lower/stack_check.go`), the prologue check and a
guard's.

*Argument*: a plain load lets LLVM merge two reads of the word or move one
where no write it can see intervenes; it promises that nothing it cannot
see writes the word in between and that no other thread writes it while
the frame runs. The word is the running thread's own (the TEB on Windows,
the thread control block the runtime builds on Linux). It is written when a
thread starts, and by a task switch, on the thread that switches: Windows
`SwitchToFiber`, the runtime's `switch_to_fiber` on Linux, which stores the
target fiber's limit and then switches stacks. A switch is a call; the
frame that called it resumes only when some worker switches back to its
fiber, and that switch has set that worker's word to the frame's own
stack's bound. A frame never moves to another stack. So at every point of a
Brava frame (the runtime's switch window between the store and the stack
switch holds no Brava code: it is the runtime's, unchecked) the word reads
the bound of the frame's stack, a constant for the frame's whole life, and
every read LLVM merges or moves gives the value the original read would
have. No other thread writes a thread's word, so no read races.

*Check*: `-promises=check` calls `@brava_check_stack_bound` with each read's
value; it reads the word again, volatile, and ends the process if they
differ.

## V1 — the trusted base

A ProofGuarded check omitted in a program that meets R-00-VERIFY-11
rests on the following, none of which the program's own proof checks. A
fault in any of them makes an omitted check unsound, so each is named
here and kept small.

1. **The Go proof layer** (`llvm_compiler/prove`): the analysis of
   R-00-VERIFY-7 that discharges each obligation. Its conformance to the
   Lean reference is sampled, not proven: a CI check compares verdicts
   on the corpus, and T7 (`lean/featherweight`, `T7.lean`) covers one
   closed program with no opaque form, so no multi-unit program.
2. **The proof-mode translation** (`llvm_compiler/core`,
   `TranslateForProofUnit`): that the term the prover reads has the
   obligations of the source. The translation models function-value
   and method arguments, `yield`, destructuring and `insert`; the soundness
   sweep (`bravac -keep-checks`: a proven program built with every check
   kept raises no logic panic) is the standing test for gaps.
3. **Opaque forms.** A construct the translation does not model becomes
   `Expr.opaque` of its type (`core.eOpaque`, `typed: true`): the prover
   assumes the value lies in its declared type and raises no obligation
   inside it. Each opaque site names why (`why`); in the runtime unit
   one is the raw address of a heap value bound to `@Byte`
   (`runtimeRawAddress`, R-00-TIER-4), where proof stops by the spec.
4. **Contracts taken without a body.**
   - Intrinsics' `ensure` clauses (`is intrinsic` with an `ensure`): `Bits.bit_and` and friends in Core, `raw_bit_and` and
     `raw_remainder` in the runtime. Each states a fact of the machine
     operation (two's-complement AND, truncated remainder).
   - The Math kernels' accuracy, held as named axioms (R-17-MATH-15,
     `MathAxioms.lean`, `core.trustedKernels`).
   - Externals: an `external` function's `ensure` is checked on return
     (R-16-EXT-2), so it is not trusted; a gateway's answers are
     constrained by `OracleTrusted` (`ExprRen.lean`) only as far as its
     declared types.
5. **Composition across units.** Each unit is proven against the
   interfaces of the units it uses (R-12-MULTIFILE-9); the record binds
   it to those interfaces' digests, so a unit proven
   against one version of a dependency is not counted proven against
   another.
6. **The lowerer** emits the check the proof discharged, and only that
   one, under each ProofGuarded kind (`facts.Check`, the allow-list).

## Not emitted

- `unnamed_addr`: code compares addresses that may be a
  static's: reference identity (`derived.go`, `icmp eq ptr` on a reference
  field) and the runtime's pointer tests. Merged identical statics would
  change an observable result, so no fact holds and the word is not
  emitted.
