# Counted Featherweight: the counted heap, the OIR and its proved validator

Brava's values are reference-counted. The run-time *Store* owns every heap cell; the compiler
lowers each program to an ownership IR (the *OIR*) that makes every reference-count increment and
release explicit, and an independent validator checks that IR before code is emitted. This
document describes a Lean model of the counted heap and the OIR, and a validator proved sound
against it. The model and the proof come first; the compiler's OIR emitter and the Go validator
are checked against them (see the end of this document).

The development is the Lean library `Counted` beside `Featherweight` in this Lake package,
independent of it (no import), with no `sorry` and only the standard axioms:

```
lake build Counted            # the model, the validator, the proofs, the examples
lake build Counted.Audit      # fails unless every theorem uses only propext, Classical.choice, Quot.sound
lake build counted            # the executable: .lake/build/bin/counted.exe
.lake/build/bin/counted.exe check prog.json      # "accepted" (exit 0) or "rejected: <where>" (exit 1)
.lake/build/bin/counted.exe run prog.json [fuel] # verdict, then how the run ends
.lake/build/bin/counted.exe example              # an accepted program in the JSON shape
```

## Files

| File | Contents |
|---|---|
| `Counted/Model.lean` | The counted heap (cells with descriptor, count, immortal mark, fields), the Store's operations, the OIR syntax, the small-step semantics `step`, `init`, `run`, `Reach` |
| `Counted/Validate.lean` | The validator: abstract kinds, the transfer `xfer`, `checkTerm`, `checkSeq`, `checkFn`, `checkProg`; the untrusted inference `infer` of block entry states; `validate p := checkProg p (infer p)`; diagnostics `whyNot` |
| `Counted/Json.lean` | The JSON interchange (derived `ToJson`/`FromJson`) |
| `Counted/Examples.lean` | Hand-written programs with `#guard` checks; every one-instruction-deletion mutant of the loop example run against the validator's verdict |
| `Counted/Holders.lean`, `InvA.lean`, `StepA.lean`, `Exit.lean` | The counting invariant, for every program |
| `Counted/InvB.lean`, `SimEnv.lean`, `SimCall.lean`, `Facts.lean`, `StepB.lean`, `Sound.lean` | The validator's invariant and its soundness |
| `Counted/Audit.lean` | The axiom audit |
| `CountedMain.lean` | `counted check / run / example` |

## The model

A heap maps addresses to cells; an address is never reused. A cell is a uniform header (a descriptor index and a count, or the immortal mark) followed by
its fields. A descriptor is a list of slot kinds, `raw` or `ref d`: the descriptor says which
slots are references and to what. The Store's operations are the only ones on the heap:

| Store operation | Model |
|---|---|
| `acquire(d, n)` | `new t d xs` (a fresh cell of count 1 at `next`); the copy path of `update` |
| `dup(r)` | `copy t x`, `get t x i` on a reference field (`inc`: an immortal cell is unchanged) |
| `drop(r)` | `drop x` hands the reference to the release queue |
| release queue | `drain`: count down the head; at zero free the cell and hand its children's references to the queue. The model drains before every instruction (the run-time Store drains `k` per `acquire` and fully at exit: when cells are freed, not which) |
| `isunique(r)` | the test of `update` (count 1, not immortal): in place, else a copy |
| immortal mark | the literal pool (`Prog.lits`, at the addresses equal to their indices); `const t k` |

Every callable borrows its arguments and returns its results owned: a call's `val`
argument becomes a `bor` binding in the callee, a `loan` argument (a `mutable` one) moves the
caller's reference into the callee and back at either exit. A panic propagates by return:
`panic x` returns to the caller, which takes the call's panic edge (`pv`, `pb`); a `try` is that
edge's target block. At `main`'s exit the results or the payload go to the queue (the runtime
drops them after delivery).

The semantics is instrumented like Featherweight's owner table: a variable's binding says whether
it owns a reference (`own`), borrows one (`bor`), holds a scalar or nothing, and every breach of the
ownership discipline is a stuck state of `step`: a read through a freed cell, a release of a freed
cell, a drop or move of a variable that owns nothing, a definition over a variable that still owns
(a leak), a return or panic with an owned variable left (a leak), a loan of a variable that owns
nothing.

## The OIR

A program: descriptors, the literal pool, functions, `main`, the panic payload's kind. A function:
parameters (variable, kind, `loan`), result kinds, `nvars` (its variables are `0 .. nvars-1`),
blocks (block 0 is the entry). A block: instructions and a terminator.

| Instruction | Meaning |
|---|---|
| `raw t n`, `prim t op x y` | scalars (`add sub mul lt eq`) |
| `const t k` | `t` owns the immortal literal `k` |
| `copy t x` | `dup`: `t` owns a new reference to `x`'s cell (`x` owned or borrowed), or copies a scalar |
| `move t x` | `bind t ← x`: the reference moves |
| `drop x` | the reference goes to the release queue |
| `new t d xs` | `ctor`: acquire a cell of descriptor `d`; the fields `xs` are consumed (scalars copied) |
| `get t x i` | a field of `x` (borrowed); a reference field is returned owned (dup) |
| `update t x i y` | `x` and `y` consumed; in place when unique, else copied and the original dropped |
| `call ts f args pv pb` | `ts = f(args)`; `args` are `val v` (borrowed) or `loan v`; a panic binds `pv` and goes to block `pb` |

| Terminator | Meaning |
|---|---|
| `goto b`, `cbr x b1 b2` | branch (`x` a scalar, non-zero to `b1`) |
| `ret xs` | consumes the results; gives the loans back |
| `panic x` | consumes the payload; gives the loans back; returns to the caller's panic edge |

Of the OIR forms the compiler emits, `ctor`/`variant`/`inject`/`box` are instances of `new`, `coll` of `update`
(one in-place operation with the `isunique` rewrite), `bind`/`assign` of `move`/`update`, `dup`/
`drop` themselves, panic edges and `try` regions of the call's edge. Not modelled: `callind`
(function values), closures, `with_enter`/`with_leave` (Releasable, `Linear`, outside RC), `send`/
`recv`/`task_start`/`select` (moves between tasks), `yield_acc`, `preempt` (a kill edge, which is a
panic edge), frame grants and inline blocks (`Inline`, `Static`); `cleanup_set` is not needed with
propagation by return.

## The validator

An abstract interpretation: each variable is `dead`, `raw`, `own d` or `bor d`. Each instruction's
transfer mirrors its semantics; an edge's state must fit its target's entry state (an owned
variable owned on both sides with the same descriptor; a scalar or a borrow may be forgotten);
`ret` and `panic` must consume their operands, find every loan owned and leave nothing else owned.
The checks: (1) exactly-once release on every path, panic edges included: `aNoOwn` at
every exit and `fits` at every edge; (2) no use of a consumed variable: a consumed variable is
`dead`, which no read accepts, and borrows are parameters alive for the call; (3) cleanup slots: not
needed; (4) a loaned variable is no other operand of its call, and loans are distinct (`argsOK`,
`nodupB`); (5) only an owned variable is dropped or moved; (6) `ret` consumes exactly its results,
parameters are never dropped. Every block is checked, a block no edge reaches from the all-dead
state. Descriptors type every slot and every variable, so a field read has a known kind.

`validate` infers the entry states (a meet over the edges, iterated to a fixed point, untrusted)
and checks them; the soundness theorem holds for `checkProg p ann` with any `ann`, so a Go port may
infer differently, or the emitter may supply the entry states.

## Theorems, all proven, no `sorry`

The labels T8a to T8e name the properties the counted heap is required to have; T8a and part of
T8d are not yet proven (see below).

For every program (the counting half, `Holders`/`InvA`/`StepA`/`Exit`):

| Lean name | Statement |
|---|---|
| `Counted.invA_step`, `Counted.invA_reach` | the counting invariant `InvA` holds in every reachable state: a live non-immortal cell's count equals its number of holders (owning variables of every frame, queue entries, reference fields of live cells) and is positive; every holder is live; immortal cells point only to immortal cells; the cells are acyclic; and each step changes the heap only as the Store does (`Evo`) |
| `Counted.count_eq_holders` | **counts equal the number of live references** |
| `Counted.drain_live` | **no double free**: the queue's head is always live, a drain never fails |
| `Counted.immortal_stays` | **an immortal cell is never changed or freed** |
| `Counted.exit_no_leak` | **no leak at exit**: when the run is done, normally or by a panic, every live cell is immortal |
| `Counted.inplace_unobserved` | T8d, counting half: when `update` finds its cell unique, no other variable, queue entry or cell refers to it |

For an accepted program (`Validate`, the soundness half):

| Lean name | Statement |
|---|---|
| `Counted.checkProg_sound`, `Counted.validate_sound` | **T8e**: no reachable state is stuck, so no breach of the discipline above happens on any path: no use after free, no double free, no leak at a return or panic exit, no drop of a borrow |
| `Counted.invB_reach` | the validator's invariant `InvB`: every frame's variables have the kinds of the abstract state its point was checked from, every cell's fields its descriptor's kinds |
| `Counted.validate_init`, `Counted.validate_run` | an accepted program starts, and `run` is never stuck for any fuel |
| `Counted.validate_refs_live` | **T8b**: every reference a variable owns is to a live cell |
| `Counted.validate_no_leak` | **T8c**: at the end of an accepted program's run only immortal cells are live |

Not proven (narrowed, recorded for the next step): **T8a** (the counted run refines
Featherweight's value run: no translation between the two cores exists yet); **T8d** at the value
level (the in-place update equals the copy as values; the counting half above is what makes it
true); the queue's published bound of T8c (the model drains eagerly); `AllocationFailure` at
`acquire` (the model's heap is unbounded; an `acquire` that may fail needs a panic edge like a
call's) and `StackExhausted`; concurrency, closures, function values, frame grants. A variable the
validator has forgotten (`dead`) may still hold a scalar or a borrow; it can never be read.

## The JSON shape the Go side produces

Lean's derived encoding of `Counted.Prog` (`counted example` prints one). A structure is an object
with its field names; a constructor with arguments is `{"name": {fields}}`, one without is
`"name"`. Integers are JSON numbers.

```json
{"descs": [["raw"], [{"ref": {"d": 0}}, "raw"]],
 "lits": [{"desc": 0, "fields": [{"raw": {"n": 7}}]}],
 "main": 1,
 "panicKind": "raw",
 "fns": [
  {"params": [{"v": 0, "kind": {"ref": {"d": 0}}, "loan": true}],
   "results": ["raw"],
   "nvars": 4,
   "blocks": [
    {"instrs": [{"get": {"t": 1, "x": 0, "i": 0}},
                {"raw": {"t": 2, "n": 1}},
                {"prim": {"t": 3, "op": "add", "x": 1, "y": 2}},
                {"update": {"t": 0, "x": 0, "i": 0, "y": 3}}],
     "term": {"ret": {"xs": [3]}}}]},
  {"params": [],
   "results": ["raw"],
   "nvars": 5,
   "blocks": [
    {"instrs": [{"raw": {"t": 0, "n": 5}},
                {"new": {"t": 1, "d": 0, "xs": [0]}},
                {"const": {"t": 4, "k": 0}},
                {"drop": {"x": 4}},
                {"call": {"ts": [2], "f": 0, "args": [{"loan": {"v": 1}}], "pv": 3, "pb": 1}},
                {"drop": {"x": 1}}],
     "term": {"ret": {"xs": [2]}}},
    {"instrs": [{"drop": {"x": 1}}],
     "term": {"panic": {"x": 3}}}]}]}
```

The forms: `Kind` = `"raw"` | `{"ref": {"d": D}}`; `Word` = `{"raw": {"n": N}}` | `{"ref": {"a": K}}`
(a literal's reference field names an earlier literal); `Prim` = `"add" | "sub" | "mul" | "lt" |
"eq"`; `Arg` = `{"val": {"v": V}}` | `{"loan": {"v": V}}`; `Instr` = `raw {t,n}` | `prim {t,op,x,y}` |
`const {t,k}` | `copy {t,x}` | `move {t,x}` | `drop {x}` | `new {t,d,xs}` | `get {t,x,i}` |
`update {t,x,i,y}` | `call {ts,f,args,pv,pb}`; `Term` = `goto {b}` | `cbr {x,b1,b2}` | `ret {xs}` |
`panic {x}`. Descriptors, literals, functions, blocks and variables are numbered from 0 by their
position; a field index `i` is 0-based. What the emitter must make explicit: every `dup` (as
`copy`) and every `drop`; a value consumed twice is copied first; a call's result variables and its
panic edge; a loan's variable appears in no other operand of its call.

`counted check` prints `accepted` or `rejected: function F, block B, instruction K` (or
`terminator`, `entry state`, `parameters`, `literal pool: ...`, `main: ...`): the Go validator's
agreement test compares its verdicts with these on the same JSON.
