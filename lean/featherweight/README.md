# featherweight

Featherweight Brava in Lean 4: one definition that is both the reference
interpreter and the object of the proofs. The design is in
[`docs/rationale/27_featherweight_brava.md`](../../docs/rationale/27_featherweight_brava.md)
("rationale 27" below); the specification in [`docs/spec/`](../../docs/spec/README.md)
stays normative, and comments in the Lean sources cite its rule ids.

## The theorems in brief

All seven theorems of rationale 27 §8 are proven, with no `sorry` and only
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The
statements below are summaries; the Lean statements and the file table are
exact.

| Theorem | Lean name | Says |
|---|---|---|
| T1, T2 | `Core.t1`, `Core.t2` | An accepted program with a `main` that takes no parameters, under an oracle that answers with values of the gateways' types, never gets stuck and returns a value of `main`'s result type; on a normal or panicking end no handle is live and every handle created was released exactly once. |
| T3 | `Core.t3` | The outcome depends on the oracle only through the answers to the gateway calls the run actually makes. |
| T4 | `Core.t4` | A value of a handle-free type contains no handle; updating one binding changes no other. |
| T5 | `Core.Deloan.t5` | For a `Clean` program, rewriting loans into copies and rebindings preserves how a run ends, its owner table and its gateway log. |
| T6 | `Core.t6` | When the compiler's evaluation of an expression ends with a value or a panic, evaluation at run time gives the same completion and changes nothing. |
| T7 | `Core.t7`, `Core.t1_t7` | A proven program whose `main` takes no parameters and has no `require`, under the one trust premise `OracleSound`, never gets stuck and never ends in a logic panic. |

The trusted base beyond Lean is the gateway oracle premise and the 13
named axioms about the maths kernels in `Featherweight/MathAxioms.lean`;
`lake build Featherweight.Audit` lists every axiom the theorems use (see
[Reproducing the claims](#reproducing-the-claims)). What the theorems cover
and do not cover is stated in [Not yet covered](#not-yet-covered) and in
[`docs/claims.md`](../../docs/claims.md).

## Files

| File | Contents |
|---|---|
| [`Featherweight/Ieee.lean`](Featherweight/Ieee.lean) | IEEE 754 binary32 and binary64 arithmetic on bits (R-02-FLOAT-1, R-02-FLOAT-ROUNDING): the formats (`Fmt`, `digits` 1..6 binary32), `normFloat`, the order `fltKey`, and `+ - * /` as one round-to-nearest-even rounding of the exact rational result; transparent definitions, no Lean `Float`. `featherweight ieee N` checks them against the hardware's `double` and `float` |
| [`Featherweight/MathAxioms.lean`](Featherweight/MathAxioms.lean) | **The trusted base** (R-17-MATH-15): Math's kernels as opaque constants (`lnKernel` …, `Eval.powKernel` behind `fltPowR`), the true functions by exact rational cuts (the exponential's Horner scheme, the sine/cosine series, inverses), and the 13 named axioms (correctly rounded, or `atan2`/`**` within their bound) — the only trusted facts beside Lean's three, listed by `Audit`; `pow_margin` proves from `ln_correctly_rounded` and `power_within_bound` that `Math.power`'s clause keeps the binary64 `x ** y` finite and not negative (the proof layer's `libpow` term, `Proof.libPowA`). The evidence for each axiom and the kernel version are kept outside this directory, with the kernels' test tooling |
| [`Featherweight/Text.lean`](Featherweight/Text.lean) | The default text of decimals, floats and code points (R-17-FORMAT-1..4): `fmtDec` (all places, at least one), `fmtFlt` (shortest round-trip over exact values, plain for `-6 < n <= 21`, else scientific), `fmtCp`; the core primitives `text` and `textCp` call them. `tools/check_text.py` compares `featherweight text N` with Python's `repr` (100000 doubles agree). binary32 is not cross-checked |
| [`Featherweight/Core.lean`](Featherweight/Core.lean) | Types, values, panic classes, the six expression and eleven statement forms (rationale 27 §3–§4); a function type carries its effects (`impure`, the `panics` clause `FnPanics`, R-11-FNTYPE-1), and a call through a function value names them (R-11-FNTYPE-3) |
| [`Featherweight/Fx.lean`](Featherweight/Fx.lean) | The effect analysis (R-00-PURITY-5, R-15-TRY-3): each expression's, statement's and function's catchable panics and whether it may take an oracle step (`PanicSet`; impure when a gateway or a release may be reached), the call-graph fixpoint `summaries` (with the entry `releaseGw`: the declared `release` functions' effects, which every release may raise, `relRaises`), the table `Program.fxTable` (the program's own `fx`, else inferred) and its closure `summariesClosed`; when a panic clause fits another (`FnPanics.fitsIn`) and inferred effects fit a type (`PanicSet.fitsFx`, R-11-FNTYPE-2) |
| [`Featherweight/Eval.lean`](Featherweight/Eval.lean) | The reference interpreter (§5): owner table, explicit `stuck` states, gateway oracle, fuel; a handle's release is an oracle step (`releaseId`, logged in `St.gwLog`), a record whose type declares a `release` function a call of it on the field values (`callRelease`: a frame, `StackExhausted` past the headroom, the body's panics; `Val.relUnits`), either of which returns, faults or panics (R-15-WITH-13: the panic propagates on a normal exit, the remaining releases run in its unwind; R-15-WITH-14: during an unwind the original panic propagates, `Panic.suppressing` records the release panics; a returned value it abandons is released, R-15-WITH-20); stack headroom (`St.stack`, an input of `run`): a call past it raises `StackExhausted` (R-15-CAT-8); `AllocationFailure` past `MAX_LENGTH` at every insertion site (R-07-COLL-6); the key order `cmpVal` covers records, lexicographically by field (a derived `Comparable` group is laid out in its listed order) |
| [`Featherweight/Check.lean`](Featherweight/Check.lean) | The checking rules (§6): typing (nominal named ranges along their declared subtype chain, `Integral` the courier: `fits`, R-02-COUNT-8; a function type fits one with the same signature and effects that fit, R-11-FNTYPE-2), loans, ownership; a variable lent inside a `try` in a loop's body is dead at its head exactly when a loop-back may find it dead, and after it when an `exit` may (`loopHead`, `loopExit`, R-00-MUTABLE-20); a closure is created only at a function type its function's effects fit (`closureFits`, `E_FUNCTION_EFFECTS`), and `accepts` checks the effect table closed |
| [`Featherweight/Proof.lean`](Featherweight/Proof.lean) | The proof layer (T7): path-sensitive interval analysis; by R-00-VERIFY-7 this defines acceptance. It also analyses bravac's proof-mode terms (`Ty.opaque`, `Expr.opaque`, `Stmt.opaque` / `opaqueBlock`, `Pat.other`, the primitives `stepCheck` and `valueOr`, `Fn.external` / `isPure`), which `Check` rejects and the interpreter is stuck on, so the theorems are about programs without them; an enumeration literal is known exactly (`AVal.lit`), an enumeration subset is the proof-mode type `Ty.enumSub` (the parent's literals and the `window` of positions its values may have; on the wire the enumeration with a `window`), to which `bindTo` binds a literal only inside the window (finding #2780), the operations on a modular scale's circle are the opaque terms `modReduceWhy` (an operand known by an interval is reduced into the residues: `reduceItv`), `modAheadWhy`, `modNearestWhy` and `modWithinWhy` (finding #2635), a union value of several members lists them (`AVal.tags`), the quotient by a literal gives linear facts and facts are tightened by their first coefficient (`quotFacts`, `tighten`), and an integer power with a run-time exponent is the primitive `ipow` (a negative exponent raises `RangeOverflow`; `Itv.ipow`); a member of a recursive group is the nominal `Ty.named name group` (the group's definitions travel with the reference, `Ty.unfold` closes one; `conform` and `bindTo` recurse on the value; `Check` does not admit it yet, so the theorems cover it vacuously); `featherweight prove FILE` runs it alone on a `bravac --emit-proof-core` term, and a CI check compares its verdict with bravac's on every unit bravac proves |
| [`Featherweight/IeeeSound.lean`](Featherweight/IeeeSound.lean) | Facts about `Ieee`: ties-to-even rounding and rounding to a format are monotone (`rnd_mono`), the encoding of a rounded magnitude and the exact value of a key are monotone, the key of `+ - * /` on finite operands is a monotone function of the exact result (`fltKey_fltAdd` …), quotients over a box lie between their corners; normalisation at binding |
| [`Featherweight/FloatSound.lean`](Featherweight/FloatSound.lean) | The proof layer's float intervals (`Proof.fltArith`) are sound: on operands in their key intervals, the result of `+ - * /` is not NaN and lies in the computed interval |
| [`Featherweight/RelDom.lean`](Featherweight/RelDom.lean) | The relational domain: linear forms over variables, field paths and their lengths `count(p)` (`linOf`, products by a literal on either side), facts `f <= 0` from conditions (`factsOf`) and assignments (`assignFacts`), bounds of a linear expression from each fact or sum of two plus the atoms' intervals (`relItv`); sound over the exact integer semantics of the linear fragment (`relItv_sound`, `factsOf_sound`, `assign_sound`); `featherweight N` tests it on random facts. `Proof` produces facts from `require`, loop invariants, `if` and `while` conditions (and a loop's failed condition after it), and from declarations and assignments, and consults them at every primitive application a statement evaluates (`PCx.fs`, `relMeetC`), at declarations, assignments and returns (`relMeet`), at `if` branches (`refineF`: a branch whose facts contradict each other, `infeasible`, is not taken), at a loop's invariants on entry (`provenF`) and after an iteration (`provenF` on `outerF`; a callee's `require` at a call from the caller's facts renamed through variable arguments, `proveRequiresAt`), at subscripts (`relSubscript`: `1 <= k` and `k <= count(xs)` put `xs[k]` in range; `xs = append(xs, v)` keeps the `count(xs)` facts shifted by one, `growFacts`; `x = x ± c` keeps the facts over `x` shifted by `c`, `shiftFacts`; `x = f(y1, …)` of a numeric result adds the callee's `ensure` facts renamed to `x` and the argument variables, `callFacts`) and at the right operand of `and`/`or` (the left one's facts) |
| [`Featherweight/RelEval.lean`](Featherweight/RelEval.lean) | `RelDom` against `evalExpr`: a linear expression that evaluates leaves the state unchanged and its integer result is `ival`'s under a valuation agreeing with the frame on the atoms (`lin_eval`, `PathAgree`), so `relItv` bounds the evaluated value (`relItv_eval`); a length atom reads the collection's length (`pathVal`, `stepV`); the analysis's facts are sound (`condFacts_sound`, `fholds_kill`, `fholds_eq`, `fholds_keepIn`, `relMeet_conc`, `refineF_of`) |
| [`Featherweight/CallFacts.lean`](Featherweight/CallFacts.lean) | A call's `ensure` at the binding of its result: whenever `x = f(y1, …)` binds a value the call returned, the callee's `ensure` facts renamed by `callFacts` hold (`callFacts_sound`; `eqFactsC_sound` adds them to `fholds_eq`): binding keeps each argument as `conform` binds it (`bp_vals`), the body keeps every binding it neither assigns nor lends (`frameAt`), and each `ensure` evaluated to `true` at the return (`ens_loop`, `condF_ok`) |
| [`Featherweight/PredSound.lean`](Featherweight/PredSound.lean) | Predicate calls in conditions: a call of a Boolean predicate with variable arguments yields what its condition, the parameters renamed to the arguments, yields in the caller's frame (`expandC1_run`, `expandC1_evals`), and the reading at every operand of `not`/`and`/`or` is sound operand by operand (`refineX_sound`, `provenX_sound`, `assumeAllX_sound`): binding returns each argument unchanged (`conform_id`, `bp_lookup`), the body `return c` is run (`call_body`), and the predicate fragment never signals a `return` (`frag_nr`) and transfers to any agreeing frame (`frag_ok`) |
| [`Featherweight/Sound.lean`](Featherweight/Sound.lean) | Soundness lemmas of the interval domain (towards T7): add, sub, neg, mul, Euclidean quotient (corners and magnitude), the rounded decimal quotient `roundDiv` of `round(a / b, to = T, mode = m)` (floor and ceiling corners, every mode of R-17-MATH-9), remainder, midpoint, join, meet, inclusion, non-zero divisor, path narrowing |
| [`Featherweight/ExprSound.lean`](Featherweight/ExprSound.lean) | Expression analysis sound against `Eval` (towards T7): concretisation `Conc`/`Covers`, expressions never change a binding, `peval` sound for every expression, `aprim`/`aexpr` sound on the arithmetic fragment, no `DivisionByZero` in an accepted arithmetic expression |
| [`Featherweight/ExprT7.lean`](Featherweight/ExprT7.lean), [`ExprCases.lean`](Featherweight/ExprCases.lean), [`ExprProof.lean`](Featherweight/ExprProof.lean) | T7 for expressions: no logic panic, results admitted, valid for their static type (`ExprOK`), given sound calls (`CallOK`); a call through a function value (`expr_callValue`); a slice's bounds `sliceCheck` by intervals or by the facts (`slice_no_oob`, `relSlice_valid`, R-17-LIST-13), a callee's `require` from the caller's facts (`reqAt1_sound`), call atoms renamed argument by argument through a parameter whose type keeps the value (`conform_id`, `renArgs_vals`) |
| [`Featherweight/CloTy.lean`](Featherweight/CloTy.lean), [`CloCases.lean`](Featherweight/CloCases.lean) | What a function type says of a run-time value (`CloTy`): every closure inside it is one the program created at that type, its function's `require` proven for every argument of its parameter types and its environment bound (`proveClosure`); kept by `conform`, every primitive (an iterator's elements keep their source's closures, `CloTy.iter`), record, field, injection, call and `case` binder |
| [`Featherweight/StmtT7.lean`](Featherweight/StmtT7.lean), [`CheckFacts.lean`](Featherweight/CheckFacts.lean), [`StmtProof.lean`](Featherweight/StmtProof.lean), [`FlowShape.lean`](Featherweight/FlowShape.lean), [`StmtCases.lean`](Featherweight/StmtCases.lean), [`StmtLoop.lean`](Featherweight/StmtLoop.lean), [`StmtLoan.lean`](Featherweight/StmtLoan.lean), [`StmtBlock.lean`](Featherweight/StmtBlock.lean) | T7 for statements and blocks (`SPost` on every completion): the runtime invariant `SInv` with the facts' `RelDom.FHolds` beside it, `Check`'s environment growth (`Ext`), every statement form, `while`, calls with loans, the statement fuel step |
| [`Featherweight/Frame.lean`](Featherweight/Frame.lean) | Names a block does not assign keep their values or die |
| [`Featherweight/FrameGrow.lean`](Featherweight/FrameGrow.lean) | Lists a block only appends to stay as long as they were, longer, or dead; the loop head keeps their entry length |
| [`Featherweight/TripRun.lean`](Featherweight/TripRun.lean) | The trip-count rule (R-10-INVARIANT-1) at run time: one completed iteration of a counted loop (the translation of a range `for`, ascending or descending, or of a `for` over a collection) moves its counter one step and each accumulator (`acc = acc + e` or `acc - e`, at the top of the body or of the element arm) by one increment (`trip_iter`), so the head `tripHead` narrows covers every iteration (`trip_covers`); a loop with no other `exit` is left by its test after at least the least number of updates (`trip_exit`), so the exits `tripLeave` narrows cover the frame (`trip_leave_covers`) |
| [`Featherweight/NoExit.lean`](Featherweight/NoExit.lean) | A block with no `exit` of its own (`exitFreeB`: none outside a nested `while`) never ends in `exit` (`block_not_exit`): expressions, calls and `while` never do, by a fuel induction over the interpreter |
| [`Featherweight/T7Rel.lean`](Featherweight/T7Rel.lean) | T7 for release calls (`RelOK`, `relOK_succ`): a class's declared `release` (`Fn.releases`) runs in a frame binding the record's fields (`br7`), its body proven from `stRel` and checked by `checkReleaseFn` (`RelFnOK`), so its answer is not a logic panic |
| [`Featherweight/CallProof.lean`](Featherweight/CallProof.lean) | T7 for calls (`CallOK`): parameters, `require`, body, return value, `ensure`, finals, from what `checkFn`/`proveFn` establish |
| [`Featherweight/T7.lean`](Featherweight/T7.lean) | **Theorem T7** (`Core.t7`): a proven program, with a trusted oracle and a `main` with no parameters and no `require`, never ends in a logic panic; no `sorry`, standard axioms only |
| [`Featherweight/WT.lean`](Featherweight/WT.lean), [`T1Prim.lean`](Featherweight/T1Prim.lean), [`T1Expr.lean`](Featherweight/T1Expr.lean), [`T1ExprProof.lean`](Featherweight/T1ExprProof.lean) | T1/T2 for expressions and primitives (the iterator primitives `prim_iterOf_*`, `prim_iterNext`, `prim_iterAdvance`): shape typing `WT` (program-relative; an iterator's source is a list, set or map of its element type), the typed-oracle premise `OracleTyped`, `conform` never stuck, the owner-table invariant `OwnInv` kept by every computation (`ownAt`), `ExprOK1`/`CallOK1` |
| [`Featherweight/T1Inv.lean`](Featherweight/T1Inv.lean), [`T1Stmt.lean`](Featherweight/T1Stmt.lean), [`T1Cases.lean`](Featherweight/T1Cases.lean) … [`T1Cases4.lean`](Featherweight/T1Cases4.lean) | T1/T2 for statements and blocks (`TPost` on every completion): the statement invariant `TInv` with the owner accounting `live ~ owned ++ outer`, every statement form, `while`, `try`, `case`, statement calls with copy-back |
| [`Featherweight/T1Call.lean`](Featherweight/T1Call.lean) | T1/T2 for calls (`CallOK1`): parameters, `require`, body, result, `ensure`, finals, the caller's frame restored |
| [`Featherweight/T1T2.lean`](Featherweight/T1T2.lean) | **Theorems T1 and T2** (`Core.t1`, `Core.t2`): an accepted program, under an oracle that answers with values of the gateways' types (`OracleTyped`) and a `main` with no parameters, never ends stuck and returns a value of `main`'s result type; on a normal or panicking end no handle is live and every handle created was released exactly once. No `sorry`, standard axioms only. Also the one trust premise `OracleSound` (giving both `OracleTyped` and T7's `OracleTrusted`) and **`Core.t1_t7`**, T7 as rationale 27 §8 states it: a proven program under `OracleSound`, from a `main` with no parameters and no `require`, is never stuck and never ends in a logic panic |
| [`Featherweight/Effects.lean`](Featherweight/Effects.lean) | **The effect analysis is sound** (R-11-FNTYPE-1..4, R-00-PURITY-5, R-15-TRY-1): with a closed effect table and handle releases that panic only with ambient groups (`ReleaseTrusted`), every expression, statement, call and release call (`FxN.rel`: a declared `release` function's body, its `StackExhausted`, the releases of its unwind) ends in a panic its effects admit (`Admits`: logic, fatal, ambient, listed) and, when pure, takes no oracle step (`FxH`; `Core.Effects.callFn_fx`, `Core.Effects.stmt_fx`); a call through a value of type `T` created at `T` (`WT`) raises only what `T` declares and, for a pure `T`, leaves the gateway log unchanged (`Core.Effects.callValue_fx`, `Core.Effects.callValue_sound`). No `sorry`, standard axioms only |
| [`Featherweight/T3.lean`](Featherweight/T3.lean) | **Theorem T3** (`Core.t3`): the outcome depends on the oracle only through the answers to the gateway calls the run actually makes — two oracles that agree on every call in the run's gateway log (`St.gwLog`, gateway calls and release steps) give the same run (outcome and final state), for runs with the same stack headroom. For every program. No `sorry`, standard axioms only |
| [`Featherweight/Rel.lean`](Featherweight/Rel.lean) | Relational runs (`Sim`, `SimAt`): two computations from related states, with a state-aware signal relation; the rules T5 and T6 are built from |
| [`Featherweight/T4.lean`](Featherweight/T4.lean) | **Theorem T4** (`Core.t4`, `t4_noAlias`, `t4_send`): a value of a handle-free type contains no handle anywhere (`WT` now types an iterator's source); updating one binding changes no other; binding a handle-free value touches no owner table |
| [`Featherweight/PureSet.lean`](Featherweight/PureSet.lean) | The purity rule and its checker: `pureE`/`pureS`, `pureStep`, `pureSet`; read by the proof layer's call atoms (`Proof.callAtom`) |
| [`Featherweight/CallDefs.lean`](Featherweight/CallDefs.lean) | The phases of a call as definitions (`callInner`, `endPhase`) and `callFn_eq`, shared by `CallProof`, `T6` and `PureCall` |
| [`Featherweight/PureCall.lean`](Featherweight/PureCall.lean) | A pure call has one value per frame: `pureE`/`pureS`/`PureFn` (no gateway, no call through a function value, no loan call, `try` or owner-table statement; calls only into the set), `pureSet` (a checked fixpoint, `pureSet_closed`), and `pure_det`: two evaluations of a pure expression in states with the same bindings — any owner table, gateway history, oracle, headroom, fuel — that both return a value return the same one (a relational fuel induction over `Rel.lean`'s `Sim`); `call_det`: two calls of a pure function on the same arguments that both return give the same result, any caller frames (the value of a call atom, `RelEval.CallAgree`) |
| [`Featherweight/T6.lean`](Featherweight/T6.lean) | **Theorem T6** (`Core.t6`): the compiler's evaluation of an expression (empty state, no gateways) that ends with a value or a panic gives the same completion at run time — in any state with the same stack headroom, under any oracle, with at least as much fuel — and changes nothing |
| [`Featherweight/Deloan.lean`](Featherweight/Deloan.lean) | The loan rewrite of T5 (`deloan`): a plain copy and a loan copy of every function; a loan call becomes a call of the loan copy and a rebinding of the loaned variables; the syntactic premises `Clean` |
| [`Featherweight/CleanCheck.lean`](Featherweight/CleanCheck.lean) | `Clean`, decided: `cleanB` with `cleanB_sound` (`cleanB p = true → Clean p`), and `cleanWhy`, the first premise that fails. `featherweight run` prints the verdict, and a sweep over the conformance fixtures fails on any translated fixture that is not clean, so "true of translated Brava" is checked on the corpus |
| `Featherweight/T5*.lean` | **Theorem T5** (`Core.Deloan.t5`, `deloan_clean`): for a `Clean` program, a run ending normally, by a panic or by a foreign fault ends the same way after the rewrite (fuel `φ p n`, the same stack headroom: each call stays one call), with the same owner table and gateway log; the rewritten program keeps a loan and a `mutable` parameter only for a function whose `mutable` parameters carry handles (`keeps`: its callee releases the lent handles on a panic), and has no other |
| [`Featherweight/T5Rel.lean`](Featherweight/T5Rel.lean) | T5 for release calls: a value's units in the rewrite are its units with each release call mapped to the plain copy (`relUnits_deloan`); the release machinery over related steps (`Sim.releaseAllG`, `Sim.releaseUnwindG`); a release call relates to its plain copy's (`rel_succ`, `N5.rel`) |
| [`Featherweight/T5Keep.lean`](Featherweight/T5Keep.lean) | T5 for kept loans: a loan of a function whose `mutable` parameters carry handles stays a loan, its plain copy keeps the parameters `mutable`; both runs release the same units on a panic (`call_succK`, `lentUnitsOf_rev`) and copy back or kill alike (`ss_loanCallK`). |
| [`Featherweight/Gen.lean`](Featherweight/Gen.lean) | Random well-typed core programs; checks T1–T3 and T5 on every accepted run and T7 on every proven one (the checks follow from the theorems: `t1_check`, `t2_check`, `t3_check`) |
| [`Featherweight/Json.lean`](Featherweight/Json.lean) | JSON interchange: Lean's derived `ToJson`/`FromJson` for every core type — the format `bravac --emit-core` writes |
| [`Featherweight/Examples.lean`](Featherweight/Examples.lean) | Hand-written programs with `#guard` checks |
| [`Featherweight/Mini.lean`](Featherweight/Mini.lean) | T7 in miniature: interval analysis soundness, no `RangeOverflow` |

## Building and running

Build (toolchain pinned in `lean-toolchain`):

```
lake build
```

Random testing (`count`, first seed, fuel; `show <seed>` prints one program; `ieee <n>` checks the core's
float arithmetic against the hardware on `9n` random operations):

```
.lake/build/bin/featherweight.exe 100000
```

Running a Brava program: `bravac --emit-core prog.brava > prog.json` translates a
checked program to core terms (`llvm_compiler/core/`; constructs outside the translated fragment are
`E_CORE_UNSUPPORTED` errors), then

```
.lake/build/bin/featherweight.exe run prog.json [fuel] [stack]
```

prints the `Check` verdict, the proof verdict (with the reason when not proven), whether the program is
`Clean` (T5's premise, `Deloan.cleanB`; with the failing premise when not) and the outcome.
The program's output is the log of its `Io.print_line` gateway steps (`St.gwLog`; the run oracle `runOracle` answers each `true`, the acquire gateway `C'acquire` of a translated `Releasable` class a fresh handle, a handle's release step a return, every other gateway `ForeignFault`), printed as `out:` lines after `output: complete` (or `incomplete` when the translation dropped a `say`); the fixture sweep compares it
with `#@expect-stdout` on returned runs (rationale 27 §8).

The statements, premises and proof structure of T4 to T6 are described in [`T456.md`](T456.md).

## Release functions

A `Releasable` record's declared `release` (R-15-WITH-7) is a function with `Fn.releases = some R`
(optional `releases` in the JSON; the translator emits none). Its parameters are the record's fields in
field order, so each `Releasable` member is an owner binding and `Check`'s owner rules apply unchanged.
A release releases **units** (`Val.relUnits`): a handle is one oracle step, a record whose type declares
a `release` one call of it on its field values, anything else its components' units in field and
element order (R-15-WITH-10/-12). `callRelease` runs the call in a frame (`StackExhausted` past the
headroom, releasing every argument's units in its unwind, R-15-CAT-8, R-15-WITH-20), binds the
parameters with no `conform` and no `p'old`, runs the body; at its end every handle-carrying parameter
must be dead (R-15-WITH-8), and on a panic the live ones are released in the unwind (R-15-WITH-14).
Release panics combine as an oracle step's do (R-15-WITH-13/-14). A release costs one fuel level, like
a call. `Check` (`checkReleaseFn`, mirroring `check/rule_releasable.go`): no result, `require`,
`ensure` or `mutable` parameter, at most one per record, handle-carrying parameters consumed and dead at
the end, never named by a call, closure or `main` (R-15-WITH-18); `relTyOk` ties a record's field types
to its release function's parameter types. Effects: the release functions' effects are the
`releaseGw` entry of `summaries`, which every `with` and `release` may raise (`relRaises`).
Proofs: every fuel-indexed structure (`FxN`, `FitsAt`, `FrameAt`, `NXAt`, `OwnAt`, `AllOK1`, `DetN`,
`N6`, `T7At`, `N5`) has a release-call case beside the call case, and the release machinery's lemmas
are stated over an arbitrary step. T5 relates a release call to its `plainFn` copy's (`rel_succ`,
`T5Rel.lean`); `Clean` adds `RelFnClean` (a release function's record name is not the rewrite's,
its parameters are neither lent nor `mutable`), and `Inv` types only lent variables and `mutable`
parameters (`TypedName`), since a release frame binds its parameters unconverted.


## Counted Featherweight

The library `Counted` (`lake build Counted`, independent of `Featherweight`) is the counted-heap
model of the Store and the ownership IR (OIR), with an executable validator proved against it:
for every program the counts equal the number of live references, no cell is released twice, an
immortal cell is never freed and nothing leaks at exit (`Counted.invA_reach`,
`Counted.count_eq_holders`, `Counted.drain_live`, `Counted.immortal_stays`, `Counted.exit_no_leak`);
for a program the validator accepts no reachable state is stuck (`Counted.validate_sound`,
`Counted.validate_run`). No `sorry`, standard axioms only (`lake build Counted.Audit`).
`.lake/build/bin/counted.exe check prog.json` reads the JSON the Go validator is tested against.
Model, OIR, theorems, what is not yet proven and the JSON shape: [`COUNTED.md`](COUNTED.md).

## Not yet covered

The proven fragment is narrower than rationale 27 §2–§6 (rationale 27 §8, "Not yet
covered by the Lean core"):

- Iterators over values only: `iterOf`, `iterNext`, `iterAdvance` make `for` over a List, Set, Map
  or String a core program (R-10-LOOP-4; ascending order for a Set or Map, R-07-COLL-4; a Map by its entries
  `entryTy`; a String by its code points, the iterator of its `List(CodePoint)`, R-03-STRING-1); the translation advances the hidden iterator by a loaned `next` (a generated
  `next'N(mutable it, mutable item)`), which `Check` accepts: a variable lent inside a `try` in a loop body
  is dead at the loop's head exactly when it may be dead at a loop-back, and after the loop when it may be
  dead at an `exit` (R-00-MUTABLE-20; `loopHead`, `loopExit`). Iterating a `Releasable` collection borrows its elements (R-15-WITH-17): `decl it := iterOf(src)`
  over a live owner or borrowed parameter declares a borrower of `src` (`declBorrow`), advanced by
  `it = iterAdvance(it)` (`assignBorrow`), and `src` is not released, moved or in transit while lent;
  T1/T2 hold it through `TInvB` (`T1Borrow.lean`). `case iterNext(it)` binds the element as a borrower of
  `src` (`caseBorrow`; T1 `stmt1_case`, T7 `stmt_case`). That binder is the element's only form (R-10-LOOP-4,
  R-15-WITH-17; `Examples.forBorrow` is the loop): `Check` rejects any other binding of `iterNext(it)`
  and a `mutable` loan of a borrower (`next'N`). T2, T5 and T7 cover the borrowing loop (`Examples.forBorrowProg`:
  clean, its `Deloan` rewrite releases the same handles, proven). The translator emits `with`, `move`, `release` and `Fn.releases` for `Releasable` classes (a hidden handle field from the generated gateway `C'acquire`, rationale 27 §8) and no borrowing loop.
  (An iterator holds the list of what it yields; binding one checks its elements, and the proof
  layer knows them by an interval, `AVal.coll`, so a loop over range elements proves.)
- Handle-valued maps: a construction moves the owners it names (R-15-WITH-3/-4), a `Releasable`
  parameter is borrowed, and a field or element holding a handle is read only as an argument. A map whose
  values carry a handle is not a core form beyond `[]`: `insert` over a present key releases the old value
  (R-15-WITH-24), an effect the pure `insert` primitive cannot carry. The release step at one key,
  `Stmt.mapRelease m k`, and the move step `Stmt.mapTake x m k body` (own the optional result of a map take) are accepted
  and proven (`T1Map.lean`, `T1MapTake.lean`, `MapT7.lean`, T5 in `T5Stmt.lean`).
  `Stmt.withMatch` takes over the optional or owning `Result`. On success it transfers the full
  payload into an ordinary owner scope. `NONE` takes the failure arm without a binding, and
  `Err` binds its error read-only. Both arms start with the transit wrapper dead. The put step
  `Stmt.mapPut m k x` (`put(m, k, x)`, R-17-MAP-2: the key bound to the key type as any binding, `x` moved in,
  a replaced value released after) is accepted and proven for T1–T7 (`T1MapPut.lean`: `TInvN.mapMerge`,
  `stmt1_mapPut`; `MapT7.lean`: `stmt_mapPut`; T5 in `T5Stmt.lean`). `m = clear(m)` (R-15-WITH-28) is the dedicated step
  `Stmt.mapClear m`: the map is emptied and every value it held released in ascending key order, `m` staying a
  live owner of the empty map (a lent parameter hands it back); accepted by `checkMapClear` and proven for
  T1–T7 (`T1MapClear.lean`: `TInvN.mapClearRelease`, `stmt1_mapClear`; `MapT7.lean`: `stmt_mapClear`; T5 in
  `T5Stmt.lean`; `Examples.clearLentProg`). The form `Gen.clearThen` (`release m`, then a fresh `with` owner of the
  emptied map) stays accepted for an owner of the same frame (`Examples.mapClearProg`). `merge(a, b, resolve = f)` (R-17-MAP-4) is the dedicated step `Stmt.mapMerge a b f`: `b`'s entries merge
  into `a` in key order, a shared key resolved by `f` on its two borrowed values (the result freshly owned,
  as `CPost1` guarantees for every checked function) with both inputs released after. `Check` accepts it
  (`checkMapMerge`, `resolverOk`) and T1–T7 are proven (`T1MapMerge.lean`: `stmt1_mapMerge`;
  `MergeT7.lean`: `stmt_mapMerge`, both owners havocked and the resolver's `require` proven for every
  argument of its parameter types; T5: `ss_mergeAll`, owners neither lent nor parameters). The only gap
  left: the translator emits none of these steps (the core JSON has no map-step forms and the
  translator models no `Releasable` map as an owner). Unions and optionals are not
  owners (R-15-WITH-3) and sets of handles are rejected (R-15-WITH-25): those are `Check` rejections, not gaps.
- Map steps on a lent map in the translator: the core lends a `with mutable` owner of handles to a
  `mutable` parameter (`checkLoanCall`, T1, T7) and T5 keeps such a loan a loan (`T5Keep`); the translator
  emits a `with mutable` owner of a `Releasable` class or list and its loans, and no step on a lent
  `Releasable` map (`m = put(m, k, h)`, `m = remove(m, k)`, `m[k] = h`): the core JSON has no map-step forms
  and the translator models no handle map as an owner.

## Other notes on the core

Presence (R-08-CHECK-1/-3): `x?` is the core's `x <> NONE`. `AVal.present e` is an optional known
present (a literal `some`, or `x` on a path where `x?` held, `refineNone`); `RefineSound.refineNone_sound`
proves the narrowing, so a callee's `require x?` is proven under the guard. The Go prover ports it.

Code points (rationale 27 §8): a range carries its excluded intervals (`Ty.range … except`,
R-02-EXCEPT-1), so `CodePoint` is `0..0x10FFFF except 0xD800..0xDFFF` (`codePointTy`,
R-02-CODE-2) and binding a surrogate raises `RangeOverflow` (R-02-CODE-3); a glyph subset is a
range with holes widening to `CodePoint`. Names and glyphs are spellings the translation resolves
to numbers. The proof layer knows a string's element as a value of `codePointTy`.

`try` exhaustiveness (R-15-TRY-3) is checked by `Check` itself (`tryCovers`).

## Independent review package

`review.cmd` (about 15 minutes): Lean checks the proofs, not
whether the definitions and theorem statements say what rationale 27 says. `review.cmd`
writes `review/Review.lean` (every file merged in dependency order, each proof replaced by
`sorry` by `tools/StripProofs.lean`), `review/Featherweight_Spec.md` (a brief for the
reviewer, rationale 27, and the text of every spec rule the Lean cites) and `review/axioms.txt`. It fails if the build fails, if a core theorem uses a
non-standard axiom, or if the stripped file does not compile with exactly one `sorry` per
stripped proof. Give the two `review/` files, and nothing else, to a reviewer that has not
seen the proofs. The stripped-file checks run one Lean process per CPU (`review.cmd N` for N).

## Reproducing the claims

Pinned by `lean-toolchain` (Lean 4.35.0), `lakefile.toml` and `lake-manifest.json`. From a clean clone, `lake build` (in this directory) checks every proof; then `lake build Featherweight.Audit` runs the axiom audit (`Featherweight/Audit.lean`: the named theorems and a whole-library scan must use only `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`; it fails the build otherwise; `review.cmd` runs it too); then `lake exe featherweight N` runs the random checks of T1–T3, T5 and T7 on `N` generated programs (prints the coverage counts, exit code 1 on a counterexample). `lake exe featherweight 100000` is the overnight run. `tools/mutate.py` mutates the rules one line at a time and reports which mutants the build or the fuzzer catches ([`MUTATION_REPORT.md`](MUTATION_REPORT.md)).
