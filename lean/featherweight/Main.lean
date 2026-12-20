
import Featherweight.Gen
import Featherweight.Json
import Featherweight.CleanCheck
import Featherweight.Text
import Featherweight.Hardware

open Core Core.Gen

/-- A value of the type `t` the host could answer (`featherweight run`'s default host answer,
rationale 27 section 8): the success of a step (`TRUE`), the least non-negative number of a range,
the first member of an enumeration or union, an empty collection, `NONE`, each field of a record
by the same rule. `none` for a type with no such value (a handle, a function, a position): the
answer is then a foreign fault. The guard (`guardOracle`) refuses any answer that does not fit the
declared result type or its `ensure`, so the default is one candidate answer among all the
answers the theorems quantify over. -/
partial def hostDefault : Ty → Option Val
  | .range _ lo hi _ _ => some (.int (if lo ≤ 0 ∧ 0 ≤ hi then 0 else lo))
  | .integral => some (.int 0)
  | .decimal _ pl lo hi _ => some (.dec (if lo ≤ 0 ∧ 0 ≤ hi then 0 else lo) pl)
  | .boolean => some (.bool true)
  | .enum n (_ :: _) => some (.lit n 0)
  | .record n fs => do
      let vs ← fs.mapM fun (f, t) => (hostDefault t).map fun v => (f, v)
      some (.record n vs)
  | .union _ ((tag, t) :: _) => (hostDefault t).map (.tagged tag)
  | .opt _ => some .none
  | .list _ => some (.list [])
  | .set _ => some (.set [])
  | .map _ _ => some (.map [])
  | _ => none

/-- The oracle of `featherweight run` (#520, rationale 27 §8): a program's standard output is the
log of its output gateway calls (`Io.print_line`, declared by `bravac --emit-core`); each answers
`true`. The acquire gateway `C'acquire` of a translated `Releasable` class `C` (finding #807)
answers a fresh handle, and the release step of a handle (`releaseGw`) returns: the class's
declared `release` is the record's release function, which the core runs itself, and the handle
it releases last stands for the obligation, with no foreign action of its own. `Parse.thunk_word` answers a number derived from the closure it is given (a lazy node's identity). Every other gateway
is answered by `runOracle` below (a foreign fault here). -/
def runOracleFixed : Oracle := fun g vs _ =>
  if g == "Io.print_line" then .value (.bool true)
  -- the machine word that names a closure (`Parse`'s `thunk_word`, a lazy node's identity): a
  -- function of the closure value, the same for equal closures; it assumes nothing beyond the
  -- declared range `0..2^63-1` (an answer outside it is refused by the guard, `guardOracle`)
  else if g == "Parse.thunk_word" then
    .value (.int ((toString (repr vs)).hash.toNat % 9223372036854775808 : Nat))
  -- the host's instructions (`Hardware.*`, finding #2032): answered by Lean's `Float`; an answer
  -- outside the declared result type is refused by the guard
  else if g.startsWith "Hardware." then
    match hwAnswer g vs with
    | some v => .value v
    | none => .foreignFault
  -- the target constants of `Platform` (the first member of each enumeration is Windows, X86_64,
  -- Little): the host the corpus' expected output was recorded on, Windows on x86-64
  else if g == "Platform.PATH_SEPARATOR" then .value (.list [.int 92])
  else if g == "Platform.LINE_ENDING" then .value (.list [.int 13, .int 10])
  else if g == "Platform.FILENAME_CASE_SENSITIVE" then .value (.bool false)
  else if g == "Platform.PAGE_BYTES" then .value (.int 4096)
  else if g == "Platform.CACHE_LINE_BYTES" then .value (.int 64)
  else if g.endsWith "'acquire" then .newHandle
  else if g == releaseGw then .value .none
  else .foreignFault

/-- The host answers of `featherweight run`: the stateless ones below, and for any other gateway
the default value of its declared result type (`hostDefault`). A program whose output depends on
such an answer is compared with the host only where the program fixes the answer; every answer
the guard admits is a possible host answer, and the theorems hold for each. -/
def runOracle (p : Program) : Oracle := fun g vs k =>
  match runOracleFixed g vs k with
  | .foreignFault =>
      match p.gateways.find? (·.name == g) with
      | some gw => match hostDefault gw.result with
          | some v => .value v
          | none => .foreignFault
      | none => .foreignFault
  | r => r

/-- The text of a list of code point values (a `String` is a `List(CodePoint)`, R-03-STRING-1). -/
def cpText (vs : List Val) : String :=
  vs.foldl (fun acc v => match v with | .int n => acc.push (Char.ofNat n.toNat) | _ => acc) ""

/-- The output lines of a run: the text of each `Io.print_line` call, in call order. -/
def outputLines (r : Run) : List String :=
  r.final.gwLog.reverse.filterMap fun
    | ("Io.print_line", [.list vs], _) => some (cpText vs)
    | _ => none

/-- `featherweight [count] [first-seed] [fuel]`: generate `count` programs,
run the accepted ones, and check T1–T3 and T5 (and T7 on proven programs) on each run. Exit code 1 if any
theorem broke. `featherweight show <seed>` prints one generated program.
`featherweight ieee <n>` checks the core's IEEE arithmetic (`Ieee`) against the hardware on `9n` random operations.
`featherweight run <file.json> [fuel] [stack]` reads a core program written by
`bravac --emit-core`, checks and proves it, decides T5's premise (`Deloan.cleanB`), runs its `main`
under `runOracle` and prints the run's output lines (`out:`, the `Io.print_line` log)
with `stack` calls of stack headroom (default 10000; past it a call raises `StackExhausted`,
R-15-CAT-8). Exit code 2
if the file does not decode, 1 if the run is stuck or ends in a logic panic. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["show", seed] =>
      let p := genProgram seed.toNat!
      IO.println (repr p)
      IO.println s!"check: {match checkAll p with | .ok () => "accepted" | .error m => m}"
      IO.println s!"run:   {outcomeKey (run p (oracle := guardOracle p (oracle (seed.toNat! % 4 == 0))) (stack := genStack)).outcome}"
      return 0
  | ["text", n] =>
      -- `n` finite doubles (random bit patterns, with 1/4 of them near small integers and
      -- decimals) as `bits text`, for `tools/check_text.py`, which compares the text with the
      -- shortest round-trip printing of another implementation
      let mut x : Nat := 0x9E3779B97F4A7C15
      for i in [0:n.toNat!] do
        x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
        let y := (x * 2862933555777941757 + 3037000493) % 2 ^ 64
        let mk : Rat → UInt64 := fun r => fround .double false (r * (unitScale : Rat))
        let bits : UInt64 :=
          if i % 4 == 0 then UInt64.ofNat ((x % 0x7FEFFFFFFFFFFFFF) + (y % 2) * 2 ^ 63)
          else if i % 4 == 1 then
            mk ((((x % 2000001 : Nat) : Int) - 1000000 : Int) / ((10 ^ (y % 7) : Nat) : Rat))
          else mk (((x % 4000000000000 : Nat) : Rat) / ((10 ^ (y % 12) : Nat) : Rat))
        if fnan? bits || finf? bits then continue
        IO.println s!"{bits} {fmtFlt .double bits}"
      return 0
  | ["ieee", n] =>
      let (cnt, bad) := ieeeCheck n.toNat!
      IO.println s!"IEEE arithmetic, core against hardware: {cnt} operations, {bad.length} disagreements"
      for m in bad.take 20 do IO.println s!"  {m}"
      return (if bad.isEmpty then 0 else 1)
  -- `featherweight prove <file.json>`: the proof layer alone on a term as bravac's proof mode
  -- writes it (`bravac --emit-proof-core`, finding #910; it may hold proof-mode terms, which
  -- `Check` rejects): the verdict, then every function's first undischarged obligation, as
  -- `bravac --prove-core` prints them (`verification/tools/prove_agree.py` compares the two)
  | ["prove", file] => do
      let text ← IO.FS.readFile file
      match Program.ofJsonString text with
      | .error e =>
          IO.eprintln s!"featherweight: {file}: {e}"
          return 2
      | .ok p =>
          IO.println s!"proof: {match Proof.proveProgram p with | .ok () => "proven (T7 applies)" | .error m => s!"not proven: {m}"}"
          for fn in p.fns.filter (!·.external) do
            match Proof.proveFn p fn with
            | .ok () => pure ()
            | .error m => IO.println s!"failure: {fn.name}: {m}"
          return 0
  | "run" :: file :: rest => do
      let fuel := (rest[0]?.bind String.toNat?).getD 100000
      let stack := (rest[1]?.bind String.toNat?).getD 10000
      let text ← IO.FS.readFile file
      match Program.ofJsonString text with
      | .error e =>
          IO.eprintln s!"featherweight: {file}: {e}"
          return 2
      | .ok p =>
          let p := p.cacheFx
          IO.println s!"check: {match checkAll p with | .ok () => "accepted" | .error m => m}"
          IO.println s!"proof: {match Proof.proveProgram p with | .ok () => "proven (T7 applies)" | .error m => s!"not proven: {m}"}"
          -- the verdict is `cleanB` (proven to give `Clean`); `cleanWhy` only names the failure
          IO.println s!"clean: {if Deloan.cleanB p then "yes (T5 applies)" else s!"no: {(Deloan.cleanWhy p).getD "a premise of T5 fails"}"}"
          let r := run p (oracle := guardOracle p (runOracle p)) (fuel := fuel) (stack := stack)
          IO.println s!"run:   {outcomeKey r.outcome}"
          let complete := !p.gateways.any (·.name == "Io.output_incomplete")
          IO.println s!"output: {if complete then "complete" else "incomplete"}"
          for l in outputLines r do IO.println s!"out: {l}"
          return (if r.notStuck && r.noLogicPanic then 0 else 1)
  | _ =>
  let count := (args[0]?.bind String.toNat?).getD 1000
  let first := (args[1]?.bind String.toNat?).getD 0
  let fuel := (args[2]?.bind String.toNat?).getD 5000
  let st := testRange first count fuel
  IO.println s!"generated {st.generated}, accepted {st.accepted} ({st.usedHandles} released handles); rejected and stuck or leaking when run anyway: {st.rejectedBad} of {st.generated - st.accepted}"
  IO.println s!"proven (T7 applies): {st.proven}, of which {st.provenReturned} returned normally"
  IO.println s!"clean (`cleanB`, T5 applies): {st.clean} accepted, {st.cleanProven} also proven"
  IO.println "coverage by construct in `main` (accepted / proven programs containing it):"
  for (nm, (a, pv)) in censusNames.zip (st.cenAcc.zip st.cenProv) do
    IO.println s!"  {nm}: {a} / {pv}{if pv == 0 && st.generated > 0 then "   <- GAP: no proven program" else ""}"
  IO.println s!"declaring a float: {st.floatAccepted} accepted programs, {st.floatProven} of them proven"
  IO.println s!"with a power `a ** n` (R-00-REALPOW-1; integer, decimal and float bases): {st.powAccepted} accepted programs, {st.powProven} proven; with a run-time exponent `x ** k`: {st.powIAccepted} accepted, {st.powIProven} proven; with a real exponent `x ** y`: {st.powRAccepted} accepted, {st.powRProven} proven"
  IO.println s!"declaring a range with excluded intervals (Holed, CodePoint; R-02-EXCEPT-1): {st.holeAccepted} accepted programs, {st.holeProven} proven, {st.holeOverflow} runs panicked RangeOverflow"
  IO.println s!"testing `x?` in a condition (R-08-CHECK-1, `AVal.present`): {st.presAccepted} accepted programs, {st.presProven} proven"
  IO.println s!"proven with a counted loop (R-10-INVARIANT-1, #451/#483): {st.countedProven}; descending {st.downProven}, subtracting {st.subProven}, binding the exact least-count range {st.exactProven}, over a collection {st.elemProven}, calling `tally_int` {st.tallyProven}"
  IO.println s!"Releasable records and lists owned by main: {st.composite} accepted programs, {st.compositeReleased} of whose runs released handles"
  IO.println s!"Map release steps (mapRelease): {st.mapRelease} accepted programs"
  IO.println s!"Map move steps (mapTake): {st.mapTake} accepted programs"
  IO.println s!"Map put steps (mapPut): {st.mapPut} accepted programs"
  IO.println s!"Map merge steps (mapMerge): {st.mapMerge} accepted programs"
  IO.println s!"Map clears (`clearThen`, release then an emptied with owner): {st.mapClear} accepted programs"
  IO.println s!"declaring a class's `release` function (R-15-WITH-7/8): {st.relFn} accepted programs, {st.relFnReleased} of whose runs released handles, {st.relFnProven} proven, {st.relFnT5} clean and checked against the T5 rewrite"
  IO.println s!"runs in which a release panicked (R-15-WITH-13/14): {st.releasePanics}"
  IO.println s!"accepted programs with a `for` over a collection (R-10-LOOP-4): {st.forEach}"
  IO.println s!"  of them over a string, by code points (R-03-STRING-1): {st.strEach}"
  IO.println s!"  of them over a Releasable list, borrowing its handles (#520, R-15-WITH-17): {st.borrowEach}, {st.borrowProven} proven (T7), {st.borrowT5} clean and checked against the T5 rewrite"
  IO.println s!"  of them binding a borrowed element by `case iterNext` (#520): {st.borrowCase}"
  IO.println s!"proven programs iterating range elements (the proof layer knows an iterator's elements): {st.iterChecked}"
  IO.println s!"accepted programs with a loan in a loop body (R-00-MUTABLE-20, #482): {st.loopLoans}"
  IO.println s!"  of them inside a `try` (the loop's head, R-00-MUTABLE-20): {st.loopTryLoans}"
  IO.println s!"accepted programs lending to a function that owns a `with` (R-15-WITH-20, #481): {st.withLoans}; lending a function value or an iterator to one: {st.fnIterWithLoans}; lending a `with` owner's handle (#811): {st.handleLoans}, {st.handleLoansClean} clean and checked against the T5 rewrite (a kept loan)"
  IO.println s!"accepted programs raising a payload named by its record type (R-15-TRY-3): {st.typedPayload}"
  IO.println s!"function effects (R-11-FNTYPE-2): {st.fxAccepted} accepted programs create a `panics Oops` closure, {st.fxTry} of them call through one in a `try`; {st.fxRejected} create a closure at a type its effects do not fit, all rejected"
  IO.println s!"outcomes: returned {st.returned}, logic panic {st.logicPanic}, other panic {st.otherPanic}, foreign fault {st.foreign}, out of fuel {st.outOfFuel}"
  let (relN, relTight, relBad) := relCheck first count
  IO.println s!"lists a loop only grows keep their entry length at the head (#820): {st.growProven} proven programs with `rel_loop_grow`"
  IO.println s!"predicate calls read as their body (#803): {st.predProven} proven programs with a `require` (also nested in `and`/`not`, #802), an `if` condition or an `ensure` through `rel_half`, and its record field narrowed"
  IO.println s!"relational facts (RelDom, #701): {relN} checks, {relTight} tighter than the intervals alone, {relBad} unsound; {st.relProven} proven programs proven thanks to them (a `require`, an invariant, an `if` or `while` condition, a loop's failed condition, a declaration or assignment `x = e`; consulted in nested arithmetic, to make an `if` branch infeasible and, with `count(xs)` atoms, to prove a subscript in range, #756; atoms over `count(xs)`, kept through `xs = append(xs, v)`, products `e * k`, the left operand of `and`/`or`; an invariant on loop entry, #774; facts shifted through `x = x ± c` and an invariant after an iteration, #777; a call's `ensure` at `x = f(…)`, #804; a pure call `f(y)` as an atom, #814, with its `ensure` over a parameter renamed to the argument (`rel_ensp`), #814 (c)(2); an `==` `ensure` proven at `return e` and taken true at the call atom (`rel_eqat`), #814 (c)(3); the length `count(b.xs)` of a field path as an atom, #814 (c): {st.bagAccepted} accepted programs call `first_bag`; a pure body `return c.v` as the fact of its call atom, bounding a divisor, #856: {st.cellProven} proven programs divide by `cell_v`)"
  unless st.rejections.isEmpty do
    IO.println "sample rejections:"
    for m in st.rejections do IO.println s!"  {m}"
  if st.failures.isEmpty && relBad == 0 then
    IO.println "T1, T2, T3, T5, T7: no counterexample"
    return 0
  else
    IO.println s!"{st.failures.length} counterexamples:"
    for (seed, what) in st.failures.take 20 do IO.println s!"  seed {seed}: {what}"
    return 1
