/-
Featherweight Brava — hand-written core programs exercising `Eval`.
Each `#guard` is a check on one run; `#eval` shows the outcome.
-/
import Featherweight.Proof
import Featherweight.CleanCheck
import Featherweight.RelDom
import Featherweight.Gen
import Featherweight.PureCall

namespace Core.Examples

open Core

def small : Ty := .range "Small" 0 100 [] []
def file : Ty := .handle "File"

/-! ### Range check at return and `require` -/

-- add_one(5) = 6
#guard match (run example1 [.int 5]).outcome with
  | .returned (some (.int 6)) => true | _ => false

-- add_one(100) violates `require x < 100`: a logic panic (T7 would reject
-- this program unless every call site is proven)
#guard match (run example1 [.int 100]).outcome with
  | .panicked (.runtime .assertError) => true | _ => false

/-- Without the `require`, add_one(100) overflows `Small` on return. -/
def unchecked : Program :=
  { example1 with fns := example1.fns.map fun f => { f with require := [] } }

#guard match (run unchecked [.int 100]).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false

/-! ### Loans: copy in, copy back -/

/-- `inc(mutable c: Small)` adds one; `main` lends `c` twice and returns it. -/
def loans : Program where
  fns := [
    { name := "inc"
      params := [{ name := "c", ty := small, isMutable := true }]
      result := none
      body := [.assign "c" (.prim .add [.var "c", .val (.int 1)])] },
    { name := "main", params := [], result := some small
      body := [
        .decl "c" small (.val (.int 1)),
        .loanCall "inc" [.loan "c"],
        .loanCall "inc" [.loan "c"],
        .ret (.var "c")] }]
  main := "main"

#guard match (run loans).outcome with
  | .returned (some (.int 3)) => true | _ => false

/-- A loan that panics copies nothing back, and the variable is dead until
reassigned (R-00-MUTABLE-20): reading it after the `try` is stuck, so the
loan checking rule (§6 rule 2) must reject this program. -/
def deadAfterPanic : Program where
  fns := [
    { name := "boom"
      params := [{ name := "c", ty := small, isMutable := true }]
      result := none
      body := [.assign "c" (.val (.int 7)), .panic (.record "Oops" [])] },
    { name := "main", params := [], result := some small
      body := [
        .decl "c" small (.val (.int 1)),
        .try [.loanCall "boom" [.loan "c"]]
          [(.payload "Oops", "e", []), (.group .stackExhausted, "e2", [])],
        .ret (.var "c")] }]
  main := "main"

#guard match (run deadAfterPanic).outcome with
  | .stuck _ => true | _ => false

/-! ### Handles: exactly-once release (T2) -/

def files : List Gateway := [
  { name := "open", params := [], result := file },
  { name := "write", params := [file], result := .boolean }]

/-- `open` yields a fresh handle; `write` succeeds. -/
def fileOracle : Oracle := fun g _ _ =>
  match g with
  | "open" => .newHandle
  | _ => .value (.bool true)

/-- `with f: File = open() … end with` releases `f` on normal exit. -/
def withFile : Program where
  fns := [
    { name := "main", params := [], result := some .boolean
      body := [
        .with "f" file (.gateway "open" []) [
          .decl "ok" .boolean (.gateway "write" [.var "f"]),
          .ret (.var "ok")]] }]
  gateways := files
  main := "main"

#guard (run withFile (oracle := fileOracle)).allReleased
#guard match (run withFile (oracle := fileOracle)).outcome with
  | .returned (some (.bool true)) => true | _ => false

/-- An escaping panic still releases the handle during unwinding. -/
def withPanic : Program where
  fns := [
    { name := "main", params := [], result := some .boolean
      body := [
        .with "f" file (.gateway "open" []) [
          .panic (.record "Oops" [])]] }]
  gateways := files
  main := "main"

#guard (run withPanic (oracle := fileOracle)).allReleased
#guard match (run withPanic (oracle := fileOracle)).outcome with
  | .panicked (.user _) => true | _ => false

/-- Using a handle after `release` is stuck: the ownership checking rule
(§6 rule 3, "nothing is read after release") must reject it. -/
def useAfterRelease : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [.with "f" file (.gateway "open" []) [.release "f",
        .decl "g" .boolean (.gateway "write" [.var "f"])]] }]
  gateways := files
  main := "main"

#guard !(run useAfterRelease (oracle := fileOracle)).notStuck

/-- A foreign fault ends the program with no release (R-15-CAT-7). -/
def faulting : Oracle := fun g _ _ => if g == "open" then .newHandle else .foreignFault

#guard match (run withFile (oracle := faulting)).outcome with
  | .foreignFault => true | _ => false

/-! ### A release that panics (R-15-WITH-13, R-15-WITH-14, finding #474) -/

/-- An oracle under which every release step (`releaseGw`) panics with `g`. -/
def releaseRaising (g : Catalogue) : Oracle := fun n _ _ =>
  if n == "open" then .newHandle else if n == releaseGw then .raise g else .value (.bool true)

/-- An oracle under which the release steps with call numbers `ks` panic with `StackExhausted`. -/
def releaseRaisingAt (ks : List Nat) : Oracle := fun n _ k =>
  if n == "open" then .newHandle
  else if n == releaseGw then (if ks.contains k then .raise .stackExhausted else .value .none)
  else .value (.bool true)

-- R-15-WITH-13: on a normal exit the release panic propagates; the handle is released anyway
#guard (run withFile (oracle := releaseRaising .stackExhausted)).allReleased
#guard match (run withFile (oracle := releaseRaising .stackExhausted)).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false

-- R-15-WITH-14: during an unwind the original panic propagates, the release panic suppressed by it
#guard (run withPanic (oracle := releaseRaising .allocationFailure)).allReleased
#guard match (run withPanic (oracle := releaseRaising .allocationFailure)).outcome with
  | .panicked (.suppressing (.user (.record "Oops" [])) [.runtime .allocationFailure]) => true | _ => false

/-- Two nested owners: the inner release panics on the normal exit, and the outer one is still
released, during that panic's unwind. -/
def nestedFiles : Program where
  fns := [
    { name := "main", params := [], result := some .boolean
      body := [
        .with "a" file (.gateway "open" []) [
          .with "b" file (.gateway "open" []) [
            .ret (.val (.bool true))]]] }]
  gateways := files
  main := "main"

#guard accepts nestedFiles
-- calls 0, 1: the two `open`s; 2: the release of `b`; 3: the release of `a`
#guard (run nestedFiles (oracle := releaseRaisingAt [2])).allReleased
#guard match (run nestedFiles (oracle := releaseRaisingAt [2])).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false
#guard match (run nestedFiles (oracle := releaseRaising .stackExhausted)).outcome with
  | .panicked (.suppressing (.runtime .stackExhausted) [.runtime .stackExhausted]) => true | _ => false
#guard match (run nestedFiles (oracle := releaseRaisingAt [3])).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false
#guard (run nestedFiles (oracle := releaseRaisingAt [3])).final.released == [0, 1]

/-- A release panic is caught by an enclosing `try` (R-15-WITH-13): the handlers of a `try` around a
`with` cover the groups a release can raise. -/
def catchRelease : Program where
  fns := [
    { name := "main", params := [], result := some .boolean
      body := [
        .try [.with "f" file (.gateway "open" []) [.decl "ok" .boolean (.gateway "write" [.var "f"])]]
          [(.group .stackExhausted, "e", []), (.group .allocationFailure, "e2", [])],
        .ret (.val (.bool false))] }]
  gateways := files
  main := "main"

#guard accepts catchRelease
#guard match (run catchRelease (oracle := releaseRaising .stackExhausted)).outcome with
  | .returned (some (.bool false)) => true | _ => false
#guard (run catchRelease (oracle := releaseRaising .stackExhausted)).allReleased

/-- A `try` around a `with` that does not cover the release groups is rejected (R-15-TRY-3). -/
def uncoveredRelease : Program where
  fns := [
    { name := "main", params := [], result := some .boolean
      body := [
        .try [.with "f" file (.gateway "open" []) []] [(.payload "Oops", "e", [])],
        .ret (.val (.bool false))] }]
  gateways := files
  main := "main"

#guard !accepts uncoveredRelease

/-- A returned owner abandoned by a release panic of an enclosing `with` is released during the
unwind, as a consumed value is (R-15-WITH-20): nothing leaks. -/
def abandonReturn : Program where
  fns := [
    { name := "mk", params := [], result := some file
      body := [
        .with "a" file (.gateway "open" []) [
          .with "b" file (.gateway "open" []) [
            .move "c" "b", .ret (.var "c")]]] },
    { name := "main", params := [], result := some .boolean
      body := [.with "f" file (.call "mk" []) [.ret (.val (.bool true))]] }]
  gateways := files
  main := "main"

#guard accepts abandonReturn
#guard (run abandonReturn (oracle := releaseRaisingAt [99])).allReleased
#guard match (run abandonReturn (oracle := releaseRaisingAt [99])).outcome with
  | .returned (some (.bool true)) => true | _ => false
-- calls 0, 1: the `open`s; 2: the release of `a`, which panics; 3: the abandoned `c`
#guard (run abandonReturn (oracle := releaseRaisingAt [2])).allReleased
#guard match (run abandonReturn (oracle := releaseRaisingAt [2])).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false

/-- `release` that panics: the binding is dead and the handle released (T2). -/
def releasePanics : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [.with "f" file (.gateway "open" []) [.release "f"]] }]
  gateways := files
  main := "main"

#guard accepts releasePanics
#guard (run releasePanics (oracle := releaseRaising .allocationFailure)).allReleased
#guard match (run releasePanics (oracle := releaseRaising .allocationFailure)).outcome with
  | .panicked (.runtime .allocationFailure) => true | _ => false
-- the release step is logged with the gateway calls (T3)
#guard (run releasePanics (oracle := releaseRaising .allocationFailure)).final.gwLog.any (·.1 == releaseGw)

/-! ### `try` never catches a logic panic (R-15-TRY-4) -/

def catchLogic : Program where
  fns := [
    { name := "main", params := [], result := some small
      body := [
        .try [.decl "x" small (.val (.int 500))] [(.others, "e", [])],
        .ret (.val (.int 0))] }]
  main := "main"

#guard !(run catchLogic).noLogicPanic

/-! ### Loops, ordered sets, Euclidean remainder -/

/-- Sum 1..10 with `while`, skipping 5 with `next` and stopping after 8
with `exit`: 1+2+3+4+6+7+8 = 31. -/
def loop : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [
        .decl "i" .integral (.val (.int 0)),
        .decl "s" .integral (.val (.int 0)),
        .while (.prim .lt [.var "i", .val (.int 10)]) [] [
          .assign "i" (.prim .add [.var "i", .val (.int 1)]),
          .cond (.prim .eq [.var "i", .val (.int 5)]) [.next] [],
          .cond (.prim .eq [.var "i", .val (.int 9)]) [.exit] [],
          .assign "s" (.prim .add [.var "s", .var "i"])],
        .ret (.var "s")] }]
  main := "main"

#guard match (run loop).outcome with
  | .returned (some (.int 31)) => true | _ => false

/-- Inserting 3, 1, 2, 1 into a set gives ascending [1, 2, 3] (ruling R5). -/
def setOrder : Program where
  fns := [
    { name := "main", params := [], result := some (.set .integral)
      body :=
        [.decl "s" (.set .integral) (.val (.set []))] ++
        [3, 1, 2, 1].map (fun k => .assign "s" (.prim .insert [.var "s", .val (.int k)])) ++
        [.ret (.var "s")] }]
  main := "main"

#guard match (run setOrder).outcome with
  | .returned (some (.set [.int 1, .int 2, .int 3])) => true | _ => false

/-- remainder(-7, 2) = 1, always in 0..|b|-1 (§17.4). -/
def remainder : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.ret (.prim .rem [.val (.int (-7)), .val (.int 2)])] }]
  main := "main"

#guard match (run remainder).outcome with
  | .returned (some (.int 1)) => true | _ => false

#eval (run withFile (oracle := fileOracle)).final

/-- `while … try boom(mutable c) … end try; c = c + 1` — at the second
iteration `c` may be dead. -/
def loopLoan : Program where
  fns := [deadAfterPanic.fns.head!,
    { name := "main", params := [], result := none
      body := [
        .decl "c" small (.val (.int 1)),
        .while (.val (.bool true)) [] [
          .assign "c" (.prim .add [.var "c", .val (.int 0)]),
          .try [.loanCall "boom" [.loan "c"]]
          [(.payload "Oops", "e", []), (.group .stackExhausted, "e2", [])]]] }]
  main := "main"

/-! ### The checking rules (§6): accepted and rejected programs -/

-- accepted programs
#guard accepts example1 && accepts unchecked && accepts loans && accepts withFile
#guard accepts withPanic && accepts loop && accepts setOrder && accepts remainder
-- the checker accepts programs that may raise logic panics: rejecting them
-- is the proof layer's job (T7), not §6's
#guard accepts catchLogic

-- the two programs that got stuck in `Eval` are rejected
#guard !accepts deadAfterPanic
#guard !accepts useAfterRelease

def reason (p : Program) : String :=
  match checkProgram p with
  | .ok () => "accepted"
  | .error m => m

/-- One `main` with the given body and result type. -/
def mainOnly (body : List Stmt) (result : Option Ty := none) : Program :=
  { fns := [{ name := "main", params := [], result := result, body := body }]
    gateways := files, main := "main" }

-- copying a handle makes two owners
#guard !accepts (mainOnly [.with "f" file (.gateway "open" []) [
  .decl "g" file (.var "f")]])
-- a handle produced outside `with` has no owner and would leak
#guard !accepts (mainOnly [.decl "ok" .boolean (.gateway "write" [.gateway "open" []])])
-- released on one path only
#guard !accepts (mainOnly [.with "f" file (.gateway "open" []) [
  .cond (.val (.bool true)) [.release "f"] []]])
-- released on both paths is fine
#guard accepts (mainOnly [.with "f" file (.gateway "open" []) [
  .cond (.val (.bool true)) [.release "f"] [.release "f"]]])
-- a function with a result must return on every path
#guard !accepts (mainOnly [.cond (.val (.bool true)) [.ret (.val (.int 1))] []] (some .integral))
-- a case on @T must cover both states
#guard !accepts (mainOnly [
  .decl "o" (.opt .integral) (.val .none),
  .case (.var "o") [(.some "v", [])]])
#guard accepts (mainOnly [
  .decl "o" (.opt .integral) (.val .none),
  .case (.var "o") [(.some "v", []), (.none, [])]])
-- `try` never names a logic group (R-15-TRY-3)
#guard !accepts (mainOnly [.try [] [(.group .rangeOverflow, "e", [])]])
-- a variable lent inside a loop's try may be dead at the next iteration
#guard !accepts loopLoan

/-- `move` then `return` hands a `with` handle to the caller (R-15-WITH-4),
whose own `with` then owns it. -/
def handOver : Program where
  fns := [
    { name := "opener", params := [], result := some file
      body := [.with "f" file (.gateway "open" []) [.move "r" "f", .ret (.var "r")]] },
    { name := "main", params := [], result := some .boolean
      body := [.with "g" file (.call "opener" []) [.ret (.gateway "write" [.var "g"])]] }]
  gateways := files
  main := "main"

#guard accepts handOver
#guard (run handOver (oracle := fileOracle)).allReleased
#guard match (run handOver (oracle := fileOracle)).final.released with
  | [_] => true | _ => false

#eval reason useAfterRelease
#eval reason deadAfterPanic

/-! ### The proof layer (T7): proven and unproven programs -/

open Core.Proof in
def proofReason (p : Program) : String :=
  match proveProgram p with
  | .ok () => "proven"
  | .error m => m

open Core.Proof

/-- The proof layer accepts the program, which `Check` need not (a proof-mode term, finding #910:
`libAbsWhy`): `provenProgram` also asks for `Check`. -/
def provesOnly (p : Program) : Bool :=
  match proveProgram p with
  | .ok () => true
  | .error _ => false

-- `require x < 100` makes `x + 1` fit `Small` at the return
#guard provenProgram example1
-- without it the return may overflow
#guard !provenProgram unchecked
#eval proofReason unchecked
-- a literal out of range, even inside a `try` (which never catches it)
#guard !provenProgram catchLogic
-- loops over `Integral` need no invariant: nothing can overflow
#guard provenProgram loop

def tBurst : Ty := .range "Burst" 0 1000 [] []
def tReported : Ty := .range "Reported" 0 999 [] []
def tIncrement : Ty := .range "Increment" 0 100 [] []

/-- The §10.3.4 example: `burst` is bounded by its invariant, not its type. -/
def burst (invs : List Expr) : Program where
  fns := [
    { name := "burst_level", params := [], result := some tReported
      body := [
        .decl "burst" tBurst (.val (.int 0)),
        .while (.gateway "more_input" []) invs [
          .cond (.prim .le [.val (.int 900), .var "burst"]) [.assign "burst" (.val (.int 0))] [],
          .assign "burst" (.prim .add [.var "burst", .gateway "next_increment" []])],
        -- `return Reported(burst)`: a conversion binds an integer intermediate (R-02-COUNT-8)
        .ret (.prim .add [.var "burst", .val (.int 0)])] }]
  gateways := [
    { name := "more_input", params := [], result := .boolean },
    { name := "next_increment", params := [], result := tIncrement }]
  main := "burst_level"

def burstInvariant : Expr := .prim .le [.var "burst", .val (.int 999)]

#guard provenProgram (burst [burstInvariant])
-- without the invariant, `burst` is anywhere in 0..1000 after the loop
#guard !provenProgram (burst [])
#eval proofReason (burst [])

/-- `count(append(xs, 1))` bound to a count range: a list grows past `MAX_LENGTH` only by
`AllocationFailure` (R-07-COLL-6), so the appended length is in `0..MAX_LENGTH`. -/
def appendCount (hi : Int) : Program where
  fns := [
    { name := "grown", params := [{ name := "xs", ty := .list .integral, isMutable := false }]
      result := some (.range "Count" 0 hi [] [])
      body := [.ret (.prim .count [.prim .append [.var "xs", .val (.int 1)]])] }]
  gateways := []
  main := "grown"

#guard provenProgram (appendCount (MAX_LENGTH : Int))
-- one short of `MAX_LENGTH`: the appended list may hold `MAX_LENGTH` elements
#guard !provenProgram (appendCount ((MAX_LENGTH : Int) - 1))
-- an invariant that does not hold after an iteration is itself unproven
#guard !provenProgram (burst [.prim .le [.var "burst", .val (.int 500)]])

/-- `at(xs, i)`: an index guarded by `1 <= i and i <= count(xs)`. -/
def atFn (guarded : Bool) : Fn :=
  let read := Stmt.ret (.prim .index [.var "xs", .var "i"])
  { name := "at"
    params := [{ name := "xs", ty := .list .integral }, { name := "i", ty := .integral }]
    result := some .integral
    body := if guarded then [
        .cond (.prim .and [.prim .le [.val (.int 1), .var "i"],
                           .prim .le [.var "i", .prim .count [.var "xs"]]])
          [read] [.ret (.val (.int 0))]]
      else [read] }

def indexing (guarded : Bool) : Program := { fns := [atFn guarded], main := "at" }

-- A guard `1 <= i and i <= count(xs)` is kept as a linear fact over `i`, an
-- `Integral` parameter (finding #906: an `Integral` binding is a number, never
-- a float, so its atoms are known numeric); the guarded index proves.
#guard provenProgram (indexing true)
#guard !provenProgram (indexing false)
#eval proofReason (indexing false)

/-- A divisor proven non-zero by `b != 0` (an endpoint of `Natural`). -/
def perFn (guard : Bool) : Fn :=
  let q := Stmt.ret (.prim .quot [.var "a", .var "b"])
  { name := "per"
    params := [{ name := "a", ty := .integral }, { name := "b", ty := .range "Natural" 0 1000 [] [] }]
    result := some .integral
    body := if guard then [.cond (.prim .ne [.var "b", .val (.int 0)]) [q] [.ret (.val (.int 0))]]
            else [q] }

def division (guard : Bool) : Program := { fns := [perFn guard], main := "per" }

#guard provenProgram (division true)
#guard !provenProgram (division false)

/-- A callee's `require` is proven at each call site from the caller's facts. -/
def halving (arg : Int) : Program where
  fns := [
    { name := "half", params := [{ name := "x", ty := small }], result := some small
      require := [.prim .lt [.var "x", .val (.int 60)]]
      body := [.ret (.prim .quot [.var "x", .val (.int 2)])] },
    { name := "main", params := [], result := some small
      body := [.ret (.call "half" [.val (.int arg)])] }]
  main := "main"

#guard provenProgram (halving 30)
#guard !provenProgram (halving 70)

/-- A loan: `inc` requires `c < 100`, so a caller lends only under a guard;
the copy-back is anything in `Small`. -/
def guardedLoans (guard : Bool) : Program where
  fns := [
    { name := "inc", params := [{ name := "c", ty := small, isMutable := true }], result := none
      require := [.prim .lt [.var "c", .val (.int 100)]]
      body := [.assign "c" (.prim .add [.var "c", .val (.int 1)])] },
    { name := "main", params := [], result := some small
      body := [
        .decl "c" small (.val (.int 1)),
        .loanCall "inc" [.loan "c"],
        if guard then .cond (.prim .lt [.var "c", .val (.int 100)]) [.loanCall "inc" [.loan "c"]] []
        else .loanCall "inc" [.loan "c"],
        .ret (.var "c")] }]
  main := "main"

#guard provenProgram (guardedLoans true)
-- after the first loan `c` is only known to be in `Small`
#guard !provenProgram (guardedLoans false)
#eval proofReason (guardedLoans false)

/-! ### Positions (ruling R51): subscripts proven by type -/

def tInts : Ty := .list .integral
def posOf (xs : String) : Ty := .position xs

/-- `total(xs)`: walk the positions of `xs` with `first_position` and
`next`; every `xs[i]` is discharged by `i`'s type. -/
def totalFn : Fn :=
  { name := "total", params := [{ name := "xs", ty := tInts }], result := some .integral
    body := [
      .decl "s" .integral (.val (.int 0)),
      .decl "p" (.opt (posOf "xs")) (.prim .firstPos [.var "xs"]),
      .while (.val (.bool true)) [] [
        .case (.var "p") [
          (.some "i", [
            .assign "s" (.prim .add [.var "s", .prim .index [.var "xs", .var "i"]]),
            .assign "p" (.prim .nextPos [.var "xs", .var "i"])]),
          (.none, [.exit])]],
      .ret (.var "s")] }

def total : Program := { fns := [totalFn], main := "total" }

#guard accepts total && provenProgram total
#guard match (run total [.list [.int 1, .int 2, .int 3]]).outcome with
  | .returned (some (.int 6)) => true | _ => false

/-- Binary search with `midpoint`, `next` and `previous`: returns the
position of `x`, or 0. -/
def searchFn : Fn :=
  { name := "search"
    params := [{ name := "xs", ty := tInts }, { name := "x", ty := .integral }]
    result := some .integral
    body := [
      .case (.prim .firstPos [.var "xs"]) [
        (.none, [.ret (.val (.int 0))]),
        (.some "lo0", [
          .case (.prim .lastPos [.var "xs"]) [
            (.none, [.ret (.val (.int 0))]),
            (.some "hi0", [
              .decl "lo" (posOf "xs") (.var "lo0"),
              .decl "hi" (posOf "xs") (.var "hi0"),
              .while (.prim .le [.var "lo", .var "hi"]) [] [
                .decl "mid" (posOf "xs") (.prim .midpoint [.var "lo", .var "hi"]),
                .cond (.prim .eq [.prim .index [.var "xs", .var "mid"], .var "x"])
                  [.ret (.var "mid")] [],
                .cond (.prim .lt [.prim .index [.var "xs", .var "mid"], .var "x"])
                  [.case (.prim .nextPos [.var "xs", .var "mid"]) [
                    (.some "m", [.assign "lo" (.var "m")]), (.none, [.exit])]]
                  [.case (.prim .prevPos [.var "mid"]) [
                    (.some "m", [.assign "hi" (.var "m")]), (.none, [.exit])]]],
              .ret (.val (.int 0))])]])]] }

def search : Program := { fns := [searchFn], main := "search" }

#guard accepts search && provenProgram search
#guard match (run search [.list ([1, 3, 5, 7, 9].map Val.int), .int 7]).outcome with
  | .returned (some (.int 4)) => true | _ => false
#guard match (run search [.list ([1, 3, 5, 7, 9].map Val.int), .int 4]).outcome with
  | .returned (some (.int 0)) => true | _ => false

/-- `swap(mutable xs, i: Position(xs), j: Position(xs))`: positions as
dependent parameters; element updates keep `i` and `j` alive. -/
def swapFn : Fn :=
  { name := "swap"
    params := [{ name := "xs", ty := tInts, isMutable := true },
               { name := "i", ty := posOf "xs" }, { name := "j", ty := posOf "xs" }]
    result := none
    body := [
      .decl "t" .integral (.prim .index [.var "xs", .var "i"]),
      .assign "xs" (.prim .update [.var "xs", .var "i", .prim .index [.var "xs", .var "j"]]),
      .assign "xs" (.prim .update [.var "xs", .var "j", .var "t"])] }

def swapEnds : Program where
  fns := [swapFn,
    { name := "main", params := [], result := some tInts
      body := [
        .decl "xs" tInts (.val (.list [.int 1, .int 2, .int 3])),
        .case (.prim .firstPos [.var "xs"]) [
          (.none, []),
          (.some "a", [.case (.prim .lastPos [.var "xs"]) [
            (.none, []),
            (.some "b", [.loanCall "swap" [.loan "xs", .value (.var "a"), .value (.var "b")]])]])],
        .ret (.var "xs")] }]
  main := "main"

#guard accepts swapEnds && provenProgram swapEnds
#guard match (run swapEnds).outcome with
  | .returned (some (.list [.int 3, .int 2, .int 1])) => true | _ => false

/-- A position made stale by removing an element is rejected (R51); run
anyway, the subscript would be out of range. -/
def stale (op : Expr) : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [
        .decl "xs" tInts (.val (.list [.int 1, .int 2, .int 3])),
        .case (.prim .lastPos [.var "xs"]) [
          (.none, [.ret (.val (.int 0))]),
          (.some "i", [.assign "xs" op, .ret (.prim .index [.var "xs", .var "i"])])]] }]
  main := "main"

-- removing an element kills `i`
#guard !accepts (stale (.prim .remove [.var "xs", .var "i"]))
#eval reason (stale (.prim .remove [.var "xs", .var "i"]))
#guard match (run (stale (.prim .remove [.var "xs", .var "i"]))).outcome with
  | .panicked (.runtime .indexOutOfRange) => true | _ => false
-- an element update keeps it alive
#guard provenProgram (stale (.prim .update [.var "xs", .var "i", .val (.int 9)]))
-- a position never lives in a list (confinement)
#guard !accepts (mainOnly [.decl "xs" tInts (.val (.list [])),
  .decl "ps" (.list (posOf "xs")) (.val (.list []))])
-- an unguarded integer index into an unknown list stays unproven; a position does not
#guard !provenProgram (indexing false)

/-! ### `case` binders know only what is known of the scrutinee (finding #402) -/

/-- A union value built inside an expression is never range-checked: the
injection passed to `insert` carries 500 under a member typed `Small`.
The binder of a `case` on it must not be assumed in `Small`'s range. -/
def unionInMap : Program where
  fns := [
    { name := "f", params := [{ name := "m", ty := .map .integral (.union "U" [("A", small)]) }]
      result := some small
      body := [.case (.prim .get [.prim .insert [.var "m", .val (.int 1),
          .inject "A" (.val (.int 500))], .val (.int 1)])
        [(.none, [.ret (.val (.int 0))]),
         (.some "u", [.case (.var "u") [(.tag "A" "x", [.ret (.var "x")])]])]] },
    { name := "main", params := [], result := some small
      body := [.ret (.call "f" [.val (.map [])])] }]
  main := "main"

#guard accepts unionInMap && !provenProgram unionInMap
#guard match (run unionInMap).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false

/-! ### Obligations inside contracts and invariants (finding #403) -/

/-- `0 < xs[5] or true` is proven true, but evaluating it subscripts first. -/
def subscriptOrTrue : Expr :=
  .prim .or [.prim .lt [.val (.int 0), .prim .index [.var "xs", .val (.int 5)]], .val (.bool true)]

def invariantIndex : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.decl "xs" (.list .integral) (.val (.list [])),
               .while (.val (.bool false)) [subscriptOrTrue] [],
               .ret (.val (.int 0))] }]
  main := "main"

def requireIndex : Program where
  fns := [
    { name := "f", params := [{ name := "xs", ty := .list .integral }], result := some .integral
      require := [subscriptOrTrue]
      body := [.ret (.val (.int 0))] },
    { name := "main", params := [], result := some .integral
      body := [.ret (.call "f" [.val (.list [])])] }]
  main := "main"

#guard accepts invariantIndex && !provenProgram invariantIndex
#guard accepts requireIndex && !provenProgram requireIndex
#guard match (run invariantIndex).outcome with
  | .panicked (.runtime .indexOutOfRange) => true | _ => false

/-! ### Map keys are checked at binding (finding #404) -/

/-- Inserting key 500 into a `Map(Small, Integral)` and binding the result
checks the key against `Small`. -/
def mapKey : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.decl "m" (.map small .integral) (.val (.map [])),
               .assign "m" (.prim .insert [.var "m", .val (.int 500), .val (.int 1)]),
               .ret (.val (.int 0))] }]
  main := "main"

#guard accepts mapKey && !provenProgram mapKey
#guard match (run mapKey).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false
-- a key in range is proven
#guard provenProgram { mapKey with fns := mapKey.fns.map fun f =>
  { f with body := [.decl "m" (.map small .integral) (.val (.map [])),
    .assign "m" (.prim .insert [.var "m", .val (.int 50), .val (.int 1)]),
    .ret (.val (.int 0))] } }

/-! ### `x?` is a fact (R-08-CHECK-1, R-08-CHECK-3)

`x?` is the core's `x <> NONE`. On the path where it holds, the proof layer knows `x` present
(`AVal.present`, `refineNone`), so a callee's `require x?` is proven there; where `x == NONE`
holds, a present `x` is an infeasible path. A literal `some` is present. -/

def optSmall : Ty := .opt small

def needSome (body : List Stmt) : Program where
  fns := [
    { name := "need", params := [{ name := "x", ty := optSmall }], result := none
      require := [.prim .ne [.var "x", .val .none]], body := [] },
    { name := "main", params := [{ name := "x", ty := optSmall }], result := none, body := body }]
  main := "main"

-- guarded by `x?`: the callee's `require x?` is proven
#guard provenProgram (needSome [.cond (.prim .ne [.var "x", .val .none]) [.loanCall "need" [.value (.var "x")]] []])
-- the guard written `NONE <> x`, and as the else branch of `x == NONE`
#guard provenProgram (needSome [.cond (.prim .ne [.val .none, .var "x"]) [.loanCall "need" [.value (.var "x")]] []])
#guard provenProgram (needSome [.cond (.prim .eq [.var "x", .val .none]) [] [.loanCall "need" [.value (.var "x")]]])
-- unguarded, or on the `NONE` path: not proven
#guard !provenProgram (needSome [.loanCall "need" [.value (.var "x")]])
#guard !provenProgram (needSome [.cond (.prim .eq [.var "x", .val .none]) [.loanCall "need" [.value (.var "x")]] []])
-- a literal `some` is present
#guard provenProgram (needSome [.decl "y" optSmall (.val (.some (.int 3))), .loanCall "need" [.value (.var "y")]])

/-! ### `ensure` sees stale positions of changed lists (finding #405) -/

/-- `shrink(mutable xs, i: Position(xs))` empties `xs`; its `ensure` reads
`xs[i]`, which is out of range at return. -/
def ensureStale : Program where
  fns := [
    { name := "shrink"
      params := [{ name := "xs", ty := tInts, isMutable := true }, { name := "i", ty := posOf "xs" }]
      result := none
      ensure := [.prim .or [.prim .le [.prim .index [.var "xs", .var "i"], .val (.int 0)], .val (.bool true)]]
      body := [.assign "xs" (.val (.list []))] },
    { name := "main", params := [], result := some .integral
      body := [
        .decl "xs" tInts (.val (.list [.int 1, .int 2, .int 3])),
        .case (.prim .firstPos [.var "xs"]) [
          (.none, []),
          (.some "a", [.loanCall "shrink" [.loan "xs", .value (.var "a")]])],
        .ret (.val (.int 0))] }]
  main := "main"

#guard !accepts ensureStale
#guard match (run ensureStale).outcome with
  | .panicked (.runtime .indexOutOfRange) => true | _ => false
-- an element update keeps the length, so the position stays live
#guard accepts { ensureStale with fns := ensureStale.fns.map fun f =>
  if f.name == "shrink" then
    { f with body := [.assign "xs" (.prim .update [.var "xs", .var "i", .val (.int 0)])] }
  else f }

/-! ### A parameter may not be named like another's entry value (finding #406) -/

/-- Parameters `a` and `a'old`: `bindParams` would declare `a'old` twice. -/
def oldClash : Program where
  fns := [
    { name := "f", params := [{ name := "a", ty := .integral }, { name := "a'old", ty := .integral }]
      result := some .integral
      body := [.ret (.val (.int 0))] },
    { name := "main", params := [], result := some .integral
      body := [.ret (.call "f" [.val (.int 1), .val (.int 2)])] }]
  main := "main"

#guard !accepts oldClash
#guard match (run oldClash).outcome with
  | .stuck _ => true | _ => false

/-! ### Loop heads see stale positions of resized lists (finding #407) -/

/-- The invariant reads `xs[p]`; the body empties `xs`, so at the second head
`p` is stale. -/
def loopStale : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [
        .decl "xs" tInts (.val (.list [.int 1, .int 2, .int 3])),
        .decl "i" .integral (.val (.int 0)),
        .case (.prim .firstPos [.var "xs"]) [
          (.none, []),
          (.some "p", [
            .while (.prim .lt [.var "i", .val (.int 2)])
              [.prim .or [.prim .le [.prim .index [.var "xs", .var "p"], .val (.int 0)], .val (.bool true)]] [
              .assign "xs" (.val (.list [])),
              .assign "i" (.prim .add [.var "i", .val (.int 1)])]])],
        .ret (.val (.int 0))] }]
  main := "main"

#guard !accepts loopStale
#guard match (run loopStale).outcome with
  | .panicked (.runtime .indexOutOfRange) => true | _ => false

/-! ### T1 and T2 gaps found while planning their proofs (findings #409–#414)

Each program was accepted before its fix and then got stuck (T1) or left a handle live (T2). -/

/-- Two enumerations named `E` with different literal lists (finding #409). -/
def enumLits : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [.decl "y" (.enum "E" ["a", "b"]) (.val (.lit "E" 1)),
               .decl "x" (.enum "E" ["a"]) (.var "y")] }]
  main := "main"

#guard !accepts enumLits
#guard match (run enumLits).outcome with
  | .stuck _ => true | _ => false

/-- An `others` binder holds the payload `5`, not a record (finding #410). -/
def othersBinder : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [.try [.panic (.val (.int 5))]
        [(.others, "e", [.decl "y" (.record "" []) (.var "e")])]] }]
  main := "main"

#guard !accepts othersBinder
#guard match (run othersBinder).outcome with
  | .stuck _ => true | _ => false

/-- A catalogue-group binder has a known value and stays readable. -/
def groupBinder : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [.try [.decl "s" stringTy (.prim .concat [.val (.str "a"), .val (.str "b")])]
        [(.group .allocationFailure, "e",
          [.decl "y" (.record "AllocationFailure" []) (.var "e")])]] }]
  main := "main"

#guard accepts groupBinder

/-- A local named `result` (finding #411). -/
def resultLocal : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.decl "result" .integral (.val (.int 1)), .ret (.var "result")] }]
  main := "main"

#guard !accepts resultLocal
#guard match (run resultLocal).outcome with
  | .stuck _ => true | _ => false

/-- A `mutable` parameter lent across a caught panic is dead at the end (finding #412). -/
def deadMutable : Program where
  fns := [
    { name := "boom", params := [{ name := "c", ty := .integral, isMutable := true }], result := none
      body := [.panic (.record "Oops" [])] },
    { name := "f", params := [{ name := "c", ty := .integral, isMutable := true }], result := none
      body := [.try [.loanCall "boom" [.loan "c"]] [(.others, "e", [])]] },
    { name := "main", params := [], result := none
      body := [.decl "x" .integral (.val (.int 1)), .loanCall "f" [.loan "x"]] }]
  main := "main"

#guard !accepts deadMutable
#guard match (run deadMutable).outcome with
  | .stuck _ => true | _ => false

def gwOpenFile : Gateway := { name := "open", params := [], result := .handle "File" }

def openFile (es : List Expr) : Fn :=
  Fn.mk "opener" [] (some (.handle "File")) [] es
    [.with "f" (.handle "File") (.gateway "open" []) [.move "r" "f", .ret (.var "r")]] none false false none

def alwaysNew : Oracle := fun _ _ _ => .newHandle

/-- A failing `ensure` while the returned handle is in transit (finding #413). -/
def ensureLeak : Program where
  fns := [openFile [.val (.bool false)],
    { name := "main", params := [], result := none
      body := [.with "h" (.handle "File") (.call "opener" []) []] }]
  gateways := [gwOpenFile]
  main := "main"

#guard !accepts ensureLeak
#guard !(run ensureLeak [] alwaysNew).allReleased

/-- A statement call drops the handle it is given (finding #414). -/
def dropHandle : Program where
  fns := [openFile [],
    { name := "main", params := [], result := none
      body := [.loanCall "opener" []] }]
  gateways := [gwOpenFile]
  main := "main"

#guard !accepts dropHandle
#guard !(run dropHandle [] alwaysNew).allReleased

/-! ### `Releasable` composites (finding #447): records and lists of handles

A translated `Releasable` class is a record; `with` owns it, a construction in its initialiser
moves the owners it names (R-15-WITH-3, R-15-WITH-4), a field or element is borrowed in argument
position, and leaving the `with` releases every handle inside, in field and element order
(R-15-WITH-8, R-15-WITH-12). -/

def pairTy : Ty := .record "Pair" [("a", file), ("b", file), ("n", small)]

/-- Two files moved into a `Pair`; both written through their fields; released on exit. -/
def withPair : Program where
  fns := [
    { name := "main", params := [], result := some .boolean
      body := [
        .with "f" file (.gateway "open" []) [
          .with "g" file (.gateway "open" []) [
            .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 7))]) [
              .decl "x" .boolean (.gateway "write" [.field (.var "p") "a"]),
              .decl "y" .boolean (.gateway "write" [.field (.var "p") "b"]),
              .decl "k" small (.field (.var "p") "n"),
              .ret (.prim .and [.var "x", .var "y"])]]]] }]
  gateways := files
  main := "main"

#guard accepts withPair
#guard (run withPair (oracle := fileOracle)).allReleased
#guard match (run withPair (oracle := fileOracle)).outcome with
  | .returned (some (.bool true)) => true | _ => false
-- both handles released exactly once, by the `Pair`'s owner, in field order (0 then 1)
#guard match (run withPair (oracle := fileOracle)).final.released with
  | [1, 0] => true | _ => false

/-- A moved owner is dead: using it after the construction is rejected (and stuck). -/
def useMoved : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [
        .with "f" file (.gateway "open" []) [
          .with "g" file (.gateway "open" []) [
            .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 7))]) [
              .decl "x" .boolean (.gateway "write" [.var "f"])]]]] }]
  gateways := files
  main := "main"

#guard !accepts useMoved
#guard !(run useMoved (oracle := fileOracle)).notStuck

-- moving one owner twice into a record would make two owners of one handle
#guard !accepts (mainOnly [
  .with "f" file (.gateway "open" []) [
    .with "p" (.record "Two" [("a", file), ("b", file)]) (.record "Two" [("a", .var "f"), ("b", .var "f")]) []]])
-- a field holding a handle is only borrowed, never copied out of its owner
#guard !accepts (mainOnly [
  .with "f" file (.gateway "open" []) [
    .with "g" file (.gateway "open" []) [
      .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 7))]) [
        .with "h" file (.field (.var "p") "a") []]]]])

/-- A factory moves a handle into a result variant and transfers that result to its caller. -/
def owningResult : Program where
  fns := [
    { name := "make", params := [], result := some resultType
      body := [.with "handle" file (.gateway "open" []) [
        .with "wrapped" resultType (.inject "Ok" (.var "handle")) [
          .move "answer" "wrapped", .ret (.var "answer")]]] },
    { name := "main", params := [], result := none
      body := [.with "wrapped" resultType (.call "make" []) []] }]
  gateways := files
  main := "main"
where
  resultType := Ty.union "FileResult" [("Ok", file), ("Err", .boolean)]

#guard accepts owningResult
#guard provenProgram owningResult
#guard (run owningResult (oracle := fileOracle)).allReleased
#guard (run owningResult (oracle := fileOracle)).final.released == [0]

-- The payload still belongs to its caller when it was only borrowed.
def borrowPayload : Fn where
  name := "bad"
  params := [{ name := "borrowed", ty := file }]
  result := none
  body := [
    .with "wrapped" (.union "FileResult" [("Ok", file), ("Err", .boolean)])
      (.inject "Ok" (.var "borrowed")) []]

#guard !accepts { owningResult with fns := owningResult.fns ++ [borrowPayload] }

-- Moving into the variant invalidates its original owner in the inner scope.
#guard !accepts (mainOnly [
  .with "handle" file (.gateway "open" []) [
    .with "wrapped" (.union "FileResult" [("Ok", file), ("Err", .boolean)])
      (.inject "Ok" (.var "handle")) [.release "handle"]]])

/-- A consuming match owns the success payload and leaves its wrapper dead. -/
def withMatchResult (success failure : List Stmt) : Program :=
  mainOnly [
    .with "handle" file (.gateway "open" []) [
      .with "wrapper" (.union "FileResult" [("Ok", .record "Ok" [("value", file)]),
          ("Err", .record "Err" [("error", .boolean)])])
        (.inject "Ok" (.record "Ok" [("value", .var "handle")])) [
          .withMatch "wrapper" "payload" success (some "problem") failure]]]

#guard accepts (withMatchResult [.release "payload"] [])
#guard provenProgram (withMatchResult [.release "payload"] [])
#guard (run (withMatchResult [.release "payload"] []) (oracle := fileOracle)).final.released == [0]
#guard !accepts (withMatchResult [.release "wrapper"] [])
#guard !accepts (withMatchResult [] [.release "payload"])

def filesTy : Ty := .list file

/-- A list of files built by moving each handle in (R-15-WITH-10); an element is borrowed by
`write`; the list's owner releases every element, in element order. -/
def withList : Program where
  fns := [
    { name := "main", params := [], result := some .boolean
      body := [
        .with "f" file (.gateway "open" []) [
          .with "g" file (.gateway "open" []) [
            .with "l0" filesTy (.val (.list [])) [
              .with "l1" filesTy (.prim .append [.var "l0", .var "f"]) [
                .with "l2" filesTy (.prim .append [.var "l1", .var "g"]) [
                  .ret (.gateway "write" [.prim .index [.var "l2", .val (.int 2)]])]]]]]] }]
  gateways := files
  main := "main"

#guard accepts withList

/-- An iterator over a list of files, built in argument position: it borrows the list's
elements (R-10-LOOP-4, R-15-WITH-17), so a borrowed parameter may take it. -/
def withListIter (arg : Expr) : Program :=
  { withList with fns := [
      { name := "peek", params := [{ name := "it", ty := .iter file }], result := some .boolean
        body := [.ret (.val (.bool true))] },
      { name := "main", params := [], result := some .boolean
        body := [
          .with "f" file (.gateway "open" []) [
            .with "l0" filesTy (.val (.list [])) [
              .with "l1" filesTy (.prim .append [.var "l0", .var "f"]) [
                .ret (.call "peek" [arg])]]]] }] }

#guard accepts (withListIter (.prim .iterOf [.var "l1"]))
#guard accepts (withListIter (.prim .iterAdvance [.prim .iterOf [.var "l1"]]))
#guard (run (withListIter (.prim .iterOf [.var "l1"])) (oracle := fileOracle)).allReleased
-- an iterator over handles is not owned by `with` (it would be a second owner)
#guard !accepts (mainOnly [
  .with "f" file (.gateway "open" []) [
    .with "l0" filesTy (.val (.list [])) [
      .with "l1" filesTy (.prim .append [.var "l0", .var "f"]) [
        .with "it" (.iter file) (.prim .iterOf [.var "l1"]) []]]]])

/-- Iterating a `Releasable` list (#520; R-10-LOOP-4, R-15-WITH-10, R-15-WITH-17): the hidden
iterator `it` over the owner `l1` is a borrower of `l1` (`declBorrow`); `tail` runs in its scope. -/
def iterBorrow (tail : List Stmt) : Program :=
  { withList with fns := [
      { name := "peek", params := [{ name := "it", ty := .iter file }], result := some .boolean
        body := [.ret (.val (.bool true))] },
      { name := "use", params := [{ name := "g", ty := file }], result := some .boolean
        body := [.ret (.val (.bool true))] },
      { name := "main", params := [], result := some .boolean
        body := [
          .with "f" file (.gateway "open" []) [
            .with "l0" filesTy (.val (.list [])) [
              .with "l1" filesTy (.prim .append [.var "l0", .var "f"])
                (.decl "it" (.iter file) (.prim .iterOf [.var "l1"]) :: tail)]]] }] }

def peekIt : Stmt := .ret (.call "peek" [.var "it"])
def advanceIt : Stmt := .assign "it" (.prim .iterAdvance [.var "it"])

-- declared, lent to a borrowed parameter, advanced: the lender keeps ownership and releases at its
-- `with` exit, once
#guard accepts (iterBorrow [peekIt])
#guard accepts (iterBorrow [advanceIt, advanceIt, peekIt])
#guard (run (iterBorrow [advanceIt, peekIt]) (oracle := fileOracle)).allReleased
#guard match (run (iterBorrow [advanceIt, peekIt]) (oracle := fileOracle)).final.released with
  | [0] => true | _ => false
-- R-15-WITH-17: while `it` borrows its elements, `l1` is neither released nor moved
#guard !accepts (iterBorrow [.release "l1", .ret (.val (.bool true))])
#guard !accepts (iterBorrow [.with "l2" filesTy (.var "l1") [], .ret (.val (.bool true))])
#guard accepts (mainOnly (result := some .boolean) [
  .with "f" file (.gateway "open" []) [
    .with "l0" filesTy (.val (.list [])) [
      .with "l1" filesTy (.prim .append [.var "l0", .var "f"]) [
        .with "l2" filesTy (.var "l1") [], .ret (.val (.bool true))]]]])
-- a borrower is only advanced: no other value is assigned to it
#guard !accepts (iterBorrow [.assign "it" (.prim .iterOf [.var "l1"]), peekIt])
-- a borrower is no value: it is not copied into a plain binding, nor read outside an argument
#guard !accepts (iterBorrow [.decl "j" (.iter file) (.var "it"), peekIt])
#guard !accepts (iterBorrow [.ret (.prim .eq [.var "it", .var "it"])])
-- a borrowed parameter lends its elements too
#guard accepts { withList with fns := [
    { name := "peek", params := [{ name := "it", ty := .iter file }], result := some .boolean
      body := [.ret (.val (.bool true))] },
    { name := "scan", params := [{ name := "xs", ty := filesTy }], result := some .boolean
      body := [.decl "it" (.iter file) (.prim .iterOf [.var "xs"]), advanceIt, peekIt] },
    { name := "main", params := [], result := some .boolean
      body := [
        .with "f" file (.gateway "open" []) [
          .with "l0" filesTy (.val (.list [])) [
            .with "l1" filesTy (.prim .append [.var "l0", .var "f"]) [
              .ret (.call "scan" [.var "l1"])]]]] }] }

/-- `case iterNext(it)` over the borrower `it` (#520; R-10-LOOP-4, R-15-WITH-17): the element
binder `g` is a borrower of `l1` (`caseBorrow`), lent to borrowed parameters in its arm. -/
def caseNext (arm : List Stmt) : Stmt :=
  .case (.prim .iterNext [.var "it"]) [(.none, [.ret (.val (.bool false))]), (.some "g", arm)]

def useG : Stmt := .ret (.call "use" [.var "g"])

#guard accepts (iterBorrow [caseNext [useG]])
#guard accepts (iterBorrow [advanceIt, caseNext [advanceIt, useG]])
#guard (run (iterBorrow [caseNext [useG]]) (oracle := fileOracle)).allReleased
#guard match (run (iterBorrow [caseNext [useG]]) (oracle := fileOracle)).final.released with
  | [0] => true | _ => false
#guard match (run (iterBorrow [caseNext [useG]]) (oracle := fileOracle)).outcome with
  | .returned (some (.bool true)) => true | _ => false
-- the element is borrowed: it is not released, moved or copied, and its lender is not released
-- while it borrows (R-15-WITH-17)
#guard !accepts (iterBorrow [caseNext [.release "g", .ret (.val (.bool true))]])
#guard !accepts (iterBorrow [caseNext [.with "h" file (.var "g") [], .ret (.val (.bool true))]])
#guard !accepts (iterBorrow [caseNext [.decl "h" file (.var "g"), useG]])
#guard !accepts (iterBorrow [caseNext [.release "l1", .ret (.val (.bool true))]])
#guard !accepts (iterBorrow [caseNext [.ret (.prim .eq [.var "g", .var "g"])]])
-- the next element of an iterator that is not a borrower variable still carries no handle
#guard !accepts (iterBorrow [.case (.prim .iterNext [.prim .iterOf [.var "l1"]])
  [(.none, [.ret (.val (.bool false))]), (.some "g", [useG])]])

/-- The `for` loop over a `Releasable` list as the translation emits it (R-10-LOOP-4,
R-15-WITH-17): `case iterNext(it)` binds the element as a borrower, then the borrower iterator is
advanced in place. -/
def forBorrow (arm : List Stmt) : Stmt :=
  .while (.val (.bool true)) [] [
    .case (.prim .iterNext [.var "it"]) [(.none, [.exit]), (.some "g", arm)],
    advanceIt]

#guard accepts (iterBorrow [forBorrow [.cond (.call "use" [.var "g"]) [] []], .ret (.val (.bool true))])
#guard (run (iterBorrow [forBorrow [.cond (.call "use" [.var "g"]) [] []], .ret (.val (.bool true))])
  (oracle := fileOracle)).allReleased
-- T5 and T7 cover the borrowing loop: it is clean (`Deloan.cleanB`, so `Deloan.t5` applies), its
-- rewrite runs to the same outcome and releases the same handles, and it is proven (`t7` applies)
def forBorrowProg : Program :=
  iterBorrow [forBorrow [.cond (.call "use" [.var "g"]) [] []], .ret (.val (.bool true))]
#guard Deloan.cleanB forBorrowProg && Deloan.cleanB (iterBorrow [caseNext [useG]])
#guard match (run (Deloan.deloan forBorrowProg) (oracle := fileOracle) (fuel := 1000)).outcome,
    (run forBorrowProg (oracle := fileOracle)).outcome with
  | .returned (some (.bool true)), .returned (some (.bool true)) => true | _, _ => false
#guard (run (Deloan.deloan forBorrowProg) (oracle := fileOracle) (fuel := 1000)).final.released ==
  (run forBorrowProg (oracle := fileOracle)).final.released
#guard (run (Deloan.deloan (iterBorrow [caseNext [useG]])) (oracle := fileOracle) (fuel := 1000)).allReleased
#guard provenProgram forBorrowProg && provenProgram (iterBorrow [advanceIt, caseNext [advanceIt, useG]])
-- the element exists only as a `case` binder: `iterNext(it)` of a borrower is not bound by a
-- declaration, a `with` or an assignment, nor lent `mutable` (the general loop's `next'N`)
#guard !accepts (iterBorrow [.decl "o" (.opt file) (.prim .iterNext [.var "it"]),
  .ret (.val (.bool true))])
#guard !accepts (iterBorrow [.with "o" (.opt file) (.prim .iterNext [.var "it"]) [],
  .ret (.val (.bool true))])
#guard !accepts { iterBorrow [.loanCall "nx" [.loan "it"], .ret (.val (.bool true))] with
  fns := { name := "nx", params := [{ name := "it", ty := .iter file, isMutable := true }], result := none
           body := [advanceIt] } :: (iterBorrow []).fns }

#guard (run withList (oracle := fileOracle)).allReleased
#guard match (run withList (oracle := fileOracle)).final.released with
  | [1, 0] => true | _ => false

/-! Handle maps and sets (plan D-B2, D-B3). A set of handles is rejected (R-07-COLL-4 orders a
set's elements; a handle has no order): no `insert` of a handle into a set is a core form. A
handle-valued map is not yet a core form: `insert` over a present key must release the old
value (operator decision D-B2), which the core's pure `insert` cannot. Both are rejected. -/
#guard !accepts (mainOnly [
  .with "f" file (.gateway "open" []) [
    .with "s0" (.set file) (.val (.set [])) [
      .with "s1" (.set file) (.prim .insert [.var "s0", .var "f"]) []]]])
#guard !accepts (mainOnly [
  .with "f" file (.gateway "open" []) [
    .with "m0" (.map small file) (.val (.map [])) [
      .with "m1" (.map small file) (.prim .insert [.var "m0", .val (.int 1), .var "f"]) []]]])

/-! `mapRelease m k` (D-B2, #713): an owner of a handle map removes the entry at `k` and releases
its value; an absent key is a no-op. Accepted on a live owner nobody borrows from; rejected on a
non-owner, a non-map, after the owner is released, and while an iteration borrows from it. -/
def mapRel (body : List Stmt) : Program :=
  mainOnly [.with "m" (.map small file) (.val (.map [])) body]
#guard accepts (mapRel [.mapRelease "m" (.val (.int 1))])
#guard provenProgram (mapRel [.mapRelease "m" (.val (.int 1)), .mapRelease "m" (.val (.int 2))])
#guard (run (mapRel [.mapRelease "m" (.val (.int 1))]) (oracle := fileOracle)).notStuck
#guard !accepts (mapRel [.release "m", .mapRelease "m" (.val (.int 1))])
#guard !accepts (mainOnly [.decl "m" (.map small .integral) (.val (.map [])), .mapRelease "m" (.val (.int 1))])
#guard !accepts (mainOnly [.with "f" file (.gateway "open" []) [.mapRelease "f" (.val (.int 1))]])
-- a key of the wrong type
#guard !accepts (mapRel [.mapRelease "m" (.val (.bool true))])

/-! `mapTake x m k body` (`with x: @V = take(mutable m, k)`, R-17-MAP-10, R-15-WITH-30): the entry
at `k` leaves `m` and `x : @V` owns its value for the body, released on exit as a `with` binding; an
absent key leaves `m` unchanged, `x` is `NONE` and nothing is released. Rejected on a non-owner, a
map whose values carry no handle, after the owner is released, with a name in scope, and with a key
of the wrong type. -/
#guard accepts (mapRel [.mapTake "t" "m" (.val (.int 1)) []])
#guard provenProgram (mapRel [.mapTake "t" "m" (.val (.int 1)) [.mapRelease "m" (.val (.int 2))]])
-- an absent key: `t` is `NONE`, nothing is released
#guard (run (mapRel [.mapTake "t" "m" (.val (.int 1)) []]) (oracle := fileOracle)).final.released == []
-- a present key: the taken handle is released at the scope's exit, before the map's own exit
-- (run only: an accepted program has no way to put a handle into a map yet, so the map is filled by
-- a pure `insert` of an opened file, whose own `with` then stops at releasing it a second time)
#guard (run (mainOnly [.with "f" file (.gateway "open" []) [
    .with "m" (.map small file) (.prim .insert [.val (.map []), .val (.int 1), .var "f"])
      [.mapTake "t" "m" (.val (.int 1)) []]]]) (oracle := fileOracle)).final.released == [0]
#guard !accepts (mapRel [.release "m", .mapTake "t" "m" (.val (.int 1)) []])
#guard !accepts (mainOnly [.decl "m" (.map small .integral) (.val (.map [])),
  .mapTake "t" "m" (.val (.int 1)) []])
#guard !accepts (mainOnly [.with "f" file (.gateway "open" []) [.mapTake "t" "f" (.val (.int 1)) []]])
#guard !accepts (mapRel [.mapTake "m" "m" (.val (.int 1)) []])
#guard !accepts (mapRel [.mapTake "t" "m" (.val (.bool true)) []])

/-! `mapPut m k x` (`put(m, k, x)` of a `Releasable` value, R-15-WITH-10, R-17-MAP-2): the key is
bound to the key type as any binding is, then `x` gives its value up to `m`; a value already at `k`
is released once, after the new entry is in place. `f` (handle 0) goes in over an absent key, `g`
(handle 1) replaces it and handle 0 is released then; neither `with` releases its moved owner, and
the map's exit releases handle 1. Rejected: `x` used after the put, `x` not an owner, a value of
another type, `m` not an owner, `m` released, a key of the wrong type, `x` the map itself. An
out-of-range key raises `RangeOverflow` before anything moves (run), and is not proven. -/
def mapPutProg : Program :=
  mainOnly [.with "m" (.map small file) (.val (.map [])) [
    .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.int 1)) "f"],
    .with "g" file (.gateway "open" []) [.mapPut "m" (.val (.int 1)) "g"]]]
#guard (run mapPutProg (oracle := fileOracle)).notStuck
#guard (run mapPutProg (oracle := fileOracle)).final.released == [1, 0]
#guard accepts mapPutProg
#guard provenProgram mapPutProg
#guard !accepts (mainOnly [.with "m" (.map small file) (.val (.map [])) [
  .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.int 1)) "f", .release "f"]]])
#guard !accepts (mainOnly [.with "m" (.map small file) (.val (.map [])) [
  .decl "f" .integral (.val (.int 1)), .mapPut "m" (.val (.int 1)) "f"]])
#guard !accepts (mainOnly [.with "m" (.map small file) (.val (.map [])) [.mapPut "m" (.val (.int 1)) "m"]])
#guard !accepts (mainOnly [.with "m" (.map small file) (.val (.map [])) [
  .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.bool true)) "f"]]])
#guard !accepts (mainOnly [.with "m" (.map small file) (.val (.map [])) [.release "m",
  .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.int 1)) "f"]]])
#guard !accepts (mainOnly [.with "g" file (.gateway "open" []) [
  .with "f" file (.gateway "open" []) [.mapPut "g" (.val (.int 1)) "f"]]])
def mapPutOver : Program :=
  mainOnly [.with "m" (.map small file) (.val (.map [])) [
    .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.int 1000)) "f"]]]
#guard accepts mapPutOver
#guard !provenProgram mapPutOver
-- the panic leaves `f` its owner, which releases it
#guard (run mapPutOver (oracle := fileOracle)).final.released == [0]

/-! `a = merge(a, b, resolve = f)` of maps of `Releasable` values (`mapMerge`, R-17-MAP-4): `b`'s
entries merge into `a` in ascending key order. `f` (handle 0) is `a`'s value at key 1; `g` (handle 1)
and `h` (handle 2) are `b`'s at keys 1 and 2. Key 1 is shared: the resolver `pick` returns a freshly
opened file (handle 3), `a` takes it, then `a`'s old value (0) and `b`'s (1) are released, in that
order. Key 2 is only in `b`: its value (2) moves into `a`. `b` is consumed; `a`'s exit releases its
values in key order (3, then 2), so `released` (latest first) is `[2, 3, 1, 0]`. Rejected: `b` used
after the merge, `a` merged with itself, `b` not an owner, a resolver that does not exist, takes two
parameters, takes a `mutable` one, or returns another type. The resolver's result is freshly owned:
a resolver returning one of its borrowed values is rejected by the function check itself. -/
def pickFn (params : List Param := [{ name := "k", ty := small }, { name := "x", ty := file },
    { name := "y", ty := file }]) (result : Ty := file) : Fn :=
  { name := "pick", params := params, result := some result
    body := [.with "f" file (.gateway "open" []) [.move "r" "f", .ret (.var "r")]] }
def mapMergeBody (rest : List Stmt) : List Stmt :=
  [.with "a" (.map small file) (.val (.map [])) [
    .with "b" (.map small file) (.val (.map [])) ([
      .with "f" file (.gateway "open" []) [.mapPut "a" (.val (.int 1)) "f"],
      .with "g" file (.gateway "open" []) [.mapPut "b" (.val (.int 1)) "g"],
      .with "h" file (.gateway "open" []) [.mapPut "b" (.val (.int 2)) "h"]] ++ rest)]]
def mapMergeProg (rest : List Stmt := [.mapMerge "a" "b" "pick"]) (fn : Fn := pickFn) : Program :=
  { mainOnly (mapMergeBody rest) with fns := fn :: (mainOnly (mapMergeBody rest)).fns }
#guard (run mapMergeProg (oracle := fileOracle)).notStuck
#guard (run mapMergeProg (oracle := fileOracle)).final.released == [2, 3, 1, 0]
#guard (run mapMergeProg (oracle := fileOracle)).allReleased
#guard accepts mapMergeProg
-- proven: the resolver is called for every argument of its parameter types, so its `require` must
-- hold for all of them (an unprovable one leaves the merge unproven)
#guard provenProgram mapMergeProg
#guard accepts (mapMergeProg (fn := { pickFn with require := [.prim .lt [.var "k", .val (.int 1)]] }))
#guard !provenProgram (mapMergeProg (fn := { pickFn with require := [.prim .lt [.var "k", .val (.int 1)]] }))
#guard !accepts (mapMergeProg [.mapMerge "a" "b" "pick", .mapRelease "b" (.val (.int 1))])
#guard !accepts (mapMergeProg [.mapMerge "a" "a" "pick"])
#guard !accepts (mapMergeProg [.mapMerge "a" "f" "pick"])
#guard !accepts (mapMergeProg [.mapMerge "a" "b" "nope"])
#guard !accepts (mapMergeProg (fn := pickFn [{ name := "k", ty := small }, { name := "x", ty := file }]))
#guard !accepts (mapMergeProg (fn := pickFn [{ name := "k", ty := small }, { name := "x", ty := file },
  { name := "y", ty := file, isMutable := true }]))
#guard !accepts (mapMergeProg (fn := pickFn (result := small)))
-- a resolver returning a borrowed input is rejected by the function check
#guard !accepts (mapMergeProg (fn := { pickFn with body := [.ret (.var "x")] }))

/-! `clear(mutable m)` on a handle-valued map (R-15-WITH-8, finding #680) is the core form
`clearThen` (Gen.lean): `release m` releases every value in ascending key order, and the emptied map
is a fresh `with` owner for the rest of the block. `f` (handle 0) goes in at key 2 and `g` (handle 1)
at key 1; the clear releases handle 1, then handle 0 (`released` lists the latest first); `h`
(handle 2) goes into the emptied map, whose exit releases it. Rejected: the old owner used after the
clear, a second clear of it, and the form on a map binding that is not a `with` owner. -/
def mapClearProg (rest : List Stmt) : Program :=
  mainOnly [.with "m" (.map small file) (.val (.map [])) [
    .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.int 2)) "f",
      .with "g" file (.gateway "open" []) ([.mapPut "m" (.val (.int 1)) "g"] ++
        Gen.clearThen "m" "m2" small file rest)]]]
def mapClearRest : List Stmt := [.with "h" file (.gateway "open" []) [.mapPut "m2" (.val (.int 1)) "h"]]
#guard (run (mapClearProg mapClearRest) (oracle := fileOracle)).notStuck
#guard (run (mapClearProg mapClearRest) (oracle := fileOracle)).final.released == [2, 0, 1]
#guard (run (mapClearProg []) (oracle := fileOracle)).final.released == [0, 1]
#guard accepts (mapClearProg mapClearRest)
#guard provenProgram (mapClearProg mapClearRest)
#guard provenProgram (mapClearProg [])
#guard Gen.hasClear (flattenBlock (mapClearProg []).fns.head!.body)
#guard !accepts (mapClearProg [.mapRelease "m" (.val (.int 1))])
#guard !accepts (mapClearProg (Gen.clearThen "m" "m3" small file []))
#guard !accepts (mainOnly (Gen.clearThen "m" "m2" small .integral [] |>.cons
  (.decl "m" (.map small .integral) (.val (.map [])))))

/-! `mapClear m` (`m = clear(m)`, R-15-WITH-28, #811): the map owner keeps its binding, now empty, so a
lent parameter hands it back and the owner goes on. The values are released in ascending key order. -/

def clearLentProg (callee : List Stmt := [.mapClear "mm"]) : Program :=
  { fns := [{ name := "empty", params := [{ name := "mm", ty := .map small file, isMutable := true }],
                result := none, body := callee },
      { name := "main", params := [], result := none
        body := [.with "m" (.map small file) (.val (.map [])) [
          .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.int 2)) "f"],
          .with "g" file (.gateway "open" []) [.mapPut "m" (.val (.int 1)) "g"],
          .loanCall "empty" [.loan "m"],
          .with "h" file (.gateway "open" []) [.mapPut "m" (.val (.int 1)) "h"]]] }]
    gateways := files, main := "main" }
#guard accepts (clearLentProg)
#guard (run (clearLentProg) (oracle := fileOracle)).notStuck
-- handle 0 (key 2) and handle 1 (key 1) are released by the clear, in ascending key order, then
-- handle 2 by the owner's exit; nothing is leaked
#guard (run (clearLentProg) (oracle := fileOracle)).final.released == [2, 0, 1]
#guard (run (clearLentProg) (oracle := fileOracle)).allReleased
#guard provenProgram (clearLentProg)
#guard Deloan.cleanB (clearLentProg)
-- a clear of a map nobody owns is rejected
#guard !accepts (mainOnly [.decl "m" (.map small file) (.val (.map [])), .mapClear "m"])
-- as is a clear of a map owner some iteration borrows from, or of a non-map
#guard !accepts (mainOnly [.with "f" file (.gateway "open" []) [.mapClear "f"]])

/-! ### A class's declared `release` (R-15-WITH-7, R-15-WITH-8, R-15-WITH-13, R-15-WITH-14)

A record type may declare its `release` function (`Fn.releases`): its parameters are the record's
fields, in field order, and releasing the record calls it on the field values — a real call, with
a frame and `StackExhausted` past the stack headroom. `Check` (`checkReleaseFn`, mirroring
`check/rule_releasable.go`) requires its body to release every member that carries a handle
exactly once on every path: a leak (`E_RELEASABLE_LEAK`) and a second release
(`E_RELEASABLE_MOVED`) are rejected, and only a release invokes the function (R-15-WITH-18). -/

/-- `Pair`'s declared `release`, with the given body. -/
def pairRelease (body : List Stmt) : Fn :=
  { name := "pair_release", releases := some "Pair"
    params := [{ name := "a", ty := file }, { name := "b", ty := file }, { name := "n", ty := small }]
    result := none, body := body }

/-- `withPair`, with `Pair`'s `release` declared. -/
def withPairRel (body : List Stmt) : Program := { withPair with fns := pairRelease body :: withPair.fns }

-- the declared `release` releases `b` then `a`: each handle once, in the body's order (1 then 0)
#guard accepts (withPairRel [.release "b", .release "a"])
#guard provenProgram (withPairRel [.release "b", .release "a"])
#guard (run (withPairRel [.release "b", .release "a"]) (oracle := fileOracle)).allReleased
#guard match (run (withPairRel [.release "b", .release "a"]) (oracle := fileOracle)).final.released with
  | [0, 1] => true | _ => false
#guard match (run (withPairRel [.release "b", .release "a"]) (oracle := fileOracle)).outcome with
  | .returned (some (.bool true)) => true | _ => false
-- a member left owned is a leak; a member released twice is a release of a dead owner
#guard !accepts (withPairRel [.release "a"])
#guard !accepts (withPairRel [.release "a", .release "a", .release "b"])
-- with no headroom left for the release call: `StackExhausted`, both handles released in its unwind
#guard match (run (withPairRel [.release "b", .release "a"]) (oracle := fileOracle) (stack := 1)).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false
#guard (run (withPairRel [.release "b", .release "a"]) (oracle := fileOracle) (stack := 1)).allReleased

/-- A `release` that panics with a payload after releasing `a`: `b` is released during its unwind. -/
def panickyRelease : List Stmt := [.release "a", .panic (.record "Oops" [])]

-- R-15-WITH-13: on a normal exit the release panic propagates, its payload intact
#guard accepts (withPairRel panickyRelease)
#guard provenProgram (withPairRel panickyRelease)
#guard match (run (withPairRel panickyRelease) (oracle := fileOracle)).outcome with
  | .panicked (.user (.record "Oops" [])) => true | _ => false
#guard (run (withPairRel panickyRelease) (oracle := fileOracle)).allReleased

-- T5 covers release functions: both programs are clean, and the rewrite (whose release units call
-- the plain copy of `pair_release`) has the same outcome and releases the same handles
#guard Deloan.cleanB (withPairRel [.release "b", .release "a"]) && Deloan.cleanB (withPairRel panickyRelease)
#guard match (run (Deloan.deloan (withPairRel [.release "b", .release "a"])) (oracle := fileOracle)).final.released with
  | [0, 1] => true | _ => false
#guard match (run (Deloan.deloan (withPairRel panickyRelease)) (oracle := fileOracle)).outcome with
  | .panicked (.user (.record "Oops" [])) => true | _ => false
#guard (run (Deloan.deloan (withPairRel panickyRelease)) (oracle := fileOracle)).allReleased
-- not clean: a release function with a `mutable` parameter, or releasing a record of the rewrite's (`#…`)
#guard !Deloan.cleanB { withPair with fns := { pairRelease [.release "b", .release "a"] with
    params := [{ name := "a", ty := file }, { name := "b", ty := file },
      { name := "n", ty := small, isMutable := true }] } :: withPair.fns }
#guard !Deloan.cleanB { withPair with fns := { pairRelease [.release "b", .release "a"] with
    releases := some "#L" } :: withPair.fns }

/-- The release panic is caught by a `try` that names its payload (and the release groups). -/
def catchPairRelease : Program :=
  { withPairRel panickyRelease with
    fns := pairRelease panickyRelease :: (mainOnly (result := some .boolean) [
      .try [.with "f" file (.gateway "open" []) [
          .with "g" file (.gateway "open" []) [
            .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 7))]) []]]]
        [(.payload "Oops", "e", []), (.group .stackExhausted, "e2", []), (.group .allocationFailure, "e3", [])],
      .ret (.val (.bool false))]).fns }

#guard accepts catchPairRelease
#guard match (run catchPairRelease (oracle := fileOracle)).outcome with
  | .returned (some (.bool false)) => true | _ => false
#guard (run catchPairRelease (oracle := fileOracle)).allReleased
-- a `try` that does not name the release function's payload does not cover the `with` (R-15-TRY-3)
#guard !accepts { catchPairRelease with
    fns := pairRelease panickyRelease :: (mainOnly (result := some .boolean) [
      .try [.with "f" file (.gateway "open" []) [
          .with "g" file (.gateway "open" []) [
            .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 7))]) []]]]
        [(.group .stackExhausted, "e2", []), (.group .allocationFailure, "e3", [])],
      .ret (.val (.bool false))]).fns }

-- R-15-WITH-14: during an unwind the body's panic propagates, the release panic suppressed by it
#guard match (run { withPairRel panickyRelease with
    fns := pairRelease panickyRelease :: (mainOnly [
      .with "f" file (.gateway "open" []) [
        .with "g" file (.gateway "open" []) [
          .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 7))]) [
            .panic (.record "Boom" [])]]]]).fns } (oracle := fileOracle)).outcome with
  | .panicked (.suppressing (.user (.record "Boom" [])) [.user (.record "Oops" [])]) => true | _ => false

/-- A record whose declared `release` releases a list of handles: each element in element order. -/
def bagTy : Ty := .record "Bag" [("fs", filesTy)]

def withBag : Program where
  fns := [
    { name := "bag_release", releases := some "Bag", params := [{ name := "fs", ty := filesTy }]
      result := none, body := [.release "fs"] },
    { name := "main", params := [], result := none
      body := [
        .with "f" file (.gateway "open" []) [
          .with "g" file (.gateway "open" []) [
            .with "l0" filesTy (.val (.list [])) [
              .with "l1" filesTy (.prim .append [.var "l0", .var "f"]) [
                .with "l2" filesTy (.prim .append [.var "l1", .var "g"]) [
                  .with "b" bagTy (.record "Bag" [("fs", .var "l2")]) []]]]]]] }]
  gateways := files
  main := "main"

#guard accepts withBag
#guard provenProgram withBag
#guard (run withBag (oracle := fileOracle)).allReleased
#guard match (run withBag (oracle := fileOracle)).final.released with
  | [1, 0] => true | _ => false

/-- A composite owner is borrowed by an ordinary parameter, moved out by `move; return`, and
owned again by the caller's `with`. -/
def pairMaker : Program where
  fns := [
    { name := "writeBoth", params := [{ name := "q", ty := pairTy }], result := some .boolean
      body := [.ret (.prim .and [.gateway "write" [.field (.var "q") "a"],
        .gateway "write" [.field (.var "q") "b"]])] },
    { name := "makePair", params := [], result := some pairTy
      body := [
        .with "f" file (.gateway "open" []) [
          .with "g" file (.gateway "open" []) [
            .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 1))]) [
              .move "r" "p", .ret (.var "r")]]]] },
    { name := "main", params := [], result := some .boolean
      body := [.with "p" pairTy (.call "makePair" []) [.ret (.call "writeBoth" [.var "p"])]] }]
  gateways := files
  main := "main"

#guard accepts pairMaker
#guard (run pairMaker (oracle := fileOracle)).allReleased
#guard match (run pairMaker (oracle := fileOracle)).outcome with
  | .returned (some (.bool true)) => true | _ => false

-- `release` of a composite owner releases every handle inside it
#guard accepts (mainOnly [
  .with "f" file (.gateway "open" []) [
    .with "g" file (.gateway "open" []) [
      .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 7))]) [
        .release "p"]]]])
#guard (run (mainOnly [
  .with "f" file (.gateway "open" []) [
    .with "g" file (.gateway "open" []) [
      .with "p" pairTy (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 7))]) [
        .release "p"]]]]) (oracle := fileOracle)).allReleased

/-! ### Approximate types: no `==`, no keys (R-02-FLOAT-2/3, finding #446) -/

/-- The bits of a binary64 literal. -/
def fb (x : Float) : UInt64 := x.toBits
/-- A literal of a binary32 type (`digits` 1..6) and of a binary64 one; `x` must be a
binary32 value for `sv` (R-02-NAMEDNUM-5: the translation rounds the literal to the type). -/
def sv (x : Float) : Val := .flt .single (fb x)
def dv (x : Float) : Val := .flt .double (fb x)

def flt : Ty := .float "F" 15 (fb (-1000.0)) (fb 1000.0) []

/-- `x == y` on floats is rejected; `x < y` is accepted. -/
def floatCmp (op : Prim) : Program where
  fns := [{ name := "main", params := [⟨"x", flt, false⟩, ⟨"y", flt, false⟩], result := some .boolean
            body := [.ret (.prim op [.var "x", .var "y"])] }]
  main := "main"

#guard !accepts (floatCmp .eq) && !accepts (floatCmp .ne) && accepts (floatCmp .lt)

/-- A float as a `Set` element is rejected. -/
def floatSet : Program where
  fns := [{ name := "main", params := [⟨"s", .set flt, false⟩, ⟨"x", flt, false⟩], result := some (.set flt)
            body := [.ret (.prim .insert [.var "s", .var "x"])] }]
  main := "main"

#guard !accepts floatSet

/-! ### `try` handlers are exhaustive (R-15-TRY-3, R-15-TRY-4) -/

/-- `raise_a` raises a user payload `A`; calling it may also exhaust the stack. -/
def raiseA : Fn := { name := "raise_a", params := [], result := none, body := [.panic (.record "A" [])] }

/-- `main` calls `raise_a` in a `try` with the given handlers. -/
def tryCall (hs : List (Catch × String × List Stmt)) : Program :=
  { fns := [raiseA, { name := "main", params := [], result := none,
                       body := [.try [.loanCall "raise_a" []] hs] }]
    main := "main" }

-- the inferred union is `A | StackExhausted`, through the call graph
#guard reason (tryCall [(.payload "A", "e", [])]) != "accepted"
#guard !accepts (tryCall [(.payload "B", "e", []), (.group .stackExhausted, "s", [])])
#guard accepts (tryCall [(.payload "A", "e", []), (.group .stackExhausted, "s", [])])
#guard accepts (tryCall [(.payload "A", "e", []), (.others, "o", [])])
#guard accepts (tryCall [(.others, "o", [])])
-- a payload that is not a record is caught only by `when others`
#guard !accepts (mainOnly [.try [.panic (.val (.int 5))] [(.payload "A", "e", [])]])
#guard accepts (mainOnly [.try [.panic (.val (.int 5))] [(.others, "e", [])]])
-- a payload whose `panic` names its static record type is caught by that name (R-15-TRY-3);
-- naming a record type the payload does not have is rejected
def recA : Ty := .record "A" []
#guard accepts (mainOnly [.decl "p" recA (.record "A" []),
  .try [.panic (.var "p") (some "A")] [(.payload "A", "e", [])]])
#guard !accepts (mainOnly [.decl "p" recA (.record "A" []),
  .try [.panic (.var "p") (some "A")] [(.payload "B", "e", [])]])
#guard !accepts (mainOnly [.decl "p" recA (.record "A" []),
  .try [.panic (.var "p")] [(.payload "A", "e", [])]])
#guard !accepts (mainOnly [.try [.panic (.val (.int 5)) (some "A")] [(.payload "A", "e", [])]])
#guard !accepts (mainOnly [.decl "p" recA (.record "A" []), .panic (.var "p") (some "B")])
-- a nested `try` lets out only what its handlers do not catch
#guard accepts (mainOnly [.try [.try [.panic (.record "A" [])] [(.payload "A", "e", [])]] []])
#guard !accepts (mainOnly [.try [.try [.panic (.record "A" [])] [(.payload "B", "e", [])]] []])
-- what a handler raises escapes the `try`
#guard !accepts (mainOnly [.try [.try [.panic (.record "A" [])]
  [(.payload "A", "e", [.panic (.record "B" [])])]] [(.payload "A", "e2", [])]])
-- growth may fail to allocate; a gateway adds nothing (`ForeignFault` is uncatchable)
#guard !accepts (mainOnly [.try [.decl "s" stringTy (.prim .concat [.val (.str "a"), .val (.str "b")])] []])
#guard accepts (mainOnly [.try [.decl "s" stringTy (.val (.str "a"))] []])
#guard accepts (mainOnly [.with "f" file (.gateway "open" []) [
  .try [.decl "ok" .boolean (.gateway "write" [.var "f"])] []]])
-- logic panics are never in the union: an empty handler list covers an out-of-range binding
#guard accepts (mainOnly [.try [.decl "x" small (.val (.int 500))] []])

/-! ### `first` / `last` are declared on `List` only (§17.1.1, finding #478) -/

#guard accepts (mainOnly [.decl "l" (.list .integral) (.val (.list [.int 1])),
  .decl "x" .integral (.prim .first [.var "l"])])
#guard !accepts (mainOnly [.decl "s" (.set .integral) (.val (.set [.int 1])),
  .decl "x" .integral (.prim .first [.var "s"])])
#guard !accepts (mainOnly [.decl "s" (.set .integral) (.val (.set [.int 1])),
  .decl "x" .integral (.prim .last [.var "s"])])

/-! ### Decimal division: `round(a / b, to = T, mode = m)` (R-09-DIV-6, finding #472) -/

-- the seven modes of R-17-MATH-9 on the ties ±0.5, ±1.5, ±2.5 (`n / 2`) and on 7/3 and -7/3
#guard [1, 3, 5, -1, -3, -5].map (roundDivInt .halfEven · 2) == [0, 2, 2, 0, -2, -2]
#guard [1, 3, 5, -1, -3, -5].map (roundDivInt .halfUp · 2) == [1, 2, 3, -1, -2, -3]
#guard [1, 3, 5, -1, -3, -5].map (roundDivInt .halfDown · 2) == [0, 1, 2, 0, -1, -2]
#guard [7, -7].map (roundDivInt .floor · 3) == [2, -3]
#guard [7, -7].map (roundDivInt .ceiling · 3) == [3, -2]
#guard [7, -7].map (roundDivInt .towardZero · 3) == [2, -2]
#guard [7, -7].map (roundDivInt .awayFromZero · 3) == [3, -3]
-- a negative divisor: the quotient's sign decides, not the operands'
#guard roundDivInt .towardZero 7 (-3) == -2 && roundDivInt .halfUp 1 (-2) == -1
-- an exact quotient is the same in every mode
#guard [RoundMode.halfEven, .halfUp, .halfDown, .floor, .ceiling, .towardZero, .awayFromZero].all
  (roundDivInt · 6 (-3) == -2)

def currency : Ty := .decimal "Currency" 2 0 99999900 []

/-- `share: Currency = round(total / parts, to = Currency, mode = m)` (R-02-DELTA-3's
example, `10.00 / 3.00`); `parts` is a parameter, so the divisor is proven non-zero only
when its type excludes 0. -/
def share (m : RoundMode) (partsLo : Int) : Program where
  fns := [{ name := "share", params := [⟨"total", currency, false⟩,
              ⟨"parts", .decimal "Parts" 2 partsLo 10000 [], false⟩], result := some currency
            body := [.ret (.prim (.roundDiv 2 2 2 m) [.var "total", .var "parts"])] },
          { name := "main", params := [], result := some currency
            body := [.ret (.call "share" [.val (.dec 1000 2), .val (.dec 300 2)])] }]
  main := "main"

#guard accepts (share .halfEven 1)
-- `10.00 / 3.00 = 3.33…`: 3.33, and 3.34 rounding up
#guard match (run (share .halfEven 1)).outcome with | .returned (some (.dec 333 2)) => true | _ => false
#guard match (run (share .ceiling 1)).outcome with | .returned (some (.dec 334 2)) => true | _ => false
-- the divisor `0.01..100.00`: proven, and the quotient `0..9999990000` units does not fit
-- `Currency` — a `RangeOverflow` the analysis reports
#guard !provenProgram (share .halfEven 1)
#eval proofReason (share .halfEven 1)
-- a divisor that may be 0 is unproven (R-09-DIV-6)
#guard (proofReason (share .halfEven 0)).startsWith "share: E_UNPROVEN: DivisionByZero"

/-- A quotient whose range the analysis bounds: `round(a / 4.00, to = Currency, …)` with
`a: Currency`; corners give `0..24999975` units. -/
def quarter : Program where
  fns := [{ name := "main", params := [⟨"a", currency, false⟩], result := some currency
            body := [.ret (.prim (.roundDiv 2 2 2 .halfUp) [.var "a", .val (.dec 400 2)])] }]
  main := "main"

#guard accepts quarter && provenProgram quarter
#guard match (run quarter [.dec 1001 2]).outcome with | .returned (some (.dec 250 2)) => true | _ => false

/-- A zero divisor at run time: `DivisionByZero`, a logic panic. -/
def divZero : Program where
  fns := [{ name := "main", params := [], result := some currency
            body := [.ret (.prim (.roundDiv 2 2 2 .floor) [.val (.dec 100 2), .val (.dec 0 2)])] }]
  main := "main"

#guard accepts divZero && !provenProgram divZero
#guard match (run divZero).outcome with | .panicked (.runtime .divisionByZero) => true | _ => false

-- operands of other places than the primitive names, or not decimals, are rejected
def wrongPlaces : Program where
  fns := [{ name := "main", params := [⟨"a", currency, false⟩], result := some currency
            body := [.ret (.prim (.roundDiv 3 2 2 .halfUp) [.var "a", .val (.dec 400 2)])] }]
  main := "main"

#guard !accepts wrongPlaces
#guard !accepts (mainOnly [.ret (.prim (.roundDiv 0 0 0 .floor) [.val (.int 1), .val (.int 2)])] (some .integral))

/-! ### Stack exhaustion (R-15-CAT-8, R-15-CAT-4, finding #473) -/

/-- `f(n) = f(n + 1)` called from `main`, caught by `when others` or not at all. -/
def diving (h : Option Catch) : Program where
  fns := [
    { name := "f", params := [⟨"n", .integral, false⟩], result := some .integral
      body := [.ret (.call "f" [.prim .add [.var "n", .val (.int 1)]])] },
    { name := "main", params := [], result := some .integral
      body := match h with
        | some c => [.try [.decl "x" .integral (.call "f" [.val (.int 0)])] [(c, "e", [.ret (.val (.int 7))])],
                     .ret (.val (.int 0))]
        | none => [.ret (.call "f" [.val (.int 0)])] }]
  main := "main"

#guard accepts (diving (some .others)) && provenProgram (diving (some .others))
-- the handler runs: `StackExhausted` is a resource panic, caught by `when others` …
#guard match (run (diving (some .others)) (stack := 50)).outcome with
  | .returned (some (.int 7)) => true | _ => false
-- … and by its group
#guard match (run (diving (some (.group .stackExhausted))) (stack := 50)).outcome with
  | .returned (some (.int 7)) => true | _ => false
-- uncaught, it escapes: a resource panic, so T7 allows it in a proven program
#guard match (run (diving none) (stack := 50)).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false
#guard (run (diving none) (stack := 50)).noLogicPanic
-- with enough fuel the headroom, not the fuel, ends the recursion
#guard match (run (diving none) (fuel := 100000) (stack := 50)).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false
-- the call of `main` itself takes one call of headroom
#guard match (run (diving none) (stack := 0)).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false
-- the caller's headroom is restored after the call: two calls in a row at the limit
def twoCalls : Program where
  fns := [
    { name := "g", params := [], result := some .integral, body := [.ret (.val (.int 1))] },
    { name := "main", params := [], result := some .integral
      body := [.decl "a" .integral (.call "g" []), .ret (.call "g" [])] }]
  main := "main"
#guard match (run twoCalls (stack := 2)).outcome with | .returned (some (.int 1)) => true | _ => false
#guard match (run twoCalls (stack := 1)).outcome with
  | .panicked (.runtime .stackExhausted) => true | _ => false
#guard (run twoCalls (stack := 2)).final.stack == 2

/-! ### Record order (finding #477)

`cmpVal` orders records lexicographically over their fields in their stored order. The translation
lays out a group with a derived `Comparable(f1, …, fn)` with `f1, …, fn` first, in that order
(R-04-CONTRACT-6), so a Set or Map keyed by it ascends by the derived order; `<` on it is a
generated function `lt'G` (rationale 27 §4). Here `group P is Comparable(y, x)` with fields
`x, y`: the core record is `P(y, x)`. -/

def pTy : Ty := .record "P" [("y", .integral), ("x", .integral)]
def pv (y x : Int) : Val := .record "P" [("y", .int y), ("x", .int x)]
def pe (y x : Int) : Expr := .record "P" [("y", .val (.int y)), ("x", .val (.int x))]

#guard cmpVal (pv 1 9) (pv 2 0) == some .lt
#guard cmpVal (pv 1 9) (pv 1 3) == some .gt
#guard cmpVal (pv 1 3) (pv 1 3) == some .eq
-- records of different groups, or with different fields, are not ordered
#guard cmpVal (pv 1 3) (.record "Q" [("y", .int 1), ("x", .int 3)]) == none
#guard cmpVal (pv 1 3) (.record "P" [("x", .int 1), ("y", .int 3)]) == none

/-- Inserting P(2,0), P(1,9), P(1,3), P(2,0) gives ascending [P(1,3), P(1,9), P(2,0)]. -/
def recordSetOrder : Program where
  fns := [
    { name := "main", params := [], result := some (.set pTy)
      body :=
        [.decl "s" (.set pTy) (.val (.set []))] ++
        [(2, 0), (1, 9), (1, 3), (2, 0)].map (fun (y, x) => .assign "s" (.prim .insert [.var "s", pe y x])) ++
        [.ret (.var "s")] }]
  main := "main"

#guard accepts recordSetOrder
#guard match (run recordSetOrder).outcome with
  | .returned (some (.set [a, b, c])) => a == pv 1 3 && b == pv 1 9 && c == pv 2 0
  | _ => false

/-- The translation's generated `lt'P` for `Comparable(y, x)`, and `le'P` as `not lt'P(b, a)`:
`main` returns `P(1,9) < P(2,0) and P(1,3) <= P(1,3) and not (P(1,9) <= P(1,3))`. -/
def ltP : Fn :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let step (f : String) : List Stmt :=
    [.cond (.prim .lt [.field a f, .field b f]) [.ret (.val (.bool true))] [],
     .cond (.prim .lt [.field b f, .field a f]) [.ret (.val (.bool false))] []]
  { name := "lt'P", params := [⟨"a", pTy, false⟩, ⟨"b", pTy, false⟩], result := some .boolean
    body := step "y" ++ step "x" ++ [.ret (.val (.bool false))] }

def leP : Fn :=
  { name := "le'P", params := [⟨"a", pTy, false⟩, ⟨"b", pTy, false⟩], result := some .boolean
    body := [.ret (.prim .not [.call "lt'P" [.var "b", .var "a"]])] }

def recordLess : Program where
  fns := [ltP, leP,
    { name := "main", params := [], result := some .boolean
      body := [.ret (.prim .and [.call "lt'P" [pe 1 9, pe 2 0],
        .prim .and [.call "le'P" [pe 1 3, pe 1 3], .prim .not [.call "le'P" [pe 1 9, pe 1 3]]]])] }]
  main := "main"

#guard accepts recordLess
#guard provenProgram recordLess
#guard match (run recordLess).outcome with
  | .returned (some (.bool true)) => true | _ => false

/-! ### Float bounds (R-02-FLOAT-1, R-02-FLOAT-INF, finding #445) -/

/-- `type Pixel is digits 4 -8192.0..8192.0`. -/
def pixel : Ty := .float "Pixel" 4 (fb (-8192.0)) (fb 8192.0) []
/-- `type Unit is digits 6 0.0..1.0`. -/
-- `type Unit is Pixel 0.0 .. 1.0`: a subtype, so a `Unit` widens to `Pixel` (R-02-SUBTYPE_ASSIGN-5)
def unit : Ty := .float "Unit" 6 (fb 0.0) (fb 1.0) ["Pixel"]
/-- `type Scale is digits 6 1.0..10.0`: excludes zero. -/
def scale : Ty := .float "Scale" 6 (fb 1.0) (fb 10.0) []

/-- `main` returning a `Pixel` computed by `body`. -/
def pixelMain (body : List Stmt) : Program := mainOnly body (some pixel)

-- an in-range literal: accepted, proven, and returned
def pixelOk : Program := pixelMain [.decl "p" pixel (.val (sv (100.5))), .ret (.var "p")]
#guard accepts pixelOk && provenProgram pixelOk
#guard match (run pixelOk).outcome with
  | .returned (some (.flt .single b)) => b == fb 100.5 | _ => false

-- an out-of-range literal (the review's `1.0e9`): accepted by `Check`, a
-- `RangeOverflow` at the binding, and not proven
def pixelBig : Program := pixelMain [.decl "p" pixel (.val (sv (1.0e9))), .ret (.var "p")]
#guard accepts pixelBig && !provenProgram pixelBig
#guard match (run pixelBig).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false
#guard (proofReason pixelBig).startsWith "main: E_UNPROVEN: RangeOverflow"

-- the bounds are inclusive; `-0.0` is bound as `+0.0` (R-02-FLOAT-ZERO-1)
#guard match (run (pixelMain [.ret (.val (sv (8192.0)))])).outcome with
  | .returned (some (.flt .single b)) => b == fb 8192.0 | _ => false
#guard match (run (pixelMain [.ret (.val (sv ((-0.0))))])).outcome with
  | .returned (some (.flt .single b)) => b == 0 | _ => false
#guard match (run (pixelMain [.ret (.val (sv ((-8192.5))))])).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false

/-- `f(x: src) return dst is return x`, called with `0.5`: proven when the
bounds of `src` lie inside those of `dst`, not the other way round. -/
def nest (src dst : Ty) (arg : Float := 0.5) : Program where
  fns := [{ name := "f", params := [⟨"x", src, false⟩], result := some dst, body := [.ret (.var "x")] },
          { name := "main", params := [], result := some dst,
            body := [.ret (.call "f" [.val (sv (arg))])] }]
  main := "main"
#guard provenProgram (nest unit pixel) && !provenProgram (nest pixel unit)
-- run time agrees: 0.5 fits both; `f(2.0)` from Pixel into Unit overflows
#guard match (run (nest pixel unit)).outcome with
  | .returned (some (.flt .single b)) => b == fb 0.5 | _ => false
#guard match (run (nest pixel unit 2.0)).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false

/-- `x + x` of a `Unit` returned as a `Pixel` (finding #480: proven, see "Float intervals"). -/
def floatSum : Program where
  fns := [{ name := "f", params := [⟨"x", unit, false⟩], result := some pixel,
            body := [.ret (.prim .add [.var "x", .var "x"])] },
          { name := "main", params := [], result := some pixel,
            body := [.ret (.call "f" [.val (sv (0.5))])] }]
  main := "main"
#guard accepts floatSum && provenProgram floatSum
#guard match (run floatSum).outcome with
  | .returned (some (.flt .single b)) => b == fb 1.0 | _ => false

/-- `x / d < 1.0`: a divisor of type `Scale` (1.0..10.0) is proven non-zero
(R-09-DIV-7); one of type `Unit` (0.0..1.0) is not. -/
def floatDiv (dty : Ty) : Program where
  fns := [{ name := "f", params := [⟨"x", pixel, false⟩, ⟨"d", dty, false⟩], result := some .boolean,
            body := [.ret (.prim .lt [.prim .quot [.var "x", .var "d"], .val (sv (1.0))])] },
          { name := "main", params := [], result := some .boolean,
            body := [.ret (.call "f" [.val (sv (3.0)), .val (sv (1.0))])] }]
  main := "main"
#guard provenProgram (floatDiv scale) && !provenProgram (floatDiv unit)
#guard (proofReason (floatDiv unit)).startsWith "f: E_UNPROVEN: DivisionByZero"
#guard match (run (floatDiv scale)).outcome with
  | .returned (some (.bool false)) => true | _ => false

/-- The float ceiling (R-02-FLOAT-CEILING): `x * x` of `Huge` (±1e200) may
reach ±∞ and is rejected with `E_FLOAT_CEILING`; of `Pixel` it is not. -/
def huge : Ty := .float "Huge" 15 (fb (-1.0e200)) (fb 1.0e200) []
/-- A literal of a float type's format. -/
def tlit (t : Ty) (x : Float) : Val :=
  match t with
  | .float _ d .. => .flt (Fmt.ofDigits d) (fb x)
  | _ => .int 0
def floatSquare (t : Ty) : Program where
  fns := [{ name := "f", params := [⟨"x", t, false⟩], result := some .boolean,
            body := [.ret (.prim .lt [.prim .mul [.var "x", .var "x"], .val (tlit t (1.0))])] },
          { name := "main", params := [], result := some .boolean,
            body := [.ret (.call "f" [.val (tlit t (3.0))])] }]
  main := "main"
#guard provenProgram (floatSquare pixel) && !provenProgram (floatSquare huge)
#guard (proofReason (floatSquare huge)).startsWith "f: E_FLOAT_CEILING"

/-! ### `for` over a collection (R-10-LOOP-4, finding #448)

`for x in xs body` is a hidden iterator, a `while` and the advance:
`it: Iterator(T) = iterOf(xs)`, then in the loop `item: @T = iterNext(it)`,
`it = iterAdvance(it)` (the de-loaned `next(mutable it)`), and a `case` on `item`
that exits on `NONE`. -/

/-- The core form of `for x in src` with element type `et`, the element bound to `x`. -/
def forIn (n : String) (et : Ty) (src : Expr) (x : String) (body : List Stmt) : List Stmt :=
  [.decl ("it" ++ n) (.iter et) (.prim .iterOf [src]),
   .while (.val (.bool true)) [] [
     .decl ("item" ++ n) (.opt et) (.prim .iterNext [.var ("it" ++ n)]),
     .assign ("it" ++ n) (.prim .iterAdvance [.var ("it" ++ n)]),
     .case (.var ("item" ++ n)) [(.none, [.exit]), (.some x, body)]]]

/-- The sum of a list, and the elements of a set in ascending order (R-07-COLL-4). -/
def sumList : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.decl "s" .integral (.val (.int 0)),
        .decl "xs" (.list .integral) (.val (.list [.int 3, .int 1, .int 2]))] ++
        forIn "1" .integral (.var "xs") "x"
          [.assign "s" (.prim .add [.var "s", .var "x"])] ++
        [.ret (.var "s")] }]
  main := "main"

#guard accepts sumList
#guard match (run sumList).outcome with
  | .returned (some (.int 6)) => true | _ => false

/-- A set iterates in ascending order: inserted 3, 1, 2, the digits read 1, 2, 3. -/
def setDigits : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.decl "s" .integral (.val (.int 0)),
        .decl "ys" (.set .integral) (.val (.set [])),
        .assign "ys" (.prim .insert [.var "ys", .val (.int 3)]),
        .assign "ys" (.prim .insert [.var "ys", .val (.int 1)]),
        .assign "ys" (.prim .insert [.var "ys", .val (.int 2)])] ++
        forIn "1" .integral (.var "ys") "y"
          [.assign "s" (.prim .add [.prim .mul [.var "s", .val (.int 10)], .var "y"])] ++
        [.ret (.var "s")] }]
  main := "main"

#guard accepts setDigits
#guard match (run setDigits).outcome with
  | .returned (some (.int 123)) => true | _ => false

/-- A map iterates by its entries, in ascending key order (R-17-MAP-9). -/
def mapEntries : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.decl "s" .integral (.val (.int 0)),
        .decl "m" (.map .integral .integral) (.val (.map [])),
        .assign "m" (.prim .insert [.var "m", .val (.int 2), .val (.int 20)]),
        .assign "m" (.prim .insert [.var "m", .val (.int 1), .val (.int 10)])] ++
        forIn "1" (entryTy .integral .integral) (.var "m") "e"
          [.decl "k" .integral (.field (.var "e") "key"),
           .decl "v" .integral (.field (.var "e") "value"),
           .assign "s" (.prim .add [.prim .mul [.var "s", .val (.int 100)],
             .prim .add [.var "k", .var "v"]])] ++
        [.ret (.var "s")] }]
  main := "main"

#guard accepts mapEntries
#guard match (run mapEntries).outcome with
  | .returned (some (.int 1122)) => true | _ => false

/-- A string iterates by its code points (R-03-STRING-1: a `String` is a `List(CodePoint)`):
"héllo" has five, whose codes `h`, `é`, `l`, `l`, `o` sum to 664. -/
def strCodes : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.decl "s" .integral (.val (.int 0)),
        .decl "n" .integral (.val (.int 0))] ++
        forIn "1" codePointTy (.val (.str "héllo")) "c"
          [.assign "s" (.prim .add [.var "s", .var "c"]),
           .assign "n" (.prim .add [.var "n", .val (.int 1)])] ++
        [.ret (.prim .add [.prim .mul [.var "n", .val (.int 1000)], .var "s"])] }]
  main := "main"

#guard accepts strCodes
#guard match (run strCodes).outcome with
  | .returned (some (.int 5664)) => true | _ => false

/-- Past the end an iterator yields `NONE`. -/
def pastEnd : Program where
  fns := [
    { name := "main", params := [], result := some (.opt .integral)
      body := [.decl "xs" (.list .integral) (.val (.list [.int 7])),
        .ret (.prim .iterNext [.prim .iterAdvance [.prim .iterOf [.var "xs"]]])] }]
  main := "main"

#guard accepts pastEnd
#guard match (run pastEnd).outcome with
  | .returned (some .none) => true | _ => false

/-! ### A loaned `next` in a loop (R-10-LOOP-4, R-00-MUTABLE-20, finding #482)

The spec's own form of `for`: the hidden iterator is advanced by a loan,
`call next(mutable it, mutable item)`, at every iteration. A loan outside every `try`
leaves its variable live when the call returns, and a panic of the call leaves the loop,
so `Check` accepts it; only a variable lent inside a `try` in the body is dead from the
loop's start. -/

/-- `next(mutable it: Iterator(T), mutable item: @T)`: the element, and the advance. -/
def nextFn (n : String) (et : Ty) : Fn :=
  { name := "next" ++ n
    params := [{ name := "it", ty := .iter et, isMutable := true },
      { name := "item", ty := .opt et, isMutable := true }]
    result := none
    body := [.assign "item" (.prim .iterNext [.var "it"]), .assign "it" (.prim .iterAdvance [.var "it"])] }

/-- `for x in src` with the loaned `next`. -/
def forInLoan (n : String) (et : Ty) (src : Expr) (x : String) (body : List Stmt) : List Stmt :=
  [.decl ("it" ++ n) (.iter et) (.prim .iterOf [src]),
   .decl ("item" ++ n) (.opt et) (.val .none),
   .while (.val (.bool true)) [] [
     .loanCall ("next" ++ n) [.loan ("it" ++ n), .loan ("item" ++ n)],
     .case (.var ("item" ++ n)) [(.none, [.exit]), (.some x, body)]]]

def sumListLoan : Program where
  fns := [nextFn "1" .integral,
    { name := "main", params := [], result := some .integral
      body := [.decl "s" .integral (.val (.int 0)),
        .decl "xs" (.list .integral) (.val (.list [.int 3, .int 1, .int 2]))] ++
        forInLoan "1" .integral (.var "xs") "x"
          [.assign "s" (.prim .add [.var "s", .var "x"])] ++
        [.ret (.var "s")] }]
  main := "main"

#guard accepts sumListLoan
#guard Deloan.cleanB sumListLoan
#guard match (run sumListLoan).outcome with
  | .returned (some (.int 6)) => true | _ => false

/-- A loan in a loop body, the variable read at the next head and after the loop. -/
def loanInLoop : Program where
  fns := [
    { name := "inc"
      params := [{ name := "c", ty := small, isMutable := true }]
      result := none
      require := [.prim .lt [.var "c", .val (.int 100)]]
      body := [.assign "c" (.prim .add [.var "c", .val (.int 1)])] },
    { name := "main", params := [], result := some small
      body := [
        .decl "c" small (.val (.int 0)),
        .while (.prim .lt [.var "c", .val (.int 5)]) [] [.loanCall "inc" [.loan "c"]],
        .ret (.var "c")] }]
  main := "main"

#guard accepts loanInLoop
#guard provenProgram loanInLoop
#guard match (run loanInLoop).outcome with
  | .returned (some (.int 5)) => true | _ => false

/-- A loan inside a `try` in a loop body, whose panic is caught: the next head reads a
variable the panic left dead (stuck), so `Check` must reject it, as it does. -/
def tryLoanInLoop : Program where
  fns := [
    { name := "boom"
      params := [{ name := "c", ty := small, isMutable := true }]
      result := none
      body := [.assign "c" (.val (.int 7)), .panic (.record "Oops" [])] },
    { name := "main", params := [], result := some small
      body := [
        .decl "c" small (.val (.int 1)),
        .while (.prim .lt [.var "c", .val (.int 5)]) []
          [.try [.loanCall "boom" [.loan "c"]] [(.others, "e", [])]],
        .ret (.val (.int 0))] }]
  main := "main"

#guard !accepts tryLoanInLoop
#guard match (run tryLoanInLoop).outcome with
  | .stuck _ => true | _ => false

/-- The loop's head is exact (R-00-MUTABLE-20): a variable lent inside a `try` and reassigned
before every loop-back is live at the head and after the loop, though the caught panic left it
dead (`loopHead`). -/
def tryLoanRevive : Program where
  fns := [
    { name := "boom"
      params := [{ name := "c", ty := small, isMutable := true }]
      result := none
      body := [.assign "c" (.val (.int 7)), .panic (.record "Oops" [])] },
    { name := "main", params := [], result := some small
      body := [
        .decl "c" small (.val (.int 1)),
        .decl "n" small (.val (.int 0)),
        .while (.prim .lt [.var "n", .val (.int 5)]) []
          [.try [.loanCall "boom" [.loan "c"]] [(.others, "e", [])],
           .assign "c" (.val (.int 2)),
           .assign "n" (.prim .add [.var "n", .var "c"])],
        .ret (.var "c")] }]
  main := "main"

#guard accepts tryLoanRevive
#guard match (run tryLoanRevive).outcome with
  | .returned (some (.int 2)) => true | _ => false

/-- A `next` before the reassignment is a loop-back where it is dead: dead at the head, so lending
it there is rejected. -/
def tryLoanNext : Program where
  fns := [tryLoanRevive.fns[0]!,
    { name := "main", params := [], result := some small
      body := [
        .decl "c" small (.val (.int 1)),
        .decl "n" small (.val (.int 0)),
        .while (.prim .lt [.var "n", .val (.int 5)]) []
          [.assign "n" (.prim .add [.var "n", .val (.int 1)]),
           .try [.loanCall "boom" [.loan "c"]] [(.others, "e", [])],
           .cond (.prim .lt [.var "n", .val (.int 3)]) [.next] [],
           .assign "c" (.val (.int 2))],
        .ret (.val (.int 0))] }]
  main := "main"

#guard !accepts tryLoanNext
#guard match (run tryLoanNext).outcome with
  | .stuck _ => true | _ => false

/-- An `exit` where it is dead: live at the head (read at the top of the body), dead after the
loop. Reading it there is rejected; not reading it is accepted. -/
def tryLoanExit (after : Expr) : Program where
  fns := [tryLoanRevive.fns[0]!,
    { name := "main", params := [], result := some small
      body := [
        .decl "c" small (.val (.int 1)),
        .decl "n" small (.val (.int 0)),
        .while (.val (.bool true)) []
          [.decl "d" small (.var "c"),
           .try [.loanCall "boom" [.loan "c"]] [(.others, "e", [])],
           .cond (.prim .lt [.var "n", .val (.int 3)]) [.exit] [],
           .assign "c" (.val (.int 2))],
        .ret after] }]
  main := "main"

#guard !accepts (tryLoanExit (.var "c"))
#guard match (run (tryLoanExit (.var "c"))).outcome with
  | .stuck _ => true | _ => false
#guard accepts (tryLoanExit (.val (.int 0)))
#guard match (run (tryLoanExit (.val (.int 0)))).outcome with
  | .returned (some (.int 0)) => true | _ => false

/-! ### A `with` in a function that takes a loan (R-15-WITH-20, finding #481)

T5's `Clean` admits a `with` in a function with `mutable` parameters of inert types
(`Ty.inert`: no handle type inside; function types, and iterators of inert elements, included): the finals its loan copy returns
then hold no handle, so a release panic on a `return` releases the same handles in both runs. -/

def withMutable : Program where
  fns := [
    { name := "reset"
      params := [{ name := "c", ty := small, isMutable := true }]
      result := some .integral
      body := [.with "f" file (.gateway "open" []) [
        .decl "ok" .boolean (.gateway "write" [.var "f"]),
        .assign "c" (.val (.int 0)), .ret (.val (.int 1))]] },
    { name := "main", params := [], result := some small
      body := [.decl "c" small (.val (.int 5)), .loanCall "reset" [.loan "c"], .ret (.var "c")] }]
  gateways := files
  main := "main"

#guard accepts withMutable
#guard Deloan.cleanB withMutable
#guard (run withMutable (oracle := fileOracle)).allReleased
#guard match (run withMutable (oracle := fileOracle)).outcome with
  | .returned (some (.int 0)) => true | _ => false
-- the rewritten program releases the same handle, also when the release panics (R-15-WITH-20)
#guard match (run (Deloan.deloan withMutable) (oracle := fileOracle) (fuel := 1000)).outcome with
  | .returned (some (.int 0)) => true | _ => false
#guard match (run withMutable (oracle := releaseRaising .stackExhausted)).outcome,
    (run (Deloan.deloan withMutable) (oracle := releaseRaising .stackExhausted) (fuel := 1000)).outcome with
  | .panicked (.runtime .stackExhausted), .panicked (.runtime .stackExhausted) => true | _, _ => false

/-- `mutable` parameters of a function type and of an iterator type beside a `with`: `conform`
binds a closure only when its environment holds no handle (R-15-WITH-3), and an iterator goes
through values of its element type, so the finals the loan copies return hold no handle and T5
applies (`Ty.inert`, `Ty.relFree`). -/
def withMutableFn : Program where
  fns := [
    { name := "addk", params := [{ name := "env", ty := .record "KEnv" [("k", small)] },
        { name := "x", ty := small }]
      result := some .integral
      body := [.ret (.prim .add [.field (.var "env") "k", .var "x"])] },
    { name := "g"
      params := [{ name := "k", ty := .fn [small] .integral false {}, isMutable := true }]
      result := some .integral
      body := [.with "f" file (.gateway "open" []) [
        .decl "ok" .boolean (.gateway "write" [.var "f"]),
        .assign "k" (.val (.closure "addk" (.record "KEnv" [("k", .int 2)]))),
        .ret (.val (.int 1))]] },
    { name := "h"
      params := [{ name := "it", ty := .iter small, isMutable := true }]
      result := some .integral
      body := [.with "f" file (.gateway "open" []) [
        .decl "ok" .boolean (.gateway "write" [.var "f"]),
        .assign "it" (.prim .iterAdvance [.var "it"]),
        .ret (.val (.int 1))]] },
    { name := "main", params := [], result := some .integral
      body := [
        .decl "k" (.fn [small] .integral false {}) (.val (.closure "addk" (.record "KEnv" [("k", .int 1)]))),
        .loanCall "g" [.loan "k"],
        .decl "xs" (.list small) (.val (.list [.int 1, .int 2])),
        .decl "it" (.iter small) (.prim .iterOf [.var "xs"]),
        .loanCall "h" [.loan "it"],
        .ret (.callValue (.var "k") [.val (.int 3)] false {})] }]
  gateways := files
  main := "main"

#guard Deloan.cleanB withMutableFn
#guard match (run withMutableFn (oracle := fileOracle)).outcome,
    (run (Deloan.deloan withMutableFn) (oracle := fileOracle) (fuel := 1000)).outcome with
  | .returned (some (.int 5)), .returned (some (.int 5)) => true | _, _ => false
#guard (run withMutableFn (oracle := fileOracle)).final.released ==
  (run (Deloan.deloan withMutableFn) (oracle := fileOracle) (fuel := 1000)).final.released
-- a release panic abandons the result: both runs release the same handles (R-15-WITH-20)
#guard match (run withMutableFn (oracle := releaseRaising .stackExhausted)).outcome,
    (run (Deloan.deloan withMutableFn) (oracle := releaseRaising .stackExhausted) (fuel := 1000)).outcome with
  | .panicked (.runtime .stackExhausted), .panicked (.runtime .stackExhausted) => true | _, _ => false
#guard (run withMutableFn (oracle := releaseRaising .stackExhausted)).final.live ==
  (run (Deloan.deloan withMutableFn) (oracle := releaseRaising .stackExhausted) (fuel := 1000)).final.live

/-- A `mutable` parameter of an iterator through handles carries handles, so the rewrite keeps the
function's loans (`keeps`, #811): its final returns through the kept loan, not the loan copy's
record, and a `with` beside it is `Clean`. -/
def withMutableIterFile : Program where
  fns := [
    { name := "g"
      params := [{ name := "it", ty := .iter file, isMutable := true }]
      result := none
      body := [.with "f" file (.gateway "open" []) []] },
    { name := "main", params := [], result := none, body := [] }]
  gateways := files
  main := "main"

#guard Deloan.cleanB withMutableIterFile && Deloan.keepNames withMutableIterFile == ["g"]

/-- Binding a closure whose environment holds a handle is stuck (R-15-WITH-3): no run binds one,
so a function value never carries a handle past T5's rewrite. -/
def closureHandleEnv : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [.decl "k" (.fn [small] .integral false {}) (.val (.closure "addk" (.handle 0)))] }]
  main := "main"

#guard match (run closureHandleEnv).outcome with
  | .stuck _ => true | _ => false

/-- An iterator over a `Releasable` collection borrows its handles (#520, `declBorrow`): the
owner `fs` keeps them and releases them at its `with` exit. -/
def iterHandles : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [.with "fs" (.list file) (.val (.list [])) [
        .decl "it" (.iter file) (.prim .iterOf [.var "fs"])]] }]
  gateways := files
  main := "main"

#guard accepts iterHandles
#guard (run iterHandles (oracle := fileOracle)).allReleased

/-- A proven loop over a list: the element is unknown to the analysis, so the body proves
nothing about it, but a loop over unchecked elements proves (T7 applies). -/
def countList : Program where
  fns := [
    { name := "main", params := [], result := some .integral
      body := [.decl "n" .integral (.val (.int 0)),
        .decl "bs" (.list .boolean) (.val (.list [.bool true, .bool false]))] ++
        forIn "1" .boolean (.var "bs") "b"
          [.assign "n" (.prim .add [.var "n", .val (.int 1)])] ++
        [.ret (.var "n")] }]
  main := "main"

#guard accepts countList
#guard match Core.Proof.proveProgram countList with | .ok () => true | .error _ => false
#guard match (run countList).outcome with
  | .returned (some (.int 2)) => true | _ => false

/-! The proof layer knows what an iterator yields (LEAN-ITER-ELEM): an iterator is known by the
elements it goes through (`AVal.coll`, from its collection's contents or, for a parameter, its
element type), and binding one checks them (`conform`), so a loop over range elements proves. -/

/-- Range elements, de-loaned and loaned, the element bound to its range: proven. -/
def rangeLoop (loaned : Bool) : Program where
  fns := [nextFn "1" small,
    { name := "main", params := [], result := some small
      body := [.decl "m" small (.val (.int 0)),
        .decl "xs" (.list small) (.val (.list [.int 30, .int 70, .int 50]))] ++
        (if loaned then forInLoan else forIn) "1" small (.var "xs") "x"
          [.decl "y" small (.var "x"),
           .cond (.prim .lt [.var "m", .var "y"]) [.assign "m" (.var "y")] []] ++
        [.ret (.var "m")] }]
  main := "main"

#guard accepts (rangeLoop false) && accepts (rangeLoop true)
#guard match Core.Proof.proveProgram (rangeLoop false) with | .ok () => true | .error _ => false
#guard match Core.Proof.proveProgram (rangeLoop true) with | .ok () => true | .error _ => false
#guard match (run (rangeLoop true)).outcome with
  | .returned (some (.int 70)) => true | _ => false

/-- A map's entries and a string's code points are known too. -/
def entryLoop : Program where
  fns := [
    { name := "main", params := [], result := some small
      body := [.decl "m" small (.val (.int 0)),
        .decl "d" (.map small small) (.val (.map [(.int 1, .int 40), (.int 2, .int 60)]))] ++
        forIn "1" (entryTy small small) (.var "d") "e"
          [.decl "v" small (.field (.var "e") "value"),
           .cond (.prim .lt [.var "m", .var "v"]) [.assign "m" (.var "v")] []] ++
        forIn "2" codePointTy (.val (.str "ab")) "c"
          [.decl "k" codePointTy (.var "c")] ++
        [.ret (.var "m")] }]
  main := "main"


#guard accepts entryLoop
#guard match Core.Proof.proveProgram entryLoop with | .ok () => true | .error _ => false
#guard match (run entryLoop).outcome with
  | .returned (some (.int 60)) => true | _ => false

/-- An iterator whose elements do not fit its element type: binding it checks them, and the proof
layer rejects it (`RangeOverflow` when run). -/
def badIter : Program where
  fns := [
    { name := "main", params := [], result := none
      body := [.decl "xs" (.list small) (.val (.list [.int 1])),
        .decl "it" (.iter small) (.prim .iterOf [.prim .append [.var "xs", .val (.int 200)]])] }]
  main := "main"

#guard accepts badIter
#guard match Core.Proof.proveProgram badIter with | .ok () => false | .error _ => true
#guard match (run badIter).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false

/-! ## Calls through function values (finding #450)

A function type carries no `require`: creating `closure f env` proves `f`'s `require` for every
argument of its parameter types and binds the captured record to `f`'s first parameter; a call
through the value binds its arguments to the type's parameters and assumes its result range. -/

def kSmall : Ty := .range "Small" 0 100 [] []
def kEnv : Ty := .record "KEnv" [("k", kSmall)]
def addFn (req : List Expr) : Fn :=
  { name := "addk", params := [⟨"env", kEnv, false⟩, ⟨"x", kSmall, false⟩], result := some .integral,
    require := req, body := [.ret (.prim .add [.field (.var "env") "k", .var "x"])] }

/-- `f: function(Small) return Integral = addk(k = k)`; then `f(arg)` and `f(arg) + 1` bound to `Small`. -/
def closureCall (req : List Expr) (k arg : Int) (bindSmall : Bool) : Program where
  fns := [addFn req,
    { name := "main", params := [], result := some .integral
      body := [
        .decl "f" (.fn [kSmall] .integral false {}) (.val (.closure "addk" (.record "KEnv" [("k", .int k)]))),
        if bindSmall then .decl "y" kSmall (.callValue (.var "f") [.val (.int arg)] false {})
        else .decl "y" .integral (.callValue (.var "f") [.val (.int arg)] false {}),
        .ret (.var "y")] }]
  main := "main"

-- proven: no `require`, the environment in range, the argument in `Small`
#guard provenProgram (closureCall [] 3 4 false)
#guard match (run (closureCall [] 3 4 false)).outcome with
  | .returned (some (.int 7)) => true | _ => false
-- the result is only known by its type (`Integral`), so binding it to `Small` is unproven
#guard accepts (closureCall [] 3 4 true) && !provenProgram (closureCall [] 3 4 true)
-- an argument outside the type's parameter range
#guard !provenProgram (closureCall [] 3 400 false)
-- a captured value outside the environment parameter's range: a `RangeOverflow` at the call
#guard !provenProgram (closureCall [] 150 4 false)
#guard (proofReason (closureCall [] 150 4 false)).startsWith "main: E_UNPROVEN: RangeOverflow"
-- a `require` that does not hold for every `Small` is unproven where the value is created
#guard !provenProgram (closureCall [.prim .lt [.var "x", .val (.int 50)]] 3 4 false)
-- one the parameter types imply passes
#guard provenProgram (closureCall [.prim .le [.var "x", .val (.int 100)]] 3 4 false)

/-- `for g in fs` over a list of function values, calling each (findings #448, #450): an
iterator's elements keep the closures of its source (`CloTy.iter`). -/
def closureLoop (k : Int) : Program where
  fns := [addFn [],
    { name := "main", params := [], result := some .integral
      body := [
        .decl "s" .integral (.val (.int 0)),
        .decl "f" (.fn [kSmall] .integral false {}) (.val (.closure "addk" (.record "KEnv" [("k", .int k)]))),
        .decl "fs" (.list (.fn [kSmall] .integral false {})) (.val (.list [])),
        .assign "fs" (.prim .append [.var "fs", .var "f"]),
        .assign "fs" (.prim .append [.var "fs", .var "f"])] ++
        forIn "1" (.fn [kSmall] .integral false {}) (.var "fs") "g"
          [.assign "s" (.prim .add [.var "s", .callValue (.var "g") [.val (.int 4)] false {}])] ++
        [.ret (.var "s")] }]
  main := "main"

#guard accepts (closureLoop 3) && provenProgram (closureLoop 3)
#guard match (run (closureLoop 3)).outcome with
  | .returned (some (.int 14)) => true | _ => false
#guard !provenProgram (closureLoop 150)

/-! ## Function effects (R-11-FNTYPE-1 … R-11-FNTYPE-4)

A function type states its purity and panic set. Creating `closure f env` at a type checks that
`f`'s inferred effects fit it (R-11-FNTYPE-2, `E_FUNCTION_EFFECTS`); a call through a value names
the effects of the value's type (R-11-FNTYPE-3), and a `try` around it counts that set, beside the
ambient `StackExhausted` and `AllocationFailure` (R-15-TRY-8). -/

def fxPure : Ty := .fn [kSmall] .integral false {}
def fxImpure : Ty := .fn [kSmall] .integral true {}
def fxOops : Ty := .fn [kSmall] .integral false { names := ["Oops"] }
def fxAny : Ty := .fn [kSmall] .integral false { any := true }

#guard !({ any := true } : FnPanics).fitsIn {}
#guard !({ groups := [.rangeOverflow] } : FnPanics).fitsIn {}
#guard ({ groups := [.allocationFailure] } : FnPanics).fitsIn {}
#guard ({ groups := [.stackExhausted] } : FnPanics).fitsIn {}
#guard ({ names := ["Oops"] } : FnPanics).fitsIn { names := ["Other", "Oops"] }
#guard !({ names := ["Oops"] } : FnPanics).fitsIn { names := ["Other"] }

/-- `oopsk` raises the payload `Oops` for an argument of 50 or more; `readk` reads a gateway. -/
def fxFns : List Fn := [addFn [],
  { name := "oopsk", params := [⟨"env", kEnv, false⟩, ⟨"x", kSmall, false⟩], result := some .integral,
    body := [.cond (.prim .lt [.var "x", .val (.int 50)]) [.ret (.var "x")] [.panic (.record "Oops" [])]] },
  { name := "readk", params := [⟨"env", kEnv, false⟩, ⟨"x", kSmall, false⟩], result := some .integral,
    body := [.ret (.gateway "read" [])] }]

/-- `g: t = f(k = 1)`, then `rest`. -/
def fxProg (f : String) (t : Ty) (rest : List Stmt) : Program where
  fns := fxFns ++ [
    { name := "main", params := [], result := some .integral
      body := .decl "g" t (.val (.closure f (.record "KEnv" [("k", .int 1)]))) :: rest }]
  gateways := [{ name := "read", params := [], result := .integral }]
  main := "main"

/-- `return g(arg)`, the call naming the effects of `t`. -/
def fxRet (t : Ty) (arg : Int) : List Stmt := [.ret (Expr.callThrough t (.var "g") [.val (.int arg)])]

-- the inferred effects: `addk` pure and raising nothing, `oopsk` the payload `Oops`, `readk` impure
#guard summariesClosed (fxProg "addk" fxPure (fxRet fxPure 1))
#guard ((summaries (fxProg "addk" fxPure (fxRet fxPure 1))).get "oopsk").names == ["Oops"]
#guard ((summaries (fxProg "addk" fxPure (fxRet fxPure 1))).get "readk").impure
#guard !((summaries (fxProg "addk" fxPure (fxRet fxPure 1))).get "addk").impure
-- created at a type its effects fit (R-11-FNTYPE-2)
#guard accepts (fxProg "addk" fxPure (fxRet fxPure 1))
#guard accepts (fxProg "oopsk" fxOops (fxRet fxOops 1))
#guard accepts (fxProg "oopsk" fxAny (fxRet fxAny 1))
#guard accepts (fxProg "readk" fxImpure (fxRet fxImpure 1))
-- pure and `panics none` fit every type: a smaller set fits a larger
#guard accepts (fxProg "addk" fxOops (fxRet fxOops 1)) && accepts (fxProg "addk" fxImpure (fxRet fxImpure 1))
-- `E_FUNCTION_EFFECTS`: a panicking function at a `panics none` type, an impure one at a pure type
#guard !accepts (fxProg "oopsk" fxPure (fxRet fxPure 1))
#guard !accepts (fxProg "readk" fxPure (fxRet fxPure 1))
#guard !accepts (fxProg "readk" fxOops (fxRet fxOops 1))
-- a value of one function type where another is expected: its effects must fit (R-11-FNTYPE-2)
#guard accepts (fxProg "oopsk" fxOops (.decl "h" fxAny (.var "g") :: fxRet fxOops 1))
#guard !accepts (fxProg "oopsk" fxAny (.decl "h" fxOops (.var "g") :: fxRet fxAny 1))
#guard !accepts (fxProg "addk" fxPure (.decl "h" fxImpure (.var "g") ::
  .decl "h2" fxPure (.var "h") :: fxRet fxPure 1))
-- a call names effects its value's type fits: wider is allowed, narrower is not (R-11-FNTYPE-3)
#guard accepts (fxProg "oopsk" fxOops (fxRet fxAny 1))
#guard !accepts (fxProg "oopsk" fxOops (fxRet fxPure 1))
-- the run: `Oops` escapes the call
#guard match (run (fxProg "oopsk" fxOops (fxRet fxOops 60))).outcome with
  | .panicked (.user (.record "Oops" [])) => true | _ => false
-- evaluation checks the closure against the effects the call names: a program `Check` rejects
-- for creating `oopsk` at `panics none` is stuck at the call, the state T1 excludes
#guard match (run (fxProg "oopsk" fxPure (fxRet fxPure 1))).outcome with
  | .stuck _ => true | _ => false

/-- `try y = g(arg) when …; return y`, with the handlers `hs` and a default `y = 0`. -/
def fxTry (t : Ty) (arg : Int) (hs : List Catch) : Program :=
  fxProg "oopsk" t [.decl "y" .integral (.val (.int 0)),
    .try [.assign "y" (Expr.callThrough t (.var "g") [.val (.int arg)])] (hs.map fun c => (c, "e", [])),
    .ret (.var "y")]

def ambientCatches : List Catch := [.group .stackExhausted, .group .allocationFailure]

-- a call through a `panics Oops` value needs `when Oops` (and the ambient groups), no more
#guard accepts (fxTry fxOops 60 (.payload "Oops" :: ambientCatches))
#guard !accepts (fxTry fxOops 60 ambientCatches)
#guard match (run (fxTry fxOops 60 (.payload "Oops" :: ambientCatches))).outcome with
  | .returned (some (.int 0)) => true | _ => false
#guard match (run (fxTry fxOops 7 (.payload "Oops" :: ambientCatches))).outcome with
  | .returned (some (.int 7)) => true | _ => false
-- `panics any` is an open set: only `when others` covers it (R-15-TRY-8)
#guard !accepts (fxTry fxAny 60 (.payload "Oops" :: ambientCatches))
#guard accepts (fxTry fxAny 60 [.others])
-- a value of a `panics none` type contributes only the ambient groups
#guard accepts (fxProg "addk" fxPure [.decl "y" .integral (.val (.int 0)),
    .try [.assign "y" (Expr.callThrough fxPure (.var "g") [.val (.int 3)])]
      (ambientCatches.map fun c => (c, "e", [])),
    .ret (.var "y")])

/-! ## The trip-count rule (R-10-INVARIANT-1, finding #451)

`for i in 1..10` accumulating `total = total + step` into `total: T`, as `forRange` translates it:
`if 1 <= 10 { i = 1; while TRUE { total = total + step; if 10 - 1 < i exit; i = i + 1 } }`.
The loop completes at most 9 iterations past the exit test, so `total` stays in `0 + 10 * step`. -/

def countedSum (t : Ty) (step : Int) : Program :=
  let loop : List Stmt := [
    .assign "total" (.prim .add [.var "total", .val (.int step)]),
    .cond (.prim .lt [.prim .sub [.val (.int 10), .val (.int 1)], .var "i"]) [.exit] [],
    .assign "i" (.prim .add [.var "i", .val (.int 1)])]
  let body : List Stmt := [
    .decl "total" t (.val (.int 0)),
    .cond (.prim .le [.val (.int 1), .val (.int 10)])
      [.decl "i" (.range "" 1 10 [] []) (.val (.int 1)), .while (.val (.bool true)) [] loop] [],
    .ret (.var "total")]
  { fns := [{ name := "main", params := [], result := some t, body := body }], main := "main" }

-- proven by the trip count: `total` is at most `10 * 1` in `Small` (0..100); without the rule the
-- head would forget `total` to `0..100`, and `total + 1` would not fit
#guard provenProgram (countedSum kSmall 1)
#guard match (run (countedSum kSmall 1)).outcome with
  | .returned (some (.int 10)) => true | _ => false
-- `10 * 7 = 70` fits, `10 * 11 = 110` does not
#guard provenProgram (countedSum kSmall 7)
#guard !provenProgram (countedSum kSmall 11)
-- a type too small for the trip count
#guard !provenProgram (countedSum (.range "Tiny" 0 5 [] []) 1)

/-! ### Descending loops, subtraction and the least count (R-10-INVARIANT-1, finding #483)

`for i in 1..10 [step -1]` accumulating `total = total + step` or `total = total - step` from
`init`, as `forRange` translates it (descending: `i = 10`, `if i < 1 + 1 exit`, `i = i - 1`), with
`extra` at the top of the body, then `x: res = total`. With no `exit` of the loop the update runs
exactly 10 times, so `total` ends at `init + 10 * step` (`init - 10 * step`): the spec's own
`for i in 1..10` adding `1` gives `10..10`. -/

def countedProg (t : Ty) (init : Int) (down sub : Bool) (step : Int) (extra : List Stmt) (res : Ty) : Program :=
  let upd := Stmt.assign "total" (.prim (if sub then .sub else .add) [.var "total", .val (.int step)])
  let test := if down then Stmt.cond (.prim .lt [.var "i", .prim .add [.val (.int 1), .val (.int 1)]]) [.exit] []
    else .cond (.prim .lt [.prim .sub [.val (.int 10), .val (.int 1)], .var "i"]) [.exit] []
  let incr := if down then Stmt.assign "i" (.prim .sub [.var "i", .val (.int 1)])
    else .assign "i" (.prim .add [.var "i", .val (.int 1)])
  let body : List Stmt := [
    .decl "total" t (.val (.int init)),
    .cond (.prim .le [.val (.int 1), .val (.int 10)])
      [.decl "i" (.range "" 1 10 [] []) (.val (.int (if down then 10 else 1))),
       .while (.val (.bool true)) [] (extra ++ [upd, test, incr])] [],
    -- `x: res = res(total)`: the explicit conversion of R-02-SUBTYPE_ASSIGN-2 is the binding of an
    -- integer intermediate (`Integral`, the courier), range-checked there; `total` itself does not
    -- fit a range of another name (R-02-COUNT-8)
    .decl "x" res (.prim .add [.var "total", .val (.int 0)]),
    .ret (.var "x")]
  { fns := [{ name := "main", params := [], result := some res, body := body }], main := "main" }

-- the finding's repro: the descending `countedSum`, proven by the trip count
#guard provenProgram (countedProg kSmall 0 true false 1 [] kSmall)
#guard match (run (countedProg kSmall 0 true false 1 [] kSmall)).outcome with
  | .returned (some (.int 10)) => true | _ => false
#guard provenProgram (countedProg kSmall 0 true false 7 [] kSmall)
#guard !provenProgram (countedProg kSmall 0 true false 11 [] kSmall)
-- `total = total - step` from 100: `100 - 10 * 7 = 30` fits `Small`, `100 - 10 * 11` does not
#guard provenProgram (countedProg kSmall 100 false true 7 [] kSmall)
#guard match (run (countedProg kSmall 100 false true 7 [] kSmall)).outcome with
  | .returned (some (.int 30)) => true | _ => false
#guard !provenProgram (countedProg kSmall 100 false true 11 [] kSmall)
#guard provenProgram (countedProg kSmall 100 true true 7 [] kSmall)
#guard !provenProgram (countedProg kSmall 100 true true 11 [] kSmall)
-- the least count: `for i in 1..10` adding `1` ends at exactly `10..10` (R-10-INVARIANT-1)
def kTen : Ty := .range "Ten" 10 10 [] []
#guard provenProgram (countedProg kSmall 0 false false 1 [] kTen)
#guard match (run (countedProg kSmall 0 false false 1 [] kTen)).outcome with
  | .returned (some (.int 10)) => true | _ => false
-- descending adding `2`: `20..20`; subtracting `3` from 100: `70..70`
#guard provenProgram (countedProg kSmall 0 true false 2 [] (.range "Twenty" 20 20 [] []))
#guard provenProgram (countedProg kSmall 100 false true 3 [] (.range "Seventy" 70 70 [] []))
#guard provenProgram (countedProg kSmall 100 true true 3 [] (.range "Seventy" 70 70 [] []))
#guard !provenProgram (countedProg kSmall 100 true true 3 [] (.range "Seventy1" 71 71 [] []))
-- the #484 repro: an `exit when` in the body makes the least count 0, so `total >= 10` is not
-- proven, though the run ends at 10 (the `exit when` never fires)
def exitWhen : Stmt := .cond (.prim .lt [.val (.int 100), .var "total"]) [.exit] []
#guard provenProgram (countedProg kSmall 0 false false 1 [exitWhen] kSmall)
#guard !provenProgram (countedProg kSmall 0 false false 1 [exitWhen] kTen)
#guard match (run (countedProg kSmall 0 false false 1 [exitWhen] kTen)).outcome with
  | .returned (some (.int 10)) => true | _ => false
-- a nested loop's `exit` is its own: the least count still holds
def innerExit : Stmt := .while (.val (.bool true)) [] [.exit]
#guard provenProgram (countedProg kSmall 0 false false 1 [innerExit] kTen)

/-! ### `for` over a collection, counted (R-10-INVARIANT-1, finding #483)

`forEach` in `translate.go` counts `for x in c`: the collection (a parameter that is not
`mutable` directly, anything else through a copy `src`), the hidden iterator, and a hidden
counter `k` whose test leaves after `count` iterations; the `NONE` arm is unreachable (a panic,
so the loop leaves by its test alone). The trip count is then the one R-10-INVARIANT-1
specifies (`forEachSpec`): a `require count(c) <= N` or `>= M` of the function, else
`0..MAX_LENGTH` and 0, whatever else the analysis knows of `count(c)` (a literal's length). -/

/-- The counted loop over `src`: iterated directly when it is a variable `c` and `copy` is false
(a parameter that is not `mutable`), else through the copy `src ++ n`. -/
def forCounted (n : String) (ct et : Ty) (src : Expr) (x : String) (body : List Stmt)
    (copy : Bool := false) : List Stmt :=
  let c : String := match src, copy with
    | .var v, false => v
    | _, _ => "src" ++ n
  let cnt := Expr.prim .count [.var c]
  (if c == "src" ++ n then [Stmt.decl ("src" ++ n) ct src] else []) ++
  [.decl ("it" ++ n) (.iter et) (.prim .iterOf [.var c]),
   .decl ("item" ++ n) (.opt et) (.val .none),
   .cond (.prim .le [.val (.int 1), cnt]) [
     .decl ("k" ++ n) (.range "" 1 4294967296 [] []) (.val (.int 1)),
     .while (.val (.bool true)) [] [
       .loanCall ("next" ++ n) [.loan ("it" ++ n), .loan ("item" ++ n)],
       .case (.var ("item" ++ n)) [(.none, [.panic (.val (.str "unreachable"))]), (.some x, body)],
       .cond (.prim .lt [.prim .sub [cnt, .val (.int 1)], .var ("k" ++ n)]) [.exit] [],
       .assign ("k" ++ n) (.prim .add [.var ("k" ++ n), .val (.int 1)])]] []]

/-- `tally(xs)` counts the elements of `xs` into `n: Small` and returns it as `res` (the elements
are `Integral`: the proof layer knows nothing of an iterator's elements, #448). -/
def tallyProg (reqs : List Expr) (res : Ty) (extra : List Stmt := []) : Program where
  fns := [nextFn "1" .integral,
    { name := "tally", params := [⟨"xs", .list .integral, false⟩], result := some res, require := reqs,
      body := [.decl "n" kSmall (.val (.int 0))] ++
        forCounted "1" (.list .integral) .integral (.var "xs") "x"
          (extra ++ [.assign "n" (.prim .add [.var "n", .val (.int 1)])]) ++
          -- `return res(n)`: a conversion binds an integer intermediate (R-02-COUNT-8)
          [.ret (.prim .add [.var "n", .val (.int 0)])] },
    { name := "main", params := [], result := some res,
      body := [.ret (.call "tally" [.val (.list [.int 5, .int 6, .int 7])])] }]
  main := "main"

def kAtLeast : Ty := .range "AtLeast" 3 100 [] []
def reqLo : Expr := .prim .le [.val (.int 3), .prim .count [.var "xs"]]
def reqHi : Expr := .prim .le [.prim .count [.var "xs"], .val (.int 100)]
-- `require count(xs) <= 100` bounds the tally to `0..100`; `>= 3` too makes it at least 3
#guard accepts (tallyProg [reqLo, reqHi] kAtLeast) && Deloan.cleanB (tallyProg [reqLo, reqHi] kAtLeast)
#guard provenProgram (tallyProg [reqLo, reqHi] kAtLeast)
#guard match (run (tallyProg [reqLo, reqHi] kAtLeast)).outcome with
  | .returned (some (.int 3)) => true | _ => false
#guard provenProgram (tallyProg [reqHi] kSmall)
#guard !provenProgram (tallyProg [reqHi] kAtLeast)
-- with no upper bound the count may be `MAX_LENGTH`
#guard !provenProgram (tallyProg [reqLo] kAtLeast)
-- an `exit when` in the body: the least count is 0
#guard !provenProgram (tallyProg [reqLo, reqHi] kAtLeast
  [.cond (.prim .lt [.val (.int 100), .var "n"]) [.exit] []])
#guard provenProgram (tallyProg [reqLo, reqHi] kSmall [.cond (.prim .lt [.val (.int 100), .var "n"]) [.exit] []])

/-- `for x in ys` over a local `ys = [5, 6, 7]`, tallied into `n: Small`. The trip-count rule of
R-10-INVARIANT-1 takes the trip count from a `require` only, here none: `n` may reach
`MAX_LENGTH` by that rule alone. The accumulator against the length (finding #1332) relates `n`
to `count(ys)`, which the analysis knows is `3`, so the program is proven (it runs to 3). -/
def literalTally : Program where
  fns := [nextFn "1" .integral,
    { name := "main", params := [], result := some kSmall,
      body := [.decl "n" kSmall (.val (.int 0)),
        .decl "ys" (.list .integral) (.val (.list [.int 5, .int 6, .int 7]))] ++
        forCounted "1" (.list .integral) .integral (.var "ys") "x"
          [.assign "n" (.prim .add [.var "n", .val (.int 1)])] (copy := true) ++ [.ret (.var "n")] }]
  main := "main"
#guard accepts literalTally && Deloan.cleanB literalTally
#guard provenProgram literalTally
#guard match (run literalTally).outcome with
  | .returned (some (.int 3)) => true | _ => false
-- the same tally through a copy of the parameter (a `mutable` one, say): the trip-count rule's
-- `require` no longer names the iterated collection, but the copy has the parameter's length, and
-- `n` is at most that length, which `require count(xs) <= 100` bounds
def copiedTally : Program :=
  let p := tallyProg [reqLo, reqHi] kSmall
  { p with fns := p.fns.map fun f => if f.name == "tally" then
      { f with body := ([.decl "n" kSmall (.val (.int 0))] ++
        forCounted "1" (.list .integral) .integral (.var "xs") "x"
          [.assign "n" (.prim .add [.var "n", .val (.int 1)])] (copy := true) ++ [.ret (.var "n")]) } else f }
#guard accepts copiedTally
#guard provenProgram copiedTally
-- without the length the tally is not bounded: the counter is within `count(ys)`, which is any length
def unboundedTally : Program :=
  let p := tallyProg [] kSmall
  p
#guard !provenProgram unboundedTally

/-- An accumulator against the length of what is iterated (finding #1332): `n` grows by `inc` per
element (when `cond`, only for an element below zero), the result `n` against `count(xs)`, which
`require count(xs) <= 100` bounds. The increment times the length bounds `n` where the counter
and accumulator facts hold at every iteration and the length is known to be non-negative. -/
def kBig : Ty := .range "Big" 0 1000 [] []
def tallyEns (inc : Int) (ens : Expr) (cond : Bool := false) : Program :=
  let p := tallyProg [reqHi] kBig
  { p with fns := p.fns.map fun f => if f.name == "tally" then
      { f with ensure := [ens], body := ([.decl "n" kBig (.val (.int 0))] ++
        forCounted "1" (.list .integral) .integral (.var "xs") "x"
          (let up := Stmt.assign "n" (.prim .add [.var "n", .val (.int inc)])
           if cond then [.cond (.prim .lt [.var "x", .val (.int 0)]) [up] []] else [up]) ++
        [.ret (.prim .add [.var "n", .val (.int 0)])]) } else f }
def resLeCount : Expr := .prim .le [.var "result", .prim .count [.var "xs"]]
def resLe2Count : Expr := .prim .le [.var "result", .prim .mul [.val (.int 2), .prim .count [.var "xs"]]]
#guard provenProgram (tallyEns 1 resLeCount)
#guard provenProgram (tallyEns 1 resLeCount (cond := true))
#guard !provenProgram (tallyEns 2 resLeCount)
#guard provenProgram (tallyEns 2 resLe2Count)

/-- `for x in c` over a bounded source of capacity `cap` (`BoundedList(T, cap)`, R-17-BOUNDED-2,
finding #880): the copy and counter of `forCounted`, then after the count test the capacity panic
`if cap - 1 < k panic` and the counted test `cap - 1 < k` (`boundedForm`). -/
def forBounded (n : String) (ct et : Ty) (src : Expr) (x : String) (cap : Int) (body : List Stmt) :
    List Stmt :=
  let c := "src" ++ n
  let k := "k" ++ n
  let cnt := Expr.prim .count [.var c]
  [.decl c ct src,
   .decl ("it" ++ n) (.iter et) (.prim .iterOf [.var c]),
   .decl ("item" ++ n) (.opt et) (.val .none),
   .cond (.prim .le [.val (.int 1), cnt]) [
     .decl k (.range "" 1 4294967296 [] []) (.val (.int 1)),
     .while (.val (.bool true)) [] [
       .loanCall ("next" ++ n) [.loan ("it" ++ n), .loan ("item" ++ n)],
       .case (.var ("item" ++ n)) [(.none, [.panic (.val (.str "unreachable"))]), (.some x, body)],
       .cond (.prim .lt [.prim .sub [cnt, .val (.int 1)], .var k]) [.exit] [],
       .cond (.prim .lt [.val (.int (cap - 1)), .var k]) [.panic (.val (.str "capacity"))] [],
       .cond (.prim .lt [.val (.int (cap - 1)), .var k]) [.exit] [],
       .assign k (.prim .add [.var k, .val (.int 1)])]] []]

/-- The tally of `literalTally` over a bounded copy of capacity `cap`: counted by `cap`, so `n`
stays in `0..cap`. -/
def boundedTally (cap : Int) : Program where
  fns := [nextFn "1" .integral,
    { name := "main", params := [], result := some kSmall,
      body := [.decl "n" kSmall (.val (.int 0)),
        .decl "ys" (.list .integral) (.val (.list [.int 5, .int 6, .int 7]))] ++
        forBounded "1" (.list .integral) .integral (.var "ys") "x" cap
          [.assign "n" (.prim .add [.var "n", .val (.int 1)])] ++ [.ret (.var "n")] }]
  main := "main"
-- capacity 100 bounds the tally to `0..100`; capacity 101 does not
#guard accepts (boundedTally 100) && Deloan.cleanB (boundedTally 100)
#guard provenProgram (boundedTally 100)
#guard provenProgram (boundedTally 3)
#guard !provenProgram (boundedTally 101)
#guard match proveProgram (boundedTally 101) with
  | .error m => m == "main: E_UNPROVEN: RangeOverflow at assignment to n: computed 1..101 against 0..100"
  | .ok () => false
-- it runs to the count, the capacity panic never reached
#guard match (run (boundedTally 100)).outcome with
  | .returned (some (.int 3)) => true | _ => false
-- the counted test alone, without the capacity panic, is not the bounded form: `MAX_LENGTH` trips
#guard !boundedForm [.cond (.prim .lt [.prim .sub [.prim .count [.var "c"], .val (.int 1)], .var "k"]) [.exit] []] 99
#guard boundedForm [.cond (.prim .lt [.prim .sub [.prim .count [.var "c"], .val (.int 1)], .var "k"]) [.exit] [],
  .cond (.prim .lt [.val (.int 99), .var "k"]) [.panic (.val (.str "capacity"))] []] 99
#guard !boundedForm [.cond (.prim .lt [.prim .sub [.prim .count [.var "c"], .val (.int 1)], .var "k"]) [.exit] [],
  .cond (.prim .lt [.val (.int 98), .var "k"]) [.panic (.val (.str "capacity"))] []] 99

/-- A bounded collection held in a group field (`order.lines` of `type Lines is BoundedList(Line,
8)`, R-17-BOUNDED-2, finding #2660): bravac's proof translation states its capacity after the
binding of the parameter as the dead guard `if cap < count(order.lines) panic`; its else branch
narrows the field's length (`narrowCollectionField`), so `count(order.lines)` binds to `0..8`. -/
def orderTy : Ty := .record "Order" [("lines", .list .integral)]
def kTally : Ty := .range "Tally" 0 8 [] []
def fieldCapacity (guard : List Stmt) : Program where
  fns := [
    { name := "direct", params := [⟨"order", orderTy, false⟩], result := some kTally,
      body := guard ++ [.decl "tally" kTally (.prim .count [.field (.var "order") "lines"]),
        .ret (.var "tally")] },
    { name := "main", params := [], result := some kTally,
      body := [.ret (.call "direct" [.val (.record "Order" [("lines", .list [.int 1, .int 2])])])] }]
  main := "main"
def capacityGuard (cap : Int) : List Stmt :=
  [.cond (.prim .lt [.val (.int cap), .prim .count [.field (.var "order") "lines"]])
    [.panic (.val (.str "capacity"))] []]
#guard accepts (fieldCapacity (capacityGuard 8))
#guard provenProgram (fieldCapacity (capacityGuard 8))
-- without the guard the field is any list; a capacity past the range does not fit it
#guard !provenProgram (fieldCapacity [])
#guard match proveProgram (fieldCapacity (capacityGuard 9)) with
  | .error m => m == "direct: E_UNPROVEN: RangeOverflow at declaration of tally: computed 0..9 against 0..8"
  | .ok () => false
#guard match (run (fieldCapacity (capacityGuard 8))).outcome with
  | .returned (some (.int 2)) => true | _ => false

/-! ### Single precision (R-02-FLOAT-1, R-02-FLOAT-ROUNDING, finding #479) -/

/-- `type Coordinate is digits 6 -1e38..1e38` (bounds rounded inward to binary32) and a
binary64 `type Wide is digits 15 -1e38..1e38`. -/
def coordinate : Ty := .float "Coordinate" 6 (-(1.0e38 : Float32).toFloat).toBits (1.0e38 : Float32).toFloat.toBits []
-- the binary32 value nearest `1e38` is below it: rounding to nearest is inward here
#guard (1.0e38 : Float32).toFloat < 1.0e38
def wide : Ty := .float "Wide" 15 (fb (-1.0e38)) (fb 1.0e38) []

/-- The binary32 value nearest 0.1 (`0x3DCCCCCD`), as binary64 bits. -/
def tenth32 : UInt64 := (Float32.ofBits 0x3DCCCCCD).toFloat.toBits
#guard tenth32 == 0x3FB99999A0000000

/-- `x: Coordinate = 0.1` holds the binary32 value nearest 0.1; the binary64 one is not a
binary32 value, so a `single` literal with its bits is rejected (R-02-NAMEDNUM-5). -/
def coordTenth (b : UInt64) : Program := mainOnly [.decl "x" coordinate (.val (.flt .single b)), .ret (.var "x")] (some coordinate)
#guard accepts (coordTenth tenth32) && provenProgram (coordTenth tenth32)
#guard !accepts (coordTenth (fb 0.1))
#guard match (run (coordTenth tenth32)).outcome with
  | .returned (some (.flt .single b)) => b == tenth32 | _ => false

/-- `x + y` and `x * y` on two `Coordinate`s are rounded once to binary32: the result is the
hardware's `float` result (`0.1f + 0.2f`, `0.1f * 0.1f`), not the binary64 one. -/
def coordOp (op : Prim) (a b : UInt64) : Program :=
  mainOnly [.ret (.prim op [.val (.flt .single a), .val (.flt .single b)])] (some coordinate)
def fifth32 : UInt64 := (Float32.ofBits 0x3E4CCCCD).toFloat.toBits
#guard match (run (coordOp .add tenth32 fifth32)).outcome with
  | .returned (some (.flt .single b)) =>
      b == (Float32.ofBits 0x3DCCCCCD + Float32.ofBits 0x3E4CCCCD).toFloat.toBits &&
      b != (Float.ofBits tenth32 + Float.ofBits fifth32).toBits
  | _ => false
#guard match (run (coordOp .mul tenth32 tenth32)).outcome with
  | .returned (some (.flt .single b)) => b == (Float32.ofBits 0x3DCCCCCD * Float32.ofBits 0x3DCCCCCD).toFloat.toBits
  | _ => false
#guard fltMul .single tenth32 tenth32 != fltMul .double tenth32 tenth32

/-- The formats are not mixed: a binary32 operand and a binary64 one is a type error, and a
binary64 value does not bind to a binary32 type. -/
def mixed : Program where
  fns := [{ name := "f", params := [⟨"x", coordinate, false⟩, ⟨"y", wide, false⟩], result := some wide,
            body := [.ret (.prim .add [.var "x", .var "y"])] },
          { name := "main", params := [], result := some wide,
            body := [.ret (.call "f" [.val (.flt .single tenth32), .val (dv 1.0)])] }]
  main := "main"
#guard !accepts mixed
#guard !accepts (mainOnly [.decl "x" coordinate (.val (dv 1.0)), .ret (.var "x")] (some coordinate))

-- The ceiling is the format's (R-02-FLOAT-CEILING): `x * x` of a `Coordinate` overflows
-- binary32 and is `E_FLOAT_CEILING`; of a `Wide` (binary64) it stays finite. At run time the
-- binary32 product of the largest binary32 value by itself is `+∞`.
#guard (proofReason (floatSquare coordinate)).startsWith "f: E_FLOAT_CEILING"
#guard !(proofReason (floatSquare wide)).startsWith "f: E_FLOAT_CEILING"
#guard fltMul .single (fltMaxBits .single) (fltMaxBits .single) == 0x7FF0000000000000
#guard fltMul .double (fltMaxBits .single) (fltMaxBits .single) != 0x7FF0000000000000

/-! ### Float intervals (R-00-VERIFY-7, R-02-FLOAT-INF, finding #480) -/

-- the review's `x + x`: `Unit` (0.0..1.0) doubled lies in 0.0..2.0, inside `Pixel`
#guard (proofReason floatSum) == "proven"

/-- `f(x: src) return dst is return e(x)`, called with `arg`. -/
def floatFn (src dst : Ty) (e : Expr) (arg : Float := 0.5) : Program where
  fns := [{ name := "f", params := [⟨"x", src, false⟩], result := some dst, body := [.ret e] },
          { name := "main", params := [], result := some dst,
            body := [.ret (.call "f" [.val (tlit src arg)])] }]
  main := "main"

/-- `type Two is digits 6 0.0..2.0`, `type Half is digits 6 0.25..0.75`. -/
def two : Ty := .float "Two" 6 (fb 0.0) (fb 2.0) []
def half : Ty := .float "Half" 6 (fb 0.25) (fb 0.75) []

-- `x + x` of a `Unit` fits `Two` but not `Unit`; the run agrees on `x = 0.75`
#guard provenProgram (floatFn unit two (.prim .add [.var "x", .var "x"]))
#guard !provenProgram (floatFn unit unit (.prim .add [.var "x", .var "x"]))
#guard match (run (floatFn unit unit (.prim .add [.var "x", .var "x"]) 0.75)).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false
-- `x * 0.5 + 0.25` of a `Unit` lies in `0.25..0.75`; `x - 0.5`, `-x`, `x / 2.0` are tracked too
#guard provenProgram (floatFn unit half
  (.prim .add [.prim .mul [.var "x", .val (sv 0.5)], .val (sv 0.25)]))
#guard provenProgram (floatFn unit pixel (.prim .sub [.var "x", .val (sv 0.5)]))
#guard provenProgram (floatFn unit pixel (.prim .neg [.var "x"]))
#guard provenProgram (floatFn unit unit (.prim .quot [.var "x", .val (sv 2.0)]))
#guard !provenProgram (floatFn unit unit (.prim .quot [.var "x", .val (sv 0.5)]))
-- `Math.abs(x)` of a float (finding #1045, `libAbsWhy`): the interval of `|x|`; a `Pixel`'s is
-- `0..8192`, a `Unit`'s is its own, and neither fits a `Unit` unless it already lies in it
#guard provesOnly (floatFn pixel pixel (.opaque (some pixel) [.var "x"] libAbsWhy false none false 0 false false))
#guard !provesOnly (floatFn pixel unit (.opaque (some pixel) [.var "x"] libAbsWhy false none false 0 false false))
#guard provesOnly (floatFn unit unit (.opaque (some unit) [.var "x"] libAbsWhy false none false 0 false false))
#guard provesOnly (floatFn pixel pixel
  (.prim .sub [.opaque (some pixel) [.var "x"] libAbsWhy false none false 0 false false,
               .opaque (some pixel) [.var "x"] libAbsWhy false none false 0 false false]))

/-! The reduction of a point of a circle (finding #2635 item 3, `modReduceWhy`): the sum `h + d`
of an `HourOfDay` (`0..23`) is the term `.opaque (some HourOfDay) [h + d] modReduceWhy …` whose
operand is read by its interval. Inside the residues the reduction is the sum itself (`h` in `6..10`
plus one fits `Morning`, `6..11`); an interval inside one period is shifted back (`23 + 1` is `0`,
`0 - 1` is `23`); anything else, a sum across the cut with a range of starts, is the residues whole
and fits no narrower arc. -/
def hourTy : Ty := .range "HourOfDay" 0 23 [] []
def modSum (src dst : Ty) (op : Prim) (d : Int) : Program where
  fns := [{ name := "f", params := [⟨"h", src, false⟩], result := some dst,
            body := [.ret (.opaque (some hourTy) [.prim op [.var "h", .val (.int d)]] modReduceWhy true none
              false 1 false false)] }]
  main := "f"
def hoursOf (lo hi : Int) : Ty := .range s!"Hours{lo}to{hi}" lo hi [] []
#guard provesOnly (modSum (hoursOf 6 10) (hoursOf 6 11) .add 1)
#guard !provesOnly (modSum (hoursOf 6 10) (hoursOf 6 10) .add 1)
#guard provesOnly (modSum hourTy hourTy .add 1)
#guard !provesOnly (modSum hourTy (hoursOf 6 11) .add 1)
#guard provesOnly (modSum (hoursOf 23 23) (hoursOf 0 0) .add 1)
#guard !provesOnly (modSum (hoursOf 22 23) (hoursOf 0 0) .add 1)
#guard provesOnly (modSum (hoursOf 0 0) (hoursOf 23 23) .sub 1)
#guard provesOnly (modSum (hoursOf 20 22) (hoursOf 0 2) .add 28)
#guard !provesOnly (modSum (hoursOf 20 22) (hoursOf 0 1) .add 28)
-- an operation on a circle is as pure as its operands (`isModularWhy`, R-02-MOD-3)
#guard PureCall.pureE [] (.opaque (some hourTy) [.var "x"] modReduceWhy true none false 1 false false)
#guard PureCall.pureE [] (.opaque (some hourTy) [.var "x"] modAheadWhy true none false 0 false false)
#guard !PureCall.pureE [] (.opaque (some hourTy) [.var "x"] "an f-string" true none false 0 false false)
#guard !PureCall.pureE [] (.opaque (some hourTy) [.call "g" [.var "x"]] modReduceWhy true none false 1 false false)

/-- `if lo <= x and x < hi then y: Unit = Unit(x)`: comparisons narrow a float variable (the
conversion binds a float intermediate, `x + 0.0`: `Pixel` does not fit `Unit`, R-02-SUBTYPE_ASSIGN-5). -/
def floatGuard (lo hi : Float) : Program where
  fns := [{ name := "f", params := [⟨"x", pixel, false⟩], result := some unit,
            body := [.cond (.prim .and [.prim .le [.val (sv lo), .var "x"], .prim .lt [.var "x", .val (sv hi)]])
              [.decl "y" unit (.prim .add [.var "x", .val (sv 0.0)]), .ret (.var "y")] [.ret (.val (sv 0.0))]] },
          { name := "main", params := [], result := some unit,
            body := [.ret (.call "f" [.val (sv 0.5)])] }]
  main := "main"
#guard provenProgram (floatGuard 0.0 1.0) && !provenProgram (floatGuard (-1.0) 1.0)
  && !provenProgram (floatGuard 0.0 2.0)
#guard match (run (floatGuard 0.0 1.0)).outcome with
  | .returned (some (.flt .single b)) => b == fb 0.5 | _ => false
-- the review's `if x < 1.0 then y: Unit = x` needs the lower bound as well
#guard (proofReason (floatGuard (-1.0) 1.0)).startsWith "f: E_UNPROVEN: RangeOverflow"

-- the ceiling is exact for the intervals: `x * x` of `Pixel` (8192² = 2^26) is finite,
-- of a binary32 type up to `2^64` it is not (`2^128` overflows binary32)
def big32 : Ty := .float "Big" 6 (fb (-18446744073709551616.0)) (fb 18446744073709551616.0) []
#guard !(proofReason (floatSquare pixel)).startsWith "f: E_FLOAT_CEILING"
#guard (proofReason (floatSquare big32)).startsWith "f: E_FLOAT_CEILING"

/-! ### Nominal ranges (R-02-COUNT-8, R-02-COUNT-16, R-02-SUBTYPE_ASSIGN-1 … -4)

`type Minute is 0..59` and `type Second is 0..59` are distinct types; `type Early is Minute 0..29`
widens implicitly to `Minute`, never the other way round; `Integral` (an arithmetic intermediate,
`count`, an anonymous range) is the courier into every integer type. -/

def tMinute : Ty := .range "Minute" 0 59 [] []
def tSecond : Ty := .range "Second" 0 59 [] []
def tEarly : Ty := .range "Early" 0 29 ["Minute"] []
def tLate : Ty := .range "Late" 30 59 ["Minute"] []

/-- `m: from = 5; x: to = m; return 0`. -/
def bindAs (src dst : Ty) (e : Expr := .var "m") : Program where
  fns := [{ name := "main", params := [], result := some .integral
            body := [.decl "m" src (.val (.int 5)), .decl "x" dst e, .ret (.val (.int 0))] }]
  main := "main"

#guard fits tMinute tMinute && !fits tMinute tSecond && !fits tSecond tMinute
#guard fits tEarly tMinute && !fits tMinute tEarly && !fits tEarly tLate
#guard fits tMinute .integral && fits .integral tSecond && fits (.range "" 0 59 [] []) tSecond
#guard accepts (bindAs tMinute tMinute)
-- identical bounds, different names: rejected
#guard !accepts (bindAs tMinute tSecond)
-- narrower → wider in one chain: implicit (R-02-SUBTYPE_ASSIGN-1)
#guard accepts (bindAs tEarly tMinute) && provenProgram (bindAs tEarly tMinute)
-- wider → narrower and siblings: explicit only (R-02-SUBTYPE_ASSIGN-2, R-02-SUBTYPE_ASSIGN-3)
#guard !accepts (bindAs tMinute tEarly) && !accepts (bindAs tEarly tLate)
-- through `Integral`, the courier: `Second(m)` is the binding of an integer intermediate
#guard provenProgram (bindAs tMinute tSecond (.prim .add [.var "m", .val (.int 0)]))
-- a parameter takes the same rule (R-02-COUNT-16: any integer type passes to `Integral`)
def passAs (param : Ty) : Program where
  fns := [{ name := "f", params := [⟨"p", param, false⟩], result := some .integral, body := [.ret (.var "p")] },
          { name := "main", params := [], result := some .integral
            body := [.decl "m" tEarly (.val (.int 5)), .ret (.call "f" [.var "m"])] }]
  main := "main"
#guard accepts (passAs .integral) && accepts (passAs tMinute) && accepts (passAs tEarly)
#guard !accepts (passAs tSecond) && !accepts (passAs tLate)

-- `delta` and `digits` types are nominal along their own chains (R-02-SUBTYPE_ASSIGN-5); an
-- intermediate (the empty name) fits any of its places or format
def tPrice : Ty := .decimal "Price" 2 0 100000 []
def tCost : Ty := .decimal "Cost" 2 0 100000 []
def tFee : Ty := .decimal "Fee" 2 0 1000 ["Price"]
#guard fits tFee tPrice && !fits tPrice tFee && !fits tPrice tCost && fits (.decimal "" 2 0 0 []) tCost
#guard !fits (.decimal "" 1 0 0 []) tCost
def tLen : Ty := .float "Len" 6 0 0 []
def tWid : Ty := .float "Wid" 6 0 0 []
def tGap : Ty := .float "Gap" 6 0 0 ["Len"]
#guard fits tGap tLen && !fits tLen tGap && !fits tLen tWid && fits (.float "" 6 0 0 []) tWid
#guard !fits (.float "" 15 0 0 []) tWid

/-! ### Ranges with excluded intervals: `CodePoint` and glyph subsets (R-02-EXCEPT-1, R-02-CODE-2) -/

/-- `c: CodePoint = n`, returned: a surrogate is no code point (R-02-CODE-2), so binding one
raises `RangeOverflow` like a value outside the bounds (R-02-CODE-3). -/
def cpBind (n : Int) : Program := mainOnly [.decl "c" codePointTy (.val (.int n)), .ret (.var "c")] codePointTy
#guard accepts (cpBind 0xD800)
#guard match (run (cpBind 0xD800)).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false
#guard match (run (cpBind 0xDFFF)).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false
#guard match (run (cpBind 0xE000)).outcome with
  | .returned (some (.int 0xE000)) => true | _ => false
#guard match (run (cpBind 0xD7FF)).outcome with
  | .returned (some (.int 0xD7FF)) => true | _ => false
-- the proof layer: a constant beside the hole is proven, one in it is not
#guard proofReason (cpBind 0xE000) == "proven"
#guard (proofReason (cpBind 0xD800)).startsWith "main: E_UNPROVEN: RangeOverflow"

/-- `type Digit is "0".."9" except "5"`: a glyph subset of `CodePoint` (R-02-SUBSET-1), the range
`48..57` without `53`, widening to `CodePoint`. -/
def tDigit : Ty := .range "Digit" 48 57 ["CodePoint"] [(53, 53)]
def digitBind (n : Int) : Program :=
  mainOnly [.decl "d" tDigit (.val (.int n)), .decl "c" codePointTy (.var "d"), .ret (.var "c")] codePointTy
#guard accepts (digitBind 52)
#guard match (run (digitBind 52)).outcome with
  | .returned (some (.int 52)) => true | _ => false
#guard match (run (digitBind 53)).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false
#guard proofReason (digitBind 54) == "proven"
#guard (proofReason (digitBind 53)).startsWith "main: E_UNPROVEN"
#guard fits tDigit codePointTy && !fits codePointTy tDigit

/-- A string's code points are values of `CodePoint` (a Lean `Char` is never a surrogate), so a
loop binding each to `CodePoint` is proven (the abstraction `ofTy codePointTy`). -/
def strCodePoints : Program :=
  mainOnly (forIn "3" codePointTy (.prim .cpList [.val (.str "a\uE000z")]) "c"
    [.decl "k" codePointTy (.var "c")])
#guard proofReason strCodePoints == "proven"

/-- A text built from a literal and a non-literal code point (`"line" & LineFeed`) is a
`List(CodePoint)` again: `cpList` keeps `CodePoint`'s excluded surrogates through the join
(finding #1520). -/
def strBuild : Program :=
  mainOnly [.decl "s" stringTy (.prim .concat [.prim .cpList [.val (.str "line")],
    .prim .append [.prim .cpList [.val (.str "a")],
      .opaque (some codePointTy) [] "a code point constant" true none false 0 false false]]) ]
#guard proofReason strBuild == "proven"

/-! ### Relational facts (`RelDom`, finding #701)

The stdlib patterns: `Duration."+"` requires `a.us + b.us <= SPAN` and computes
`a.us + b.us`; `"-"` requires `a.us >= b.us` and computes `a.us - b.us`; a parser keeps
`i <= j` and `j <= n` and computes `j - i`, `n - i`. -/
section RelDomEx
open Core.Proof Core.Proof.RelDom

def rSpan : Int := 1000
def rAus : Expr := .field (.var "a") "us"
def rBus : Expr := .field (.var "b") "us"
def rBox : Box := fun x =>
  if x == ("a", ["us"]) || x == ("b", ["us"]) then Itv.range 0 rSpan
  else if x == ("n", []) then Itv.range 0 100 else Itv.range 1 100
def rSum : Expr := .prim .add [rAus, rBus]
def rDiff : Expr := .prim .sub [rAus, rBus]

-- `require a.us + b.us <= SPAN`: the sum lies in `0..SPAN`, not the intervals' `0..2*SPAN`
#guard relItv default (factsOf default (.prim .le [rSum, .val (.int rSpan)])) rBox rSum == Itv.range 0 rSpan
#guard relItv default [] rBox rSum == Itv.range 0 (2 * rSpan)
-- `require a.us >= b.us` (`b.us <= a.us`): the difference is `0..SPAN`, not `-SPAN..SPAN`
#guard relItv default (factsOf default (.prim .le [rBus, rAus])) rBox rDiff == Itv.range 0 rSpan
#guard relItv default [] rBox rDiff == Itv.range (-rSpan) rSpan
-- `i <= j`: `j - i` is `0..99`; with `j <= n` too, `n - i` by the chain `i <= j <= n`
def rIJ : Expr := .prim .le [.var "i", .var "j"]
def rJN : Expr := .prim .le [.var "j", .var "n"]
#guard relItv default (factsOf default rIJ) rBox (.prim .sub [.var "j", .var "i"]) == Itv.range 0 99
#guard (relItv default (factsOf default (.prim .and [rIJ, rJN])) rBox (.prim .sub [.var "n", .var "i"])).lo == some 0
#guard (relItv default (factsOf default rIJ) rBox (.prim .sub [.var "n", .var "i"])).lo == some (-100)
-- `i < j` as `not (j <= i)`; then `k = i + 1` keeps `k <= j` (`assignFacts`)
#guard relItv default (factsOf default (.prim .not [.prim .le [.var "j", .var "i"]])) rBox
    (.prim .sub [.var "j", .var "i"]) == Itv.range 1 99
#guard (relItv default (assignFacts default "k" (.prim .add [.var "i", .val (.int 1)]) (factsOf default (.prim .lt [.var "i", .var "j"])))
    rBox (.prim .sub [.var "j", .var "k"])).lo == some 0
-- reassigning `i` kills the facts over it: `j - i` is back to its intervals
#guard relItv default (assignFacts default "i" (.var "n") (factsOf default rIJ)) rBox (.prim .sub [.var "j", .var "i"]) ==
    relItv default [] rBox (.prim .sub [.var "j", .var "i"])
-- an assignment to `a` kills the facts over its field `a.us`
#guard (kill "a" (factsOf default (.prim .le [rSum, .val (.int rSpan)]))).length == 0
-- a non-linear condition yields no fact
#guard factsOf default (.prim .le [.prim .quot [rAus, rBus], .val (.int 3)]) == []

/-! The full analysis consults the facts (`proveProgram`): a `require` at the function's entry
and an `if` condition in each branch produce them (`condFacts`), and a declaration, an
assignment or a return meets an integer value with its relational interval (`relMeet`). -/
def rSpanTy : Ty := .range "Span" 0 rSpan [] []
def rDur : Ty := .record "Duration" [("us", rSpanTy)]
def rIdx : Ty := .range "Idx" 1 100 [] []
def rCount : Ty := .range "Count" 0 99 [] []

/-- `Duration."+"`: the sum of the units under a `require` over it. -/
def relPlus (req : List Expr) (e : Expr) : Program where
  fns := [{ name := "plus"
            params := [{ name := "a", ty := rDur }, { name := "b", ty := rDur }]
            result := some rSpanTy
            require := req
            body := [.ret e] }]
  main := "plus"
#guard provenProgram (relPlus [.prim .le [rSum, .val (.int rSpan)]] rSum)
-- without the `require` the sum is `0..2*SPAN`
#guard !provenProgram (relPlus [] rSum)
-- `"-"`: `require a.us >= b.us` (`not (a.us < b.us)`) keeps `a.us - b.us` in `0..SPAN`
#guard provenProgram (relPlus [.prim .not [.prim .lt [rAus, rBus]]] rDiff)
#guard !provenProgram (relPlus [.prim .not [.prim .lt [rBus, rAus]]] rDiff)

/-- `Duration."*"` (finding #875): `require a.us * n <= SPAN` bounds the product atom
`a.us * n` (`mulA`), whose factors' intervals alone give `0..100*SPAN`. -/
def relTimes (req : List Expr) (e : Expr) (asg : List Stmt := []) : Program where
  fns := [{ name := "times"
            params := [{ name := "a", ty := rDur }, { name := "n", ty := rIdx }]
            result := some rSpanTy
            require := req
            body := asg ++ [.ret e] }]
  main := "times"
def rProd : Expr := .prim .mul [rAus, .var "n"]
def rProdReq : List Expr := [.prim .le [rProd, .val (.int rSpan)]]
#guard provenProgram (relTimes rProdReq rProd)
#guard !provenProgram (relTimes [] rProd)
-- the product of other atoms is another atom
#guard !provenProgram (relTimes rProdReq (.prim .mul [rBus, .var "n"]))
-- a declaration of the product keeps the fact (`eqFacts`), a reassigned factor drops it
#guard provenProgram (relTimes rProdReq (.var "p") [.decl "p" rSpanTy rProd])
#guard !provenProgram (relTimes rProdReq rProd [.assign "n" (.val (.int 100))])
-- the product atom and its factors
#guard mulDec (mulA ("a", ["us"]) ("n", [])) == some (("a", ["us"]), ("n", []))
#guard mentionsA "n" (mulA ("a", ["us"]) ("n", [])) && mentionsA "a" (mulA ("a", ["us"]) ("n", []))
#guard linOf default rProd == some (.atom (mulA ("a", ["us"]) ("n", [])))
#guard atomOf (.field (.var "a") mulF) == none

/-- A parser's `i <= j`: `j - i` is a `Count` in the branch where the condition holds. -/
def relGap (c : Expr) (thenB : List Stmt) : Program where
  fns := [{ name := "gap"
            params := [{ name := "i", ty := rIdx }, { name := "j", ty := rIdx }]
            result := some rCount
            body := [.cond c thenB [.ret (.val (.int 0))]] }]
  main := "gap"
def rJmI : Expr := .prim .sub [.var "j", .var "i"]
#guard provenProgram (relGap rIJ [.ret rJmI])
-- a declaration and an assignment consult the facts too
#guard provenProgram (relGap rIJ [.decl "n" rCount rJmI, .ret (.var "n")])
#guard provenProgram (relGap rIJ [.decl "n" rCount (.val (.int 0)), .assign "n" rJmI, .ret (.var "n")])
-- `i < j`, `not (j < i)`, and the `else` branch of `j < i`
#guard provenProgram (relGap (.prim .lt [.var "i", .var "j"]) [.ret rJmI])
#guard provenProgram (relGap (.prim .not [.prim .lt [.var "j", .var "i"]]) [.ret rJmI])
def relGapElse : Program where
  fns := [{ name := "gap"
            params := [{ name := "i", ty := rIdx }, { name := "j", ty := rIdx }]
            result := some rCount
            body := [.cond (.prim .lt [.var "j", .var "i"]) [.ret (.val (.int 0))] [.ret rJmI]] }]
  main := "gap"
#guard provenProgram relGapElse
-- the wrong direction proves nothing: `j <= i` leaves `j - i` in `-99..0`
#guard !provenProgram (relGap (.prim .le [.var "j", .var "i"]) [.ret rJmI])
#guard (proofReason (relGap (.prim .le [.var "j", .var "i"]) [.ret rJmI])).startsWith "gap: E_UNPROVEN"
-- an `if` over a float yields no fact (its atoms are not known numbers): `numAV` rejects `flt`
#guard condFacts default [("x", .float "F" 15 0 0 [], .flt .double 0 0), ("y", .float "F" 15 0 0 [], .flt .double 0 0)]
    (.prim .le [.var "x", .var "y"]) true == []
#guard (condFacts default [("i", rIdx, topOf rIdx), ("j", rIdx, topOf rIdx)] rIJ true).length == 1

/-! A declaration or an assignment adds `x = e` (`eqFacts`); a `while` body knows the loop
condition's facts; an `if` one branch of which alone falls through keeps that branch's facts
(`Flow.condJoin`: the `exit when` and early-`return` pattern). -/
def relBody (body : List Stmt) : Program where
  fns := [{ name := "gap"
            params := [{ name := "i", ty := rIdx }, { name := "j", ty := rIdx }]
            result := some rCount
            body := body }]
  main := "gap"
def rK1 : Expr := .prim .add [.var "i", .val (.int 1)]
-- `k = i + 1` with `i < j`: `j - k` is a `Count`, `k - j` is not
#guard provenProgram (relBody [.cond (.prim .lt [.var "i", .var "j"])
    [.decl "k" rIdx rK1, .ret (.prim .sub [.var "j", .var "k"])] [.ret (.val (.int 0))]])
#guard !provenProgram (relBody [.cond (.prim .lt [.var "i", .var "j"])
    [.decl "k" rIdx rK1, .ret (.prim .sub [.var "k", .var "j"])] [.ret (.val (.int 0))]])
#guard (eqFacts default "k" rK1 (topOf rIdx)).length == 2
#guard eqFacts default "i" rK1 (topOf rIdx) == []
-- `while k < j`: the body's `j - k` is a `Count`; `k - j` is not
def relLoop (d : Expr) : Program := relBody
  [.decl "k" rIdx (.var "i"),
   .while (.prim .lt [.var "k", .var "j"]) [] [.decl "d" rCount d, .assign "k" (.prim .add [.var "k", .val (.int 1)])],
   .ret (.val (.int 0))]
#guard provenProgram (relLoop (.prim .sub [.var "j", .var "k"]))
#guard !provenProgram (relLoop (.prim .sub [.var "k", .var "j"]))
-- `if j < i then return 0 end if; return j - i`; not when both branches fall through
#guard provenProgram (relBody [.cond (.prim .lt [.var "j", .var "i"]) [.ret (.val (.int 0))] [], .ret rJmI])
#guard !provenProgram (relBody [.cond (.prim .lt [.var "j", .var "i"]) [] [], .ret rJmI])
#guard !provenProgram (relBody [.cond (.prim .lt [.var "j", .var "i"]) [] [.ret (.val (.int 0))], .ret rJmI])

/-! Facts in nested arithmetic, loop invariants and exits, and infeasible branches
(finding #701): `aexpr` meets every primitive application with the facts in scope, a loop's
invariants hold in its body and, with its failed condition, after a loop left by it alone,
and an `if` branch whose facts contradict each other is not taken (`refineF`). -/
-- `Duration(us => a.us + b.us)`: the sum nested in a record literal
def relRec (req : List Expr) : Program where
  fns := [{ name := "plus"
            params := [{ name := "a", ty := rDur }, { name := "b", ty := rDur }]
            result := some rDur
            require := req
            body := [.ret (.record "Duration" [("us", rSum)])] }]
  main := "plus"
#guard provenProgram (relRec [.prim .le [rSum, .val (.int rSpan)]])
#guard !provenProgram (relRec [])
-- `if SPAN < a.us + b.us then return a.us - b.us`: infeasible under the `require`
def relInf (req : List Expr) : Program where
  fns := [{ name := "plus"
            params := [{ name := "a", ty := rDur }, { name := "b", ty := rDur }]
            result := some rSpanTy
            require := req
            body := [.cond (.prim .lt [.val (.int rSpan), rSum]) [.ret rDiff] [], .ret (.val (.int 0))] }]
  main := "plus"
#guard provenProgram (relInf [.prim .le [rSum, .val (.int rSpan)]])
#guard !provenProgram (relInf [])
-- after `while k < j` left by its condition, `k - j` is a `Count`; not with an `exit`
def relAfter (extra : List Stmt) : Program := relBody
  [.decl "k" rIdx (.var "i"),
   .while (.prim .lt [.var "k", .var "j"]) [] (extra ++ [.assign "k" (.prim .add [.var "k", .val (.int 1)])]),
   .ret (.prim .sub [.var "k", .var "j"])]
#guard provenProgram (relAfter [])
#guard !provenProgram (relAfter [.cond (.prim .lt [.val (.int 49), .var "k"]) [.exit] []])
-- an invariant `k <= n` bounds `n - k` in the body
def rMid : Ty := .range "Mid" 50 99 [] []
def relInv (invs : List Expr) : Program where
  fns := [{ name := "inv"
            params := [{ name := "n", ty := rMid }]
            result := some rCount
            body := [.decl "c" rCount (.val (.int 0)), .decl "k" rCount (.val (.int 0)),
              .while (.prim .lt [.var "c", .val (.int 40)]) invs
                [.decl "d" rCount (.prim .sub [.var "n", .var "k"]), .assign "k" (.var "c"),
                 .assign "c" (.prim .add [.var "c", .val (.int 1)])],
              .ret (.val (.int 0))] }]
  main := "inv"
#guard provenProgram (relInv [.prim .le [.var "k", .var "n"]])
#guard !provenProgram (relInv [])

/-! Lengths, products by a literal on the right, and the left operand of `and` / `or`
(finding #756): `count(xs)` of a variable is an atom (its interval is the list's length), a
subscript `xs[k]` is in range when the facts give `1 <= k` and `k - count(xs) <= 0`
(`relSubscript`), `a * 2` is linear, and the right operand of `and` (`or`) knows the facts of
the left one true (false). -/
def rList : Ty := .list rIdx
def rCnt : Expr := .prim .count [.var "xs"]
def rAt : Expr := .prim .index [.var "xs", .var "k"]
def relSub (c : Expr) : Program where
  fns := [{ name := "at"
            params := [{ name := "xs", ty := rList }, { name := "k", ty := rIdx }]
            result := some rIdx
            body := [.cond c [.ret rAt] [], .ret (.val (.int 1))] }]
  main := "at"
#guard factsOf default (.prim .le [.var "k", rCnt]) ==
  [⟨0, [(("k", []), 1), (("xs", [countF]), -1)]⟩]
#guard provenProgram (relSub (.prim .le [.var "k", rCnt]))
#guard provenProgram (relSub (.prim .not [.prim .lt [rCnt, .var "k"]]))
#guard !provenProgram (relSub (.prim .le [.var "k", .prim .add [rCnt, .val (.int 1)]]))
#guard !provenProgram (relSub (.val (.bool true)))
/-! A slice's bounds `sliceCheck(xs, a, b)` (R-17-LIST-13) by the facts (`relSlice`): `xs[k..k]`
under `k <= count(xs)`, the empty `xs[k + 1..k]`; not `xs[k..k + 1]`, nor `xs[k + 2..k]`
(`a <= b + 1`), nor without the fact. -/
def relSl (c : Expr) (a b : Expr) : Program where
  fns := [{ name := "sl"
            params := [{ name := "xs", ty := rList }, { name := "k", ty := rIdx }]
            result := some rIdx
            body := [.cond c [.cond (.prim .sliceCheck [.var "xs", a, b]) [.ret (.val (.int 2))] []] [],
              .ret (.val (.int 1))] }]
  main := "sl"
def rSlK1 : Expr := .prim .add [.var "k", .val (.int 1)]
#guard provenProgram (relSl (.prim .le [.var "k", rCnt]) (.var "k") (.var "k"))
#guard provenProgram (relSl (.prim .le [.var "k", rCnt]) rSlK1 (.var "k"))
#guard provenProgram (relSl (.prim .le [.var "k", rCnt]) (.val (.int 1)) (.var "k"))
#guard !provenProgram (relSl (.prim .le [.var "k", rCnt]) (.var "k") rSlK1)
#guard !provenProgram (relSl (.prim .le [.var "k", rCnt]) (.prim .add [.var "k", .val (.int 2)]) (.var "k"))
#guard !provenProgram (relSl (.val (.bool true)) (.var "k") (.var "k"))
-- by intervals alone: the empty slice `xs[1..0]` of any list
#guard provenProgram (relSl (.val (.bool true)) (.val (.int 1)) (.val (.int 0)))

/-! The length of a field path is an atom too (finding #814 (c)): `count(b.xs)` is
`(b, [xs, countF])`, so a require over it proves the subscript `b.xs[1]`. -/
def rBag : Ty := .record "Bag" [("xs", rList)]
def rFieldSub (req : List Expr) : Program where
  fns := [{ name := "first"
            params := [{ name := "b", ty := rBag }]
            require := req
            result := some rIdx
            body := [.ret (.prim .index [.field (.var "b") "xs", .val (.int 1)])] }]
  main := "first"
#guard atomOf (.prim .count [.field (.var "b") "xs"]) == some ("b", ["xs", countF])
#guard atomOf (.prim .count [.call "f" []]) == none
#guard provenProgram (rFieldSub [.prim .le [.val (.int 1), .prim .count [.field (.var "b") "xs"]]])
#guard !provenProgram (rFieldSub [])
-- `k <= count(xs) and xs[k] == 1`: the subscript knows the left operand; `or` the other way
def rEq1 : Expr := .prim .eq [rAt, .val (.int 1)]
def relTest (c : Expr) : Program where
  fns := [{ name := "test"
            params := [{ name := "xs", ty := rList }, { name := "k", ty := rIdx }]
            result := some rIdx
            body := [.cond c [.ret (.val (.int 2))] [], .ret (.val (.int 1))] }]
  main := "test"
#guard provenProgram (relTest (.prim .and [.prim .le [.var "k", rCnt], rEq1]))
#guard provenProgram (relTest (.prim .or [.prim .lt [rCnt, .var "k"], rEq1]))
#guard !provenProgram (relTest (.prim .or [.prim .le [.var "k", rCnt], rEq1]))
#guard !provenProgram (relTest (.prim .and [rEq1, .prim .le [.var "k", rCnt]]))
-- `require i * 2 <= SPAN`: the product with the literal on the right is linear
def relMulR (req : List Expr) : Program where
  fns := [{ name := "twice"
            params := [{ name := "a", ty := rDur }]
            result := some rSpanTy
            require := req
            body := [.ret (.prim .mul [rAus, .val (.int 2)])] }]
  main := "twice"
#guard provenProgram (relMulR [.prim .le [.prim .mul [rAus, .val (.int 2)], .val (.int rSpan)]])
#guard !provenProgram (relMulR [])
/-! `xs = append(xs, v)` keeps the facts over `count(xs)`, shifted by the new element
(`growFacts`, finding #756): under `require k <= count(xs)`, after the append `xs[k + 1]` is in
range, `xs[k + 2]` is not proven. -/
def relGrow (c : Expr) (d : Int) : Program where
  fns := [{ name := "grow"
            params := [{ name := "xs", ty := rList }, { name := "k", ty := rIdx }]
            result := some rIdx
            body := [.decl "ys" rList (.var "xs"),
              .cond c [.assign "ys" (.prim .append [.var "ys", .val (.int 1)]),
                .ret (.prim .index [.var "ys", .prim .add [.var "k", .val (.int d)]])] [],
              .ret (.val (.int 1))] }]
  main := "grow"
def rCntY : Expr := .prim .count [.var "ys"]
#guard growFacts "xs" [⟨0, [(("k", []), 1), (("xs", [countF]), -1)]⟩, ⟨0, [(("xs", []), 1)]⟩] ==
  [⟨1, [(("k", []), 1), (("xs", [countF]), -1)]⟩]
#guard provenProgram (relGrow (.prim .le [.var "k", rCntY]) 1)
#guard !provenProgram (relGrow (.prim .le [.var "k", rCntY]) 2)
#guard !provenProgram (relGrow (.val (.bool true)) 1)
/-! An element update keeps the facts over the length (`sameLenFacts`); the join of two
falling branches keeps the facts both hold (`factsMeet`). -/
#guard sameLenFacts "xs" [⟨0, [(("k", []), 1), (("xs", [countF]), -1)]⟩, ⟨0, [(("xs", []), 1)]⟩] ==
  [⟨0, [(("k", []), 1), (("xs", [countF]), -1)]⟩]
#guard RelDom.factsMeet [⟨0, [(("k", []), 1)]⟩, ⟨1, [(("j", []), 1)]⟩] [⟨1, [(("j", []), 1)]⟩] ==
  [⟨1, [(("j", []), 1)]⟩]
#guard RelDom.factsMeet [⟨0, [(("k", []), 1)]⟩] [⟨1, [(("k", []), 1)]⟩] == []
/-! A list a loop only grows keeps its entry length as a lower bound at the head (`loopHead0`,
finding #820): `cs = [1]` appended to under an `if` in the loop still has `cs[1]` in range after
it. Reassigning `cs` in the body, or lending it, havocs it; `cs[2]` is not proven. -/
def relLoopGrow (step : List Stmt) (d : Int) : Program where
  fns := [{ name := "pick"
            params := [{ name := "k", ty := rIdx }, { name := "n", ty := rIdx }]
            result := some rIdx
            body := [.decl "cs" rList (.val (.list [.int 1])),
              .while (.prim .lt [.var "k", .var "n"]) []
                [.cond (.prim .lt [.var "n", .val (.int 50)]) step []],
              .ret (.prim .index [.var "cs", .val (.int d)])] }]
  main := "pick"
def rGrowCs : List Stmt := [.assign "cs" (.prim .append [.var "cs", .val (.int 2)])]
#guard growSet (rGrowCs ++ [.assign "k" (.val (.int 1))]) == ["cs"]
#guard growSet [.assign "cs" (.val (.list []))] == []
#guard provenProgram (relLoopGrow rGrowCs 1)
#guard !provenProgram (relLoopGrow rGrowCs 2)
#guard !provenProgram (relLoopGrow (rGrowCs ++ [.assign "cs" (.val (.list []))]) 1)
/-! A loop invariant on entry is proven from the facts in scope (`provenF`, finding #774):
`a <= k` right after `k = a`, which the intervals of `a` and `k` (both `0..1000`) cannot show. -/
def rInvTy : Ty := .range "R" 0 1000 [] []
def relInvEntry (inv : Expr) : Program where
  fns := [{ name := "entry"
            params := [{ name := "a", ty := rInvTy }]
            result := some rInvTy
            body := [.decl "k" rInvTy (.var "a"),
              .while (.prim .lt [.var "k", .val (.int 10)]) [inv] [.exit],
              .ret (.var "k")] }]
  main := "entry"
#guard provenProgram (relInvEntry (.prim .le [.var "a", .var "k"]))
#guard !provenProgram (relInvEntry (.prim .lt [.var "a", .var "k"]))
/-! `k = k + c` shifts the facts over `k` (`shiftFacts`, finding #777), and an invariant after an
iteration is proven from the facts of the state the iteration ends in (`provenF` on `outerF`):
`a <= k` survives `k = k + 1`; `k = k - 1` loses it. -/
def relInvStep (c : Expr) (step : Expr) : Program where
  fns := [{ name := "step"
            params := [{ name := "a", ty := rInvTy }]
            result := some rInvTy
            body := [.decl "k" rInvTy (.var "a"),
              .while c [.prim .le [.var "a", .var "k"]] [.assign "k" step],
              .ret (.var "k")] }]
  main := "step"
#guard shiftFacts "k" 1 [⟨0, [(("a", []), 1), (("k", []), -1)]⟩, ⟨0, [(("k", ["f"]), 1)]⟩] ==
  [⟨1, [(("a", []), 1), (("k", []), -1)]⟩]
#guard provenProgram (relInvStep (.prim .lt [.var "k", .val (.int 10)]) (.prim .add [.var "k", .val (.int 1)]))
#guard !provenProgram (relInvStep (.prim .lt [.val (.int 5), .var "k"]) (.prim .sub [.var "k", .val (.int 1)]))
/-! A callee's `require` from the caller's facts (`proveRequiresAt`, finding #779): `need(i, j)`
requires `a <= b`; the caller's `if i <= j` gives the fact `i - j <= 0`, which the renaming
`a ↦ i`, `b ↦ j` makes refute `a > b`. The other branch, or an argument that is not a variable,
proves nothing. -/
def relReqAt (c : Expr) (x : Expr) (req : Expr := .prim .le [.var "a", .var "b"]) : Program where
  fns := [{ name := "need"
            params := [{ name := "a", ty := rInvTy }, { name := "b", ty := rInvTy }]
            result := some rInvTy
            require := [req]
            body := [.ret (.prim .sub [.var "b", .var "a"])] },
          { name := "use"
            params := [{ name := "i", ty := rInvTy }, { name := "j", ty := rInvTy }]
            result := some rInvTy
            body := [.cond c [.ret (.call "need" [x, .var "j"])] [], .ret (.val (.int 0))] }]
  main := "use"
#guard renFacts [("a", "i", rInvTy), ("b", "j", rInvTy)] [⟨1, [(("a", []), 1), (("b", []), -1)]⟩, ⟨0, [(("c", []), 1)]⟩] ==
  [⟨1, [(("i", []), 1), (("j", []), -1)]⟩]
#guard provenProgram (relReqAt (.prim .le [.var "i", .var "j"]) (.var "i"))
#guard !provenProgram (relReqAt (.prim .le [.var "j", .var "i"]) (.var "i"))
#guard !provenProgram (relReqAt (.prim .le [.var "i", .var "j"]) (.prim .add [.var "i", .val (.int 0)]))
-- a conjunction holds when each operand does (`reqAt`)
#guard provenProgram (relReqAt (.prim .le [.var "i", .var "j"]) (.var "i")
  (.prim .and [.prim .le [.val (.int 0), .var "a"], .prim .le [.var "a", .var "b"]]))
#guard !provenProgram (relReqAt (.prim .le [.var "i", .var "j"]) (.var "i")
  (.prim .and [.prim .le [.val (.int 1), .var "a"], .prim .le [.var "a", .var "b"]]))
/-! A call's `ensure` at the binding of its result (`callFacts`, finding #804): `low(a)` ensures
`result <= a`; at `k = low(i)` the fact `k - i <= 0` proves `need(k, i)`'s `require a <= b`. An
`ensure` that does not relate them, or an argument that is not a variable, proves nothing. -/
def relEns (ens : Expr) (arg : Expr) : Program where
  fns := [{ name := "low", params := [{ name := "a", ty := rInvTy }], result := some rInvTy
            ensure := [ens], body := [.decl "t" rInvTy (.val (.int 0)), .ret (.var "t")] },
          { name := "need"
            params := [{ name := "a", ty := rInvTy }, { name := "b", ty := rInvTy }]
            result := some rInvTy
            require := [.prim .le [.var "a", .var "b"]]
            body := [.ret (.prim .sub [.var "b", .var "a"])] },
          { name := "use", params := [{ name := "i", ty := rInvTy }], result := some rInvTy
            body := [.decl "k" rInvTy (.call "low" [arg]), .ret (.call "need" [.var "k", .var "i"])] }]
  main := "use"
#guard provenProgram (relEns (.prim .le [.var "result", .var "a"]) (.var "i"))
#guard !provenProgram (relEns (.prim .le [.var "result", .val (.int 1000)]) (.var "i"))
#guard !provenProgram (relEns (.prim .le [.var "result", .var "a"]) (.prim .add [.var "i", .val (.int 0)]))
#guard callFacts (relEns (.prim .le [.var "result", .var "a"]) (.var "i")) "k" (.call "low" [.var "i"]) != []
#guard callFacts (relEns (.prim .le [.var "result", .var "a"]) (.var "i")) "i" (.call "low" [.var "i"]) == []

/-- A pure call is an atom of the facts (findings #814, #819, `callAtom`, `PureCall.pure_det`):
under `if sz(i) < 1000`, `return sz(i) + 1` fits `R`. Not when `sz` takes a gateway step (no
atom: two calls may differ), nor when the guard is over `sz(j)`. -/
def callAtomProg (szBody : Expr) (g : String) : Program where
  fns := [{ name := "sz", params := [{ name := "a", ty := rInvTy }], result := some rInvTy
            body := [.ret szBody] },
          { name := "use", params := [{ name := "i", ty := rInvTy }, { name := "j", ty := rInvTy }]
            result := some rInvTy
            body := [.cond (.prim .lt [.call "sz" [.var g], .val (.int 1000)])
                [.ret (.prim .add [.call "sz" [.var "i"], .val (.int 1)])] [],
              .ret (.val (.int 0))] }]
  gateways := [{ name := "g", params := [], result := rInvTy }]
  main := "use"
#guard provenProgram (callAtomProg (.var "a") "i")
#guard !provenProgram (callAtomProg (.gateway "g" []) "i")
#guard !provenProgram (callAtomProg (.var "a") "j")
#guard linOf (callAtomProg (.var "a") "i") (.call "sz" [.var "i"]) == some (.atom ("sz", [callF, "i"]))
#guard linOf (callAtomProg (.gateway "g" []) "i") (.call "sz" [.var "i"]) == none
#guard mentionsA "i" ("sz", [callF, "i"]) && !mentionsA "j" ("sz", [callF, "i"])

/-- A callee's `ensure` holds at every occurrence of its call atom (`atomEns`, `callEns`,
finding #814 item 3): `sz` ensures `result < 1000`, so under the condition `0 <= sz(i)` (which
evaluated the call) `return sz(i) + 1` fits `R`. Not when `sz` ensures nothing. -/
def ensAtomProg (ens : List Expr) : Program where
  fns := [{ name := "sz", params := [{ name := "a", ty := rInvTy }], result := some rInvTy
            ensure := ens, body := [.decl "t" rInvTy (.val (.int 5)), .ret (.var "t")] },
          { name := "use", params := [{ name := "i", ty := rInvTy }], result := some rInvTy
            body := [.cond (.prim .le [.val (.int 0), .call "sz" [.var "i"]])
                [.ret (.prim .add [.call "sz" [.var "i"], .val (.int 1)])] [],
              .ret (.val (.int 0))] }]
  main := "use"
#guard provenProgram (ensAtomProg [.prim .lt [.var "result", .val (.int 1000)]])
#guard !provenProgram (ensAtomProg [])
#guard atomEns (ensAtomProg [.prim .lt [.var "result", .val (.int 1000)]]) ("sz", [callF, "i"]) ==
  [⟨-999, [(("sz", [callF, "i"]), 1)]⟩]

/-- A callee's `ensure` over a parameter holds at its call atom with the parameter renamed to the
argument variable (`atomEns`, finding #814 (c)(2), R-11-PARAM): `sz` ensures `result <= a`, so
under `0 <= sz(i)` the difference `i - sz(i)` is no negative and fits `R`. Not when `sz` assigns
`a` (the parameter then need not hold the argument), nor when it ensures `result <= 1000`. -/
def ensParamProg (ens : List Expr) (asg : Bool) : Program where
  fns := [{ name := "sz", params := [{ name := "a", ty := rInvTy }], result := some rInvTy
            ensure := ens,
            body := (if asg then [.assign "a" (.val (.int 0))] else []) ++
              [.decl "t" rInvTy (.val (.int 0)), .ret (.var "t")] },
          { name := "use", params := [{ name := "i", ty := rInvTy }], result := some rInvTy
            body := [.cond (.prim .le [.val (.int 0), .call "sz" [.var "i"]])
                [.ret (.prim .sub [.var "i", .call "sz" [.var "i"]])] [],
              .ret (.val (.int 0))] }]
  main := "use"
#guard provenProgram (ensParamProg [.prim .le [.var "result", .var "a"]] false)
#guard !provenProgram (ensParamProg [.prim .le [.var "result", .var "a"]] true)
#guard !provenProgram (ensParamProg [.prim .le [.var "result", .val (.int 1000)]] false)
#guard (atomEns (ensParamProg [.prim .le [.var "result", .var "a"]] false) ("sz", [callF, "i"])).length == 1
#guard atomEns (ensParamProg [.prim .le [.var "result", .var "a"]] true) ("sz", [callF, "i"]) == []

/-- `l == r` in an `ensure` (finding #814 (c)(3)): proven at `return e` from `result = e`
(`retFacts`, `eqSplit`) and taken true at a call atom (`condF` `.eq`): `idf` ensures
`result == a`, so under the guard `0 <= idf(i)` the difference `i - idf(i)` is 0 and fits `R`. Not when `idf` returns 0 (its `ensure`
fails), nor without the `ensure` over a body `a * a` outside the linear fragment (no body fact,
`bodyFacts`; the difference may be negative). -/
def eqEnsProg (ens : List Expr) (body : Expr) : Program where
  fns := [{ name := "idf", params := [{ name := "a", ty := rInvTy }], result := some rInvTy
            ensure := ens, body := [.ret body] },
          { name := "use", params := [{ name := "i", ty := rInvTy }], result := some rInvTy
            body := [.cond (.prim .le [.val (.int 0), .call "idf" [.var "i"]])
                [.ret (.prim .sub [.var "i", .call "idf" [.var "i"]])] [],
              .ret (.val (.int 0))] }]
  main := "use"
#guard provenProgram (eqEnsProg [.prim .eq [.var "result", .var "a"]] (.var "a"))
#guard !provenProgram (eqEnsProg [.prim .eq [.var "result", .var "a"]] (.val (.int 0)))
#guard !provenProgram (eqEnsProg [] (.prim .mul [.var "a", .var "a"]))
#guard (condF default (.prim .eq [.var "i", .var "j"]) true).length == 2
#guard condF default (.prim .eq [.var "i", .var "j"]) false == []
#guard (retFacts default [("a", rInvTy, topOf rInvTy)] rInvTy (.var "a")).length == 2
#guard retFacts default [("a", rInvTy, topOf rInvTy)] .boolean (.var "a") == []

/-- A call atom in a callee's `require` renames to the caller's arguments (`renAtom`, `renArg`,
findings #814, #819): `need(k)` requires `sz(k) < 1000`, which the guard `sz(i) < 1000` gives
at `need(i)`; a Boolean call atom (`callAtomB`) reads 1 for `TRUE`, so the guard `small(i)`
discharges `needb(i)`'s `require small(k)`. Not when the guard is over `j`. -/
def renAtomProg (g : String) : Program where
  fns := [{ name := "sz", params := [{ name := "a", ty := rInvTy }], result := some rInvTy
            body := [.ret (.var "a")] },
          { name := "need", params := [{ name := "k", ty := rInvTy }], result := some rInvTy
            require := [.prim .lt [.call "sz" [.var "k"], .val (.int 1000)]]
            body := [.ret (.prim .add [.call "sz" [.var "k"], .val (.int 1)])] },
          { name := "small", params := [{ name := "a", ty := rInvTy }], result := some .boolean
            body := [.cond (.prim .lt [.var "a", .val (.int 10)]) [.ret (.val (.bool true))] [],
              .ret (.val (.bool false))] },
          { name := "needb", params := [{ name := "k", ty := rInvTy }], result := some rInvTy
            require := [.call "small" [.var "k"]], body := [.ret (.var "k")] },
          { name := "use", params := [{ name := "i", ty := rInvTy }, { name := "j", ty := rInvTy }]
            result := some rInvTy
            body := [.cond (.prim .lt [.call "sz" [.var g], .val (.int 1000)])
                [.ret (.call "need" [.var "i"])] [],
              .cond (.call "small" [.var g]) [.ret (.call "needb" [.var "i"])] [],
              .ret (.val (.int 0))] }]
  main := "use"
#guard provenProgram (renAtomProg "i")
#guard !provenProgram (renAtomProg "j")
#guard renAtom [("k", "i", rInvTy)] ("sz", [callF, "k"]) == some ("sz", [callF, "i"])
#guard renAtom [("k", "i", .float "F" 15 0 0 [])] ("sz", [callF, "k"]) == none
-- a length at a field path of a record parameter renames to the argument's (#814 (c)(2))
#guard renAtom [("b", "c", .record "Bag" [("xs", .list .integral)])] ("b", ["xs", countF]) ==
  some ("c", ["xs", countF])
#guard renAtom [("b", "c", .record "Bag" [("n", .integral)])] ("b", ["n", countF]) == none
#guard condF (renAtomProg "i") (.call "small" [.var "i"]) true ==
  [(Lin.atom ("small", [callF, "i"])).sub (.const 1), ((Lin.atom ("small", [callF, "i"])).sub (.const 1)).scale (-1)]
#guard Ty.confId (.record "D" [("us", rInvTy)]) && Ty.confId (.list rInvTy) && !Ty.confId (.list flt)
end RelDomEx

/-! ### Powers (`Prim.pow`, R-00-REALPOW-1, finding #693) -/

namespace PowEx
open Core.Proof

/-- `a ** n` run as the body of `main`. -/
def powOut (n : Nat) (a : Val) (t : Ty) : Outcome := (run (mainOnly [.ret (.prim (.pow n) [.val a])] (some t))).outcome

-- exact on integers and decimals: `(-2) ** 3`, `0.15 ** 2 = 0.0225` (4 places, not rounded)
#guard match powOut 3 (.int (-2)) .integral with | .returned (some (.int v)) => v == -8 | _ => false
#guard match powOut 2 (.dec 15 2) (.decimal "D4" 4 0 10000 []) with | .returned (some (.dec 225 4)) => true | _ => false
#guard match powOut 0 (.dec 15 2) (.decimal "D0" 0 0 10 []) with | .returned (some (.dec 1 0)) => true | _ => false
-- a float power is one rounding of the exact power: `2.0 ** 3 = 8.0`; `x ** 2` is `x * x`;
-- `x ** 0 = 1.0`; an odd power keeps the sign, also of `-∞`
#guard fltPow .double 3 (fb 2.0) == fb 8.0
#guard fltPow .double 2 (fb 0.1) == fltMul .double (fb 0.1) (fb 0.1)
#guard fltPow .double 0 (fb 3.5) == fb 1.0
#guard fltPow .double 3 (fb (-2.0)) == fb (-8.0)
#guard fltPow .double 3 (fltNeg (UInt64.ofNat infMag)) == UInt64.ofNat infMag + signBit
-- `0.1 ** 3` rounded once differs from `(0.1 * 0.1) * 0.1` rounded twice
#guard fltPow .double 3 (fb 0.1) == fb 0.0010000000000000002
#guard fltMul .double (fltMul .double (fb 0.1) (fb 0.1)) (fb 0.1) == fb 0.0010000000000000002
#guard fltPow .single 3 (fb 2.0) == fb 8.0

-- the interval of a power: monotone on a non-negative base, else by the largest magnitude
-- (even powers non-negative)
#guard match aprim (.pow 2) [.num (.range (-3) 2)] with | .ok (.num i) => i == .range 0 9 | _ => false
#guard match aprim (.pow 3) [.num (.range (-3) 2)] with | .ok (.num i) => i == .range (-27) 27 | _ => false
#guard match aprim (.pow 3) [.num (.range 2 5)] with | .ok (.num i) => i == .range 8 125 | _ => false
#guard match aprim (.pow 2) [.num .top] with | .ok (.num i) => i == .top | _ => false
-- a float base known by its keys: the result keys are the rounded powers of the ends
#guard match aprim (.pow 3) [.flt .double (fltKey (fb 1.0)) (fltKey (fb 2.0))] with
  | .ok (.flt .double l h) => l == fltKey (fb 1.0) && h == fltKey (fb 8.0) | _ => false
-- `Math.power(x, 0)` needs `x <> 0.0` (R-17-MATH-4): rejected for a base that may be 0
#guard match aprim (.pow 0) [.flt .double (fltKey (fb 0.0)) (fltKey (fb 2.0))] with
  | .error _ => true | _ => false
#guard match aprim (.pow 0) [.flt .double (fltKey (fb 0.5)) (fltKey (fb 2.0))] with
  | .ok (.flt .double l h) => l == fltKey (fb 1.0) && h == fltKey (fb 1.0) | _ => false
-- a power that may overflow the format has no finite keys: `E_FLOAT_CEILING` at the use (`fceil`)
#guard match aprim (.pow 2) [.flt .single (fltKey (fltMaxBits .single)) (fltKey (fltMaxBits .single))] with
  | .ok (.flt .single _ h) => !fltFin 0 h | _ => false
-- in a program: `x ** 2 < 1.0` is proven for a `Pixel`; a `Huge` `x ** 2` may reach ±∞
-- (`E_FLOAT_CEILING`, the power has its operand's type); `x ** 0` of a base that may be 0 is
-- outside `Math.power`'s domain
def floatPow (t : Ty) (n : Nat) : Program where
  fns := [{ name := "f", params := [⟨"x", t, false⟩], result := some .boolean,
            body := [.ret (.prim .lt [.prim (.pow n) [.var "x"], .val (tlit t (1.0))])] },
          { name := "main", params := [], result := some .boolean,
            body := [.ret (.call "f" [.val (tlit t (3.0))])] }]
  main := "main"
#guard proofReason (floatPow pixel 2) == "proven"
#guard (proofReason (floatPow huge 2)).startsWith "f: E_FLOAT_CEILING"
#guard (proofReason (floatPow pixel 0)).startsWith "f: E_UNPROVEN: power"
-- `Check` types a power by its operand's kind (`powKind`): an integer power is an integer, a
-- decimal of `p` places has `p·n` places, a float power keeps its format
#guard accepts (mainOnly [.ret (.prim (.pow 2) [.val (.int 3)])] (some .integral))
#guard accepts (mainOnly [.ret (.prim (.pow 2) [.val (.dec 15 2)])] (some (.decimal "D4" 4 0 10000 [])))
#guard accepts (floatPow pixel 2)
-- rejected: a decimal power bound at its operand's places (it has `2·n`), a power of a non-number
#guard !accepts (mainOnly [.ret (.prim (.pow 2) [.val (.dec 15 2)])] (some (.decimal "D2" 2 0 10000 [])))
#guard !accepts (mainOnly [.ret (.prim (.pow 2) [.val (.bool true)])] (some .integral))

-- `x ** k` with an `Integral` exponent known at run time (`Prim.powI`): one rounding of the
-- exact power, `x ** -k = 1 / x^k` rounded once; `0.0 ** -1 = +∞`, `(-0.0) ** -1 = -∞` (IEEE `pown`)
def powIOut (a : Val) (k : Int) (t : Ty) : Outcome :=
  (run (mainOnly [.ret (.prim .powI [.val a, .val (.int k)])] (some t))).outcome
#guard match powIOut (.flt .double (fb 2.0)) 3 huge with | .returned (some (.flt _ b)) => b == fb 8.0 | _ => false
#guard match powIOut (.flt .double (fb 2.0)) (-2) huge with | .returned (some (.flt _ b)) => b == fb 0.25 | _ => false
#guard match powIOut (.flt .double (fb 10.0)) (-1) huge with | .returned (some (.flt _ b)) => b == fb 0.1 | _ => false
#guard fltPowNeg .double 2 (fb 4.0) == fb 0.0625
#guard fltPowNeg .double 1 (fb 0.0) == UInt64.ofNat infMag
#guard fltPowNeg .double 1 (fb (-0.0)) == UInt64.ofNat infMag + signBit
#guard fltPowNeg .double 2 (UInt64.ofNat infMag) == 0
-- the analysis: an exponent in `0..3` gives the join of the powers `0..3`
#guard match aprim .powI [.flt .double (fltKey (fb 1.0)) (fltKey (fb 2.0)), .num (.range 0 3)] with
  | .ok (.flt .double l h) => l == fltKey (fb 1.0) && h == fltKey (fb 8.0) | _ => false
#guard match aprim .powI [.flt .double (fltKey (fb 0.5)) (fltKey (fb 2.0)), .num (.range 1 2)] with
  | .ok (.flt .double l h) => l == fltKey (fb 0.25) && h == fltKey (fb 4.0) | _ => false
-- the domain `x <> 0.0 or k > 0` (R-17-MATH-4): a base that may be 0 needs a positive exponent
#guard match aprim .powI [.flt .double (fltKey (fb 0.0)) (fltKey (fb 2.0)), .num (.range 0 3)] with
  | .error _ => true | _ => false
#guard match aprim .powI [.flt .double (fltKey (fb 0.0)) (fltKey (fb 2.0)), .num (.range 1 3)] with
  | .ok (.flt .double _ _) => true | _ => false
-- an unbounded or negative exponent leaves the result unbounded (then `E_FLOAT_CEILING` at a use)
#guard match aprim .powI [.flt .double (fltKey (fb 1.0)) (fltKey (fb 2.0)), .num .top] with
  | .ok (.num i) => i == .top | _ => false
#guard match aprim .powI [.flt .double (fltKey (fb 1.0)) (fltKey (fb 2.0)), .num (.range (-2) 1)] with
  | .ok (.num i) => i == .top | _ => false
-- in a program, `x : Pixel` (which may be 0) and `k : Small` (`0..100`): `x ** (k % 2 + 1)` is
-- proven; `x ** (k + 1)` (exponent `1..101`, too wide) is rejected by the float ceiling;
-- `x ** (k % 3)` (exponent may be 0, base may be 0) is outside `Math.power`'s domain
def floatPowI (k : Expr) : Program where
  fns := [{ name := "f", params := [⟨"x", pixel, false⟩, ⟨"k", small, false⟩], result := some .boolean,
            body := [.ret (.prim .lt [.prim .powI [.var "x", k], .val (tlit pixel (1.0))])] },
          { name := "main", params := [], result := some .boolean,
            body := [.ret (.call "f" [.val (tlit pixel (3.0)), .val (.int 2)])] }]
  main := "main"
#guard (proofReason (floatPowI (.prim .add [.var "k", .val (.int 1)]))).startsWith "f: E_FLOAT_CEILING"
#guard (proofReason (floatPowI (.prim .rem [.var "k", .val (.int 3)]))).startsWith "f: E_UNPROVEN: power"
#guard proofReason (floatPowI (.prim .add [.prim .rem [.var "k", .val (.int 2)], .val (.int 1)])) == "proven"
-- `Check` types `x ** k` as a float of the base's format; a non-float base or a non-integer
-- exponent is rejected
#guard accepts (floatPowI (.var "k"))
#guard !accepts (mainOnly [.ret (.prim .powI [.val (.int 2), .val (.int 3)])] (some .integral))
#guard !accepts (mainOnly [.ret (.prim .powI [.val (tlit pixel 2.0), .val (tlit pixel 2.0)])] (some pixel))

-- `x ** y` with an exponent of the base's type (`Prim.powR`, `Math.power` with a real
-- exponent): the platform's correctly rounded-or-nearly power; exact where IEEE fixes it
def powROut (a b : Val) (t : Ty) : Outcome :=
  (run (mainOnly [.ret (.prim .powR [.val a, .val b])] (some t))).outcome
#guard match powROut (.flt .double (fb 4.0)) (.flt .double (fb 0.5)) huge with | .returned (some (.flt _ b)) => b == fb 2.0 | _ => false
#guard match powROut (.flt .double (fb 2.0)) (.flt .double (fb 10.0)) huge with | .returned (some (.flt _ b)) => b == fb 1024.0 | _ => false
#guard match powROut (.flt .double (fb 7.5)) (.flt .double (fb (-0.0))) huge with | .returned (some (.flt _ b)) => b == fb 1.0 | _ => false
#guard fltPowR .single (fb 9.0) (fb 0.5) == fb 3.0
-- two formats are stuck (`Check` rejects them)
#guard match powROut (.flt .double (fb 4.0)) (.flt .single (fb 0.5)) huge with | .stuck _ => true | _ => false
-- the analysis: the domain `x > 0.0 or (x >= 0.0 and y > 0.0)` (R-17-MATH-4) by the keys
#guard match aprim .powR [.flt .double (fltKey (fb 0.5)) (fltKey (fb 2.0)), .flt .double (fltKey (fb (-1.0))) (fltKey (fb 1.0))] with
  | .ok (.num i) => i == .top | _ => false
#guard match aprim .powR [.flt .double (fltKey (fb 0.0)) (fltKey (fb 2.0)), .flt .double (fltKey (fb 0.5)) (fltKey (fb 1.0))] with
  | .ok (.num i) => i == .top | _ => false
#guard match aprim .powR [.flt .double (fltKey (fb 0.0)) (fltKey (fb 2.0)), .flt .double (fltKey (fb 0.0)) (fltKey (fb 1.0))] with
  | .error _ => true | _ => false
#guard match aprim .powR [.flt .double (fltKey (fb (-1.0))) (fltKey (fb 2.0)), .flt .double (fltKey (fb 1.0)) (fltKey (fb 2.0))] with
  | .error _ => true | _ => false
-- an exponent known to be `0.0` gives exactly `1.0`
#guard match aprim .powR [.flt .double (fltKey (fb 0.5)) (fltKey (fb 2.0)), .flt .double 0 0] with
  | .ok (.flt .double l h) => l == fltKey (fb 1.0) && h == fltKey (fb 1.0) | _ => false
-- in a program, `x : Huge` positive by `require`-free literal bounds: `x ** 0.0 < 2.0` is
-- proven; `x ** y` with `y` unknown is unbounded (`E_FLOAT_CEILING` at the comparison);
-- a base that may be negative is outside the domain
def floatPowR (lo : Float) (y : Expr) : Program where
  fns := [{ name := "f", params := [⟨"x", .float "Pos" 15 (fb lo) (fb 2.0) [], false⟩, ⟨"y", .float "Pos" 15 (fb 0.5) (fb 2.0) [], false⟩],
            result := some .boolean,
            body := [.ret (.prim .lt [.prim .powR [.var "x", y], .val (tlit huge 2.0)])] },
          { name := "main", params := [], result := some .boolean,
            body := [.ret (.call "f" [.val (tlit huge 1.5), .val (tlit huge 1.0)])] }]
  main := "main"
#guard proofReason (floatPowR 0.5 (.val (.flt .double (fb 0.0)))) == "proven"
#guard (proofReason (floatPowR 0.5 (.var "y"))).startsWith "f: E_FLOAT_CEILING"
#guard (proofReason (floatPowR (-1.0) (.var "y"))).startsWith "f: E_UNPROVEN: power"
#guard match (run (floatPowR 0.5 (.var "y"))).outcome with | .returned (some (.bool true)) => true | _ => false
-- `Check` types `x ** y` as a float of the base's format; an integer exponent, an integer
-- base or two formats are rejected
#guard accepts (floatPowR 0.5 (.var "y"))
#guard !accepts (mainOnly [.ret (.prim .powR [.val (tlit pixel 2.0), .val (.int 2)])] (some pixel))
#guard !accepts (mainOnly [.ret (.prim .powR [.val (.int 2), .val (.int 2)])] (some .integral))
#guard !accepts (mainOnly [.ret (.prim .powR [.val (tlit huge 2.0), .val (tlit pixel 2.0)])] (some huge))
end PowEx

namespace PredEx
open Core.Proof

/-! Predicate calls and record fields (finding #803). `is_ok(i)` is `i.count < 10` over a
record parameter: a `require` through it narrows the field (`expandC`, `narrowTo` on a field),
so `inc`'s `i.count + 1` fits `Small`; a call proves `inc`'s `require` from the caller's state;
an `if` through it narrows the field on the branch. A body that calls, `<=`, or an argument that
is not a variable gives nothing. -/
def pSmall : Ty := .range "Small" 0 10 [] []
def pInst : Ty := .record "Inst" [("count", pSmall)]
def pCnt (x : String) : Expr := .field (.var x) "count"
def pIsOk (c : Expr) : Fn :=
  { name := "is_ok", params := [{ name := "i", ty := pInst }], result := some .boolean, body := [.ret c] }
def pInc : Fn :=
  { name := "inc", params := [{ name := "i", ty := pInst }], result := some pSmall
    require := [.call "is_ok" [.var "i"]], body := [.ret (.prim .add [pCnt "i", .val (.int 1)])] }
def pOk : Fn := pIsOk (.prim .lt [pCnt "i", .val (.int 10)])
def pUse (req : Expr) (arg : Expr) : Fn :=
  { name := "use", params := [{ name := "j", ty := pInst }], result := some pSmall
    require := [req], body := [.ret (.call "inc" [arg])] }
def pBranch (arg : Expr) : Fn :=
  { name := "br", params := [{ name := "j", ty := pInst }], result := some pSmall
    body := [.cond (.call "is_ok" [arg]) [.ret (.prim .add [pCnt "j", .val (.int 1)])] [],
      .ret (.val (.int 0))] }
def pProg (fns : List Fn) : Program := { fns := fns, main := (fns.getLast?.map (·.name)).getD "" }
def pRec (n : Int) : Expr := .record "Inst" [("count", .val (.int n))]

def pExpands (fns : List Fn) : Bool :=
  match expandC1 (pProg fns) (.call "is_ok" [.var "i"]) with
  | .call .. => false
  | _ => true
#guard pExpands [pOk]
#guard !pExpands [pIsOk (.call "is_ok" [.var "i"])]
#guard !pExpands [pInc, { pOk with result := none }]
-- a field read is narrowed (item 1) and a require through the predicate gives its body (item 2)
#guard provenProgram (pProg [pOk, pInc])
#guard !provenProgram (pProg [pIsOk (.prim .le [pCnt "i", .val (.int 10)]), pInc])
#guard !provenProgram (pProg [pIsOk (.prim .lt [.call "inc" [.var "i"], .val (.int 10)]), pInc])
-- at a call: the callee's require through the predicate, in the callee's frame
#guard provenProgram (pProg [pOk, pInc, pUse (.prim .le [pCnt "j", .val (.int 5)]) (.var "j")])
#guard !provenProgram (pProg [pOk, pInc, pUse (.val (.bool true)) (.var "j")])
#guard provenProgram (pProg [pOk, pInc, pUse (.val (.bool true)) (pRec 3)])
#guard !provenProgram (pProg [pOk, pInc, pUse (.val (.bool true)) (pRec 10)])
-- an `if` through the predicate narrows the field on the branch; a computed argument does not
#guard provenProgram (pProg [pOk, pBranch (.var "j")])
#guard !provenProgram (pProg [pOk, pBranch (pRec 3)])
-- `peval` reads a record variable's field; `narrowTo` narrows it
#guard (peval [("j", pInst, .record [("count", .num (.range 0 10))])] (pCnt "j")).itv.hi == some 10
#guard match narrowTo [("j", pInst, .record [("count", .num (.range 0 10))])] (pCnt "j") (.range 0 4) with
  | some st => (st.get "j" |> fun v => (RelDom.fieldAV v "count").itv.hi) == some 4
  | none => false
#guard (narrowTo [("j", pInst, .record [("count", .num (.range 0 10))])] (pCnt "j") (.range 20 30)).isNone
-- a predicate call nested in `and` / `not` is read too (finding #802); under `or` it is one
-- alternative, so it gives nothing
def pIncR (req : Expr) : Fn := { pInc with require := [req] }
#guard provenProgram (pProg [pOk, pIncR (.prim .and [.val (.bool true), .call "is_ok" [.var "i"]])])
#guard provenProgram (pProg [pOk, pIncR (.prim .not [.prim .not [.call "is_ok" [.var "i"]]])])
#guard !provenProgram (pProg [pOk, pIncR (.prim .or [.call "is_ok" [.var "i"], .val (.bool true)])])
#guard !provenProgram (pProg [pIsOk (.prim .le [pCnt "i", .val (.int 10)]),
  pIncR (.prim .and [.val (.bool true), .call "is_ok" [.var "i"]])])

end PredEx

/-! Pure functions (`PureCall.pureSet`, findings #814/#819): `twice` and its caller `quad` read only
their arguments; `clock` takes a gateway step, so it and its caller `late` are not pure. -/
namespace PureEx
def prog : Program where
  fns := [
    { name := "twice", params := [{ name := "a", ty := small }], result := some small
      body := [.ret (.prim .add [.var "a", .var "a"])] },
    { name := "quad", params := [{ name := "a", ty := small }], result := some small
      body := [.ret (.call "twice" [.call "twice" [.var "a"]])] },
    { name := "clock", params := [], result := some small
      body := [.ret (.gateway "now" [])] },
    { name := "late", params := [{ name := "a", ty := small }], result := some small
      body := [.ret (.prim .add [.var "a", .call "clock" []])] }]
  main := "quad"

#guard PureCall.pureSet prog == ["twice", "quad"]
#guard PureCall.pureE (PureCall.pureSet prog) (.call "quad" [.var "x"])
#guard !PureCall.pureE (PureCall.pureSet prog) (.call "late" [.var "x"])
#guard !PureCall.pureE (PureCall.pureSet prog) (.gateway "now" [])
end PureEx

-- A call atom's argument keys (finding #814, `argV`, `renArg`): a variable, a nullary call
-- `#c:g`, an integer literal `#i:n`; a key-named variable has no key, and a key renames to itself.
#guard Proof.RelDom.argV (.var "x") = some "x"
#guard Proof.RelDom.argV (.call "g" []) = some "#c:g"
#guard Proof.RelDom.argV (.val (.int (-3))) = some "#i:-3"
#guard Proof.RelDom.argV (.var "#c:g") = none
#guard Proof.RelDom.argV (.call "g" [.var "x"]) = none
#guard Proof.RelDom.renArg [] "#c:g" = some "#c:g"

-- A predicate call's argument is a field path or a literal (finding #814, `isPath`): an
-- enumeration, integer or Boolean literal substitutes for the parameter; a computed argument does not.
#guard Proof.isPath (fun _ => true) (.val (.lit "Operation" 0)) = true
#guard Proof.isPath (fun _ => true) (.val (.int 3)) = true
#guard Proof.isPath (fun _ => true) (.val (.bool true)) = true
#guard Proof.isPath (fun _ => true) (.field (.var "s") "role") = true
#guard Proof.isPath (fun _ => true) (.prim .add [.val (.int 3), .val (.int 4)]) = false
#guard Proof.RelDom.renArg [("p", "#y", .integral)] "p" = none

/-! An `ensure` is proven from the facts at the return (`proveEnsures` with `provenF`, finding
#814): `a < b` from the `require` fact `a - b + 1 <= 0`, which the intervals of `a` and `b`
(both `0..1000`) cannot show; an `ensure` the facts do not give stays unproven. -/
def relEnsRet (ens : Expr) : Program where
  fns := [{ name := "keep"
            params := [{ name := "a", ty := rInvTy }, { name := "b", ty := rInvTy }]
            result := some rInvTy
            require := [.prim .lt [.var "a", .var "b"]]
            ensure := [ens]
            body := [.ret (.var "a")] }]
  main := "keep"
#guard provenProgram (relEnsRet (.prim .lt [.var "a", .var "b"]))
#guard !provenProgram (relEnsRet (.prim .lt [.var "b", .var "a"]))

/-! A pure call evaluated at analysis time (`retKnown`, `callVals`, finding #814 (b)(ii), (b)(iii)):
`gran` returns `mk(n)`, a record whose `key` reads `n`, so its `ensure key(mk0()) < key(result)`
holds for `n = 1` (the atoms read 0 and 1) and stays unproven for `n = 0`. -/
def retKnownRec : Ty := .record "D" [("us", rInvTy)]
def retKnownProg (n : Int) : Program where
  fns := [{ name := "mk", params := [{ name := "a", ty := rInvTy }], result := some retKnownRec,
            require := [], ensure := [], body := [.ret (.record "D" [("us", .var "a")])] },
          { name := "key", params := [{ name := "d", ty := retKnownRec }], result := some rInvTy,
            require := [], ensure := [], body := [.ret (.field (.var "d") "us")] },
          { name := "mk0", params := [], result := some retKnownRec,
            require := [], ensure := [], body := [.ret (.call "mk" [.val (.int 0)])] },
          { name := "gran", params := [], result := some retKnownRec, require := [],
            ensure := [.prim .lt [.call "key" [.call "mk0" []], .call "key" [.var "result"]]],
            body := [.ret (.call "mk" [.val (.int n)])] }]
  main := "gran"
#guard provenProgram (retKnownProg 1)
#guard !provenProgram (retKnownProg 0)


/-- A pure function's body `return d.us` is the fact `tn(d) = d.us` at its call atom (finding
#856 option (b), `bodyFacts`, `EnsCond.bodyFacts_hold`), renamed through a parameter of a record
type that binds identically (`renAtom`), and it bounds the call's own value as a divisor
(`selfEns`, `callFs`): under `require 1 <= p.us`, `100 / tn(p)` divides by no zero. Not without
the `require`. -/
def bodyRecTy : Ty := .record "D" [("us", rInvTy)]
def bodyDivProg (req : List Expr) : Program where
  fns := [{ name := "tn", params := [{ name := "d", ty := bodyRecTy }], result := some rInvTy
            body := [.ret (.field (.var "d") "us")] },
          { name := "use", params := [{ name := "p", ty := bodyRecTy }], result := some rInvTy
            require := req, body := [.ret (.prim .quot [.val (.int 100), .call "tn" [.var "p"]])] }]
  main := "use"
#guard provenProgram (bodyDivProg [.prim .le [.val (.int 1), .field (.var "p") "us"]])
#guard !provenProgram (bodyDivProg [])
#guard (bodyFacts (bodyDivProg []) ((bodyDivProg []).fns.head!)).length == 2
#guard (atomEns (bodyDivProg []) ("tn", [RelDom.callF, "p"])).length == 2

/-! ## Loans of handles (#811, R-00-MUTABLE-20, R-15-WITH-16)

A `with` owner nobody borrows from lends its handle to a `mutable` parameter of its exact type; the
callee changes it only by the map steps and hands it back, and the owner releases it. -/
section LendEx

def lendProg (callee : List Stmt) (ps : List Param := [{ name := "f", ty := file, isMutable := true }])
    (args : List Arg := [.loan "f"]) (inLoop : Bool := false) : Program :=
  let call := Stmt.loanCall "touch" args
  { fns := [{ name := "touch", params := ps, result := none, body := callee },
      { name := "main", params := [], result := none
        body := [.with "f" file (.gateway "open" [])
          [if inLoop then .while (.val (.bool false)) [] [call] else call]] }]
    gateways := files, main := "main" }

-- accepted: the owner lends its handle, gets it back and releases it
#guard accepts (lendProg [])
#guard (run (lendProg []) (oracle := fileOracle)).allReleased
-- a panic in the callee releases the lent handle during the unwind
#guard (run (lendProg [.panic (.record "Oops" [])]) (oracle := fileOracle)).allReleased
-- the callee never releases a lent parameter as a whole
#guard !accepts (lendProg [.release "f"])
-- a loop body lends no owner of the outer environment (`ownersTouched`)
#guard !accepts (lendProg [] (inLoop := true))
-- a call lending handles lends only handle carriers (strict reading)
#guard !accepts (lendProg [] [{ name := "f", ty := file, isMutable := true },
  { name := "c", ty := .integral, isMutable := true }] [.loan "f", .loan "c"])
-- the prover proves a function with a lent parameter (T7's call rule over `FnCheckedL`)
#guard Core.Proof.provenProgram (lendProg [])
-- T5 covers a loan of a handle (#811): the program is clean, the rewrite keeps the loan (`keepNames`)
-- and its plain copy keeps the `mutable` parameter; a panic in the callee releases the lent handle
-- in the rewritten run too
#guard Deloan.cleanB (lendProg []) && Deloan.cleanB (lendProg [.panic (.record "Oops" [])])
#guard Deloan.keepNames (lendProg []) == ["touch"]
#guard (run (Deloan.deloan (lendProg [.panic (.record "Oops" [])])) (oracle := fileOracle)).allReleased
-- rejected by `cleanB`: the kept function's lent parameter `f` shares its name with a variable a
-- copied-back loan lends, so the two runs need not hold the same value under that name
def lendClash : Program :=
  { lendProg [] with fns := (lendProg []).fns ++
      [{ name := "bump", params := [{ name := "n", ty := .integral, isMutable := true }], result := none, body := [] },
       { name := "other", params := [], result := none,
         body := [.decl "f" .integral (.val (.int 0)), .loanCall "bump" [.loan "f"]] }] }
#guard !Deloan.cleanB lendClash
-- a kept function may run the map put step on its lent parameter (#811: `Inv` types no kept parameter)
#guard Deloan.cleanB (lendProg [.mapPut "f" (.val (.int 1)) "g"])

end LendEx

namespace MapKeyEx
open Core.Proof

/-! Map key membership (finding #878): a subscript at a literal key the map certainly holds
is proven; at another key, or after an `insert` at a key that is not a literal, it is not. -/

def m12 : AVal := avalOf (.map [(.int 1, .int 10), (.int 2, .int 20)])

#guard match aprimK .mapAt [m12, .num (.pt 2)] false (some (.int 2)) with | .ok (.num i) => i == .range 10 20 | _ => false
#guard match aprimK .mapAt [m12, .num (.pt 3)] false (some (.int 3)) with | .error _ => true | _ => false
#guard match aprimK .mapAt [m12, .num (.pt 2)] false none with | .error _ => true | _ => false
-- an insert at the literal 3 keeps 1 and 2 (they order apart from 3) and holds 3
#guard match aprimK .insert [m12, .num (.pt 3), .num (.pt 30)] false (some (.int 3)) with
  | .ok (.dict _ _ _ hs) => hs == [.int 3, .int 1, .int 2] | _ => false
-- an insert at a key that is not a literal forgets them
#guard match aprimK .insert [m12, .num (.range 0 9), .num (.pt 30)] false none with
  | .ok (.dict _ _ _ hs) => hs.isEmpty | _ => false
-- `get` at a held key is present
#guard match aprimK .get [m12, .num (.pt 1)] false (some (.int 1)) with | .ok (.present _) => true | _ => false
-- the evaluator: a missing key raises IndexOutOfRange
#guard match (ExceptT.run (evalPrim .mapAt [.map [(.int 1, .int 10)], .int 2])).run {} with
  | (.error (.panic (.runtime .indexOutOfRange)), _) => true | _ => false

end MapKeyEx

namespace S4eEx
open Core.Proof

/-! Enumeration literals (finding #971): a literal is known exactly, so two literals decide
`<>` at a call's `require`; the same literal twice leaves it unproven. -/
def curTy : Ty := .enum "Currency" ["Eur", "Gbp", "Usd"]
def smallTy : Ty := .range "Small" 0 10 [] []
def enumProg (t : Nat) : Program where
  fns := [{ name := "pick", params := [{ name := "source", ty := curTy }, { name := "target", ty := curTy }],
            result := some smallTy, require := [.prim .ne [.var "source", .var "target"]],
            body := [.ret (.val (.int 1))] },
          { name := "main", params := [], result := none,
            body := [.decl "amount" smallTy
              (.call "pick" [.val (.lit "Currency" 0), .val (.lit "Currency" t)])] }]
  main := "main"
#guard provenProgram (enumProg 2)
#guard !provenProgram (enumProg 0)

/-! An enumeration subset (finding #2780, R-02-SUBSET-2): the parent's literals with the window of
positions its values may have (`Weekday` is `Mon..Fri` of `Day`), the proof-mode type `Ty.enumSub`.
A literal inside the window binds to the subset and one outside it does not (the diagnostic names
it); a value of the whole enumeration is not known to be in the window; a value of the subset binds
to the whole enumeration and to itself; the window is part of the type (`Ty.beq`), so another
window is another type. -/
def dayLits : List String := ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]
def dayTy : Ty := .enum "Day" dayLits
def weekdayTy : Ty := .enumSub "Weekday" dayLits (0, 4)
def subsetLit (o : Nat) : Program where
  fns := [{ name := "main", params := [], result := none,
            body := [.decl "work" weekdayTy (.val (.lit "Day" o))] }]
  main := "main"
def subsetFrom (src dst : Ty) : Program where
  fns := [{ name := "f", params := [⟨"d", src, false⟩], result := none, body := [.decl "work" dst (.var "d")] }]
  main := "f"
#guard provesOnly (subsetLit 0) && provesOnly (subsetLit 2) && provesOnly (subsetLit 4)
#guard !provesOnly (subsetLit 5) && !provesOnly (subsetLit 6)
#guard (proofReason (subsetLit 5)).endsWith "Sat is not in the subset Weekday"
#guard !provesOnly (subsetFrom dayTy weekdayTy)
#guard provesOnly (subsetFrom weekdayTy dayTy) && provesOnly (subsetFrom weekdayTy weekdayTy)
#guard !provesOnly (subsetFrom (.enumSub "Weekday" dayLits (0, 5)) weekdayTy)
-- a variable that is one of two literals binds to the subset only when both lie in the window
def subsetJoin (a b : Nat) : Program where
  fns := [{ name := "f", params := [⟨"c", .boolean, false⟩], result := none,
            body := [.decl "d" dayTy (.val (.lit "Day" a)),
                     .cond (.var "c") [.assign "d" (.val (.lit "Day" b))] [],
                     .decl "work" weekdayTy (.var "d")] }]
  main := "f"
#guard provesOnly (subsetJoin 0 4) && !provesOnly (subsetJoin 0 5) && !provesOnly (subsetJoin 6 0)
-- a record return copying a subset-typed field splits on the positions of the window
-- (`copyAtoms`, `atomAlts`); the unsplit value is bound to the field's type first, so a value of
-- the whole enumeration is still not proven to fit
def subsetRec (src : Ty) : Program where
  fns := [{ name := "f", params := [⟨"d", src, false⟩], result := some (.record "Appt" [("day", weekdayTy)]),
            body := [.ret (.record "Appt" [("day", .var "d")])] }]
  main := "f"
#guard provesOnly (subsetRec weekdayTy) && !provesOnly (subsetRec dayTy)

/-! Union values joined (finding #894): a variable holding `Dot` on one path and `Disc` on the
other is a value of one of the two members, each payload bound to its member's type; a radius
outside `Size` is still rejected. -/
def sizeTy : Ty := .range "Size" 0 99 [] []
def shapeTy : Ty := .union "Shape" [("Dot", .record "Dot" []), ("Disc", .record "Disc" [("radius", sizeTy)])]
def unionProg (rt : Ty) : Program where
  fns := [{ name := "pick", params := [{ name := "wide", ty := .boolean }, { name := "r", ty := rt }],
            result := some shapeTy,
            body := [.decl "shape" shapeTy (.inject "Dot" (.record "Dot" [])),
              .cond (.var "wide") [.assign "shape" (.inject "Disc" (.record "Disc" [("radius", .var "r")]))] [],
              .ret (.var "shape")] }]
  main := "pick"
#guard provenProgram (unionProg sizeTy)
#guard !provenProgram (unionProg .integral)

/-! The quotient by a literal (finding #909): `q = quotient(offset, 8)` gives `8·q <= offset`,
which with `offset < count(data) * 8` (summed and tightened by 8) proves `data[q + 1]`; with
`offset <= count(data) * 8` the last index is one past the end. -/
def offTy : Ty := .range "Offset" 0 34359738368 [] []
def byteTy : Ty := .range "Byte" 0 255 [] []
def quotProg (strict : Bool) : Program where
  fns := [{ name := "bit_at", params := [{ name := "data", ty := .list byteTy }, { name := "offset", ty := offTy }],
            result := some byteTy,
            require := [.prim (if strict then .lt else .le)
              [.var "offset", .prim .mul [.prim .count [.var "data"], .val (.int 8)]]],
            body := [.decl "q" offTy (.prim .quot [.var "offset", .val (.int 8)]),
              .ret (.prim .index [.var "data", .prim .add [.var "q", .val (.int 1)]])] }]
  main := "bit_at"
#guard provenProgram (quotProg true)
#guard !provenProgram (quotProg false)

/-! Integer powers with a run-time exponent (finding #996): `2 ** (w - 1)` for `w` in `1..64`
lies in `1..2^63`; for `w` in `0..64` the exponent may be negative, an obligation. -/
def ipowProg (lo : Int) : Program where
  fns := [{ name := "sign_bit", params := [{ name := "w", ty := .range "W" lo 64 [] [] }],
            result := some (.range "U" 0 9223372036854775808 [] []),
            body := [.ret (.prim .ipow [.val (.int 2), .prim .sub [.var "w", .val (.int 1)]])] }]
  main := "sign_bit"
#guard provenProgram (ipowProg 1)
#guard !provenProgram (ipowProg 0)

/-! A returned quotient (finding #756): `return quotient(x, 2)` gives `2·result ≤ x ≤ 2·result + 1`
(`retFactsQuot`), so `result <= x` is proven at the return and `result < x` is not (`x = 0`). -/
def lvlTy : Ty := .range "Level" 0 100 [] []
def halfRet (strict : Bool) : Program where
  fns := [{ name := "half", params := [{ name := "x", ty := lvlTy }], result := some lvlTy,
            ensure := [.prim (if strict then .lt else .le) [.var "result", .var "x"]],
            body := [.ret (.prim .quot [.var "x", .val (.int 2)])] },
          { name := "main", params := [], result := some lvlTy,
            body := [.ret (.call "half" [.val (.int 9)])] }]
  main := "main"
#guard provenProgram (halfRet false)
#guard !provenProgram (halfRet true)

/-! Several results as one record (finding #815): `bounds` returns `Ret'bounds(r1 = a, r2 = b)` and
states `result.r1 <= result.r2`; its caller destructures the record into two names, and the relation
reaches them (`bindFacts` carries the bound of a linear binding, `callFacts` the callee's `ensure`
over the record's fields), so `high - low` is in `Level`. Without the `ensure` it is not. -/
def retPair : Ty := .record "Ret'bounds" [("r1", lvlTy), ("r2", lvlTy)]
def boundsProg (stated : Bool) : Program where
  fns := [{ name := "bounds", params := [{ name := "a", ty := lvlTy }, { name := "b", ty := lvlTy }],
            result := some retPair,
            require := [.prim .le [.var "a", .var "b"]],
            ensure := if stated then [.prim .le [.field (.var "result") "r1", .field (.var "result") "r2"]] else [],
            body := [.ret (.record "Ret'bounds" [("r1", .var "a"), ("r2", .var "b")])] },
          { name := "spread", params := [{ name := "a", ty := lvlTy }, { name := "b", ty := lvlTy }],
            result := some lvlTy,
            require := [.prim .le [.var "a", .var "b"]],
            body := [.decl "pair" retPair (.call "bounds" [.var "a", .var "b"]),
                     .decl "low" lvlTy (.field (.var "pair") "r1"),
                     .decl "high" lvlTy (.field (.var "pair") "r2"),
                     .ret (.prim .sub [.var "high", .var "low"])] },
          { name := "main", params := [], result := some lvlTy,
            body := [.ret (.call "spread" [.val (.int 3), .val (.int 9)])] }]
  main := "main"
#guard provenProgram (boundsProg true)
#guard !provenProgram (boundsProg false)

/-- Two copies keep the relation of their sources (`bindFacts` carries a linear binding's bound):
under `a <= b`, `low = a; high = b` gives `high - low` in `0..100`. -/
def copiesProg : Program where
  fns := [{ name := "spread", params := [{ name := "a", ty := lvlTy }, { name := "b", ty := lvlTy }],
            result := some lvlTy,
            require := [.prim .le [.var "a", .var "b"]],
            body := [.decl "low" lvlTy (.var "a"), .decl "high" lvlTy (.var "b"),
                     .ret (.prim .sub [.var "high", .var "low"])] },
          { name := "main", params := [], result := some lvlTy,
            body := [.ret (.call "spread" [.val (.int 3), .val (.int 9)])] }]
  main := "main"
#guard provenProgram copiesProg

end S4eEx

namespace S4gEx

/-! Enumeration values in the relational facts (finding #995): a returned record's field equals
the parameter it was built from (`retFactsRec`, `eqSplit` on ordinals), a disjunctive `ensure`
is proven operand by operand (`provenF`), and at a call with literal arguments the `ensure`
narrows the result's fields to the literals (`refineBoolEq` on a field, `ordLess`), so the
caller's `require` on them is proven. A pair built the other way round is not. -/
def curTy : Ty := .enum "Cur" ["A", "B", "C"]
def pairTy : Ty := .record "Pair" [("base", curTy), ("quote", curTy)]
def pairEns : Expr :=
  .prim .or [.prim .and [.prim .lt [.var "s", .var "t"],
               .prim .and [.prim .eq [.field (.var "result") "base", .var "s"],
                           .prim .eq [.field (.var "result") "quote", .var "t"]]],
             .prim .and [.prim .not [.prim .lt [.var "s", .var "t"]],
               .prim .and [.prim .eq [.field (.var "result") "base", .var "t"],
                           .prim .eq [.field (.var "result") "quote", .var "s"]]]]
def pairProg (swap : Bool) : Program where
  fns := [{ name := "pair", params := [{ name := "s", ty := curTy }, { name := "t", ty := curTy }]
            result := some pairTy, ensure := [pairEns]
            body := [.cond (.prim .lt [.var "s", .var "t"])
                       [.ret (.record "Pair" [("base", .var "s"), ("quote", .var "t")])] [],
                     .ret (if swap then .record "Pair" [("base", .var "s"), ("quote", .var "t")]
                           else .record "Pair" [("base", .var "t"), ("quote", .var "s")])] },
          { name := "use", params := [{ name := "p", ty := pairTy }], result := some curTy,
            require := [.prim .eq [.field (.var "p") "base", .val (.lit "Cur" 0)]]
            body := [.ret (.field (.var "p") "quote")] },
          { name := "main", params := [], result := some curTy
            body := [.decl "x" pairTy (.call "pair" [.val (.lit "Cur" 2), .val (.lit "Cur" 0)]),
                     .ret (.call "use" [.var "x"])] }]
  main := "main"
#guard provenProgram (pairProg false)
#guard !provenProgram (pairProg true)

/-! A power with a run-time exponent is an atom (finding #996): `2 ** w` is `w.#pow2`, so the
path condition `not (2 ** w <= x)` proves `ensure result < 2 ** w`; without the guard it is
unproven. -/
def powTy : Ty := .range "W" 1 32 [] []
def powU : Ty := .range "U" 0 4294967295 [] []
def powProg (guard : Bool) : Program where
  fns := [{ name := "below", params := [{ name := "x", ty := powU }, { name := "w", ty := powTy }]
            result := some powU
            ensure := [.prim .lt [.var "result", .prim .ipow [.val (.int 2), .var "w"]]]
            body := (if guard then [.cond (.prim .le [.prim .ipow [.val (.int 2), .var "w"], .var "x"])
                        [.panic (.val (.int 0))] []] else []) ++ [.ret (.var "x")] }]
  main := "below"
#guard provenProgram (powProg true)
#guard !provenProgram (powProg false)

/-! A product by a positive literal narrows its factor (finding #996): `count(xs) * 8 >= 60`
gives `count(xs) >= 8`, so `xs[8]` is in range; `xs[9]` is not. -/
def narrowProg (k : Int) : Program where
  fns := [{ name := "f", params := [{ name := "xs", ty := .list powU }], result := some powU
            require := [.prim .le [.val (.int 60), .prim .mul [.prim .count [.var "xs"], .val (.int 8)]]]
            body := [.ret (.prim .index [.var "xs", .val (.int k)])] }]
  main := "f"
#guard provenProgram (narrowProg 8)
#guard !provenProgram (narrowProg 9)

end S4gEx

namespace S4hEx
open S4gEx

/-! A halved power is an atom (finding #996): `2 ** (w - 1)` is `w.#pow2m1`, and a condition that
evaluated it gives `2 ** w = 2 · 2 ** (w - 1)` (`powRels`), so the sign extension
`raw - 2 ** w` under `raw >= 2 ** (w - 1)` proves `ensure result >= -(2 ** (w - 1))`; with the
condition one below the half it is unproven. -/
-- an anonymous range: `Check` binds an integer of any range to it (a named one is nominal)
def halfS : Ty := .range "" (-2147483648) 2147483647 [] []
def half : Expr := .prim .ipow [.val (.int 2), .prim .sub [.var "w", .val (.int 1)]]
def halfProg (slack : Int) : Program where
  fns := [{ name := "signed", params := [{ name := "raw", ty := powU }, { name := "w", ty := powTy }]
            result := some halfS
            require := [.prim .lt [.var "raw", .prim .ipow [.val (.int 2), .var "w"]]]
            ensure := [.prim .not [.prim .lt [.var "result", .prim .neg [half]]]]
            body := [.cond (.prim .not [.prim .lt [.var "raw",
                        (if slack = 0 then half else .prim .sub [half, .val (.int slack)])]])
                       [.ret (.prim .sub [.var "raw", .prim .ipow [.val (.int 2), .var "w"]])] [],
                     .ret (.var "raw")] }]
  main := "signed"
#guard provenProgram (halfProg 0)
#guard !provenProgram (halfProg 1)

end S4hEx

/-! ## A recursive group (#897, task S4j)

`group Node is left: @Node; ht: Height end Node`: the nominal `named` type, whose definition's
reference back to the group is open (`named "Node" []`). Binding a value checks every node, to
any depth (`conform` recurses on the value); a height past its type anywhere raises
`RangeOverflow`. The analysis reads a field of a value known by the group's type at the field's
declared type, and binds a record built of a field's value to the group's closed definition. -/
namespace S4jEx
open Core.Proof

def heightTy : Ty := .range "Height" 0 10 [] []
def nodeGroup : List (String × Ty) :=
  [("Node", .record "Node" [("left", .opt (.named "Node" [])), ("ht", heightTy)])]
def nodeTy : Ty := .named "Node" nodeGroup

def leaf (h : Int) : Val := .record "Node" [("left", .none), ("ht", .int h)]
def above (v : Val) (h : Int) : Val := .record "Node" [("left", .some v), ("ht", .int h)]

#guard match ((ExceptT.run (conform nodeTy (above (above (leaf 1) 2) 3))).run {}).1 with
  | .ok v => v == above (above (leaf 1) 2) 3
  | _ => false
#guard match ((ExceptT.run (conform nodeTy (above (above (leaf 11) 2) 3))).run {}).1 with
  | .error (.panic (.runtime .rangeOverflow)) => true
  | _ => false
#guard nodeTy.unfold == some (.record "Node" [("left", .opt nodeTy), ("ht", heightTy)])
#guard match bindTo "n" nodeTy (.record [("left", .opt (.ofTy nodeTy)), ("ht", .num (.range 1 10))]) with
  | .ok _ => true
  | _ => false
#guard match bindTo "n" nodeTy (.record [("left", .opt (.ofTy nodeTy)), ("ht", .num (.range 1 11))]) with
  | .ok _ => false
  | _ => true

end S4jEx

/-! ## `Check` admits a recursive group (#897 stage B, task S4l)

A binding, a parameter and a result of the group's `named` type: a record literal is checked
against the member's definition closed with the group, a field of a value of the member is read at
its closed field type (`left: @Node` is `@Node` again), and two references to the member compare
nominally. The program is accepted and proven, so T1–T7 cover it; it runs to the top node's
height. -/
namespace S4lEx
open Core.Proof
open S4jEx

def treeProg : Program where
  fns := [
    { name := "ht_of", params := [{ name := "n", ty := nodeTy }], result := some heightTy
      body := [.ret (.field (.var "n") "ht")] },
    { name := "left_of", params := [{ name := "n", ty := nodeTy }], result := some (.opt nodeTy)
      body := [.ret (.field (.var "n") "left")] },
    { name := "main", params := [], result := some heightTy
      body := [
        .decl "leaf" nodeTy (.record "Node" [("left", .val .none), ("ht", .val (.int 1))]),
        .decl "top" nodeTy (.record "Node" [("left", .prim .some [.var "leaf"]), ("ht", .val (.int 2))]),
        .decl "below" (.opt nodeTy) (.call "left_of" [.var "top"]),
        .ret (.call "ht_of" [.var "top"])] }]
  main := "main"

#guard accepts treeProg
#guard provenProgram treeProg
#guard match (run treeProg).outcome with
  | .returned (some (.int 2)) => true | _ => false

/-- A node whose height is past its type, built through the group: accepted (binding raises
`RangeOverflow`, a defined outcome), and not proven. -/
def badProg : Program :=
  { treeProg with fns := treeProg.fns.map fun f =>
      if f.name == "main" then
        { f with body := [.decl "leaf" nodeTy (.record "Node" [("left", .val .none), ("ht", .val (.int 11))]),
                          .ret (.call "ht_of" [.var "leaf"])] }
      else f }

#guard accepts badProg
#guard !provenProgram badProg
#guard match (run badProg).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false

-- nominal: a record of the same shape is not the member (it is built as one only against it)
#guard !fits (.record "Node" [("left", .opt nodeTy), ("ht", heightTy)]) nodeTy
#guard fits nodeTy nodeTy

end S4lEx

/-! ## `case` over a recursive group's union member (#993, task PF)

`Expr is Lit(v: Height) | Neg(arg: @Expr)`: a `case` over a value of the member reads its
definition's members (`patBinder`, `covers` through `Ty.unfold`); the binder is the member's
payload closed with the group, so `arg: @Expr` is `@Expr` again. Accepted, proven (T1–T7 cover it)
and run; an arm missing is not exhaustive and is rejected. -/
namespace PFEx
open Core.Proof
open S4jEx

def exprGroup : List (String × Ty) :=
  [("Expr", .union "Expr" [("Lit", .record "Lit" [("v", heightTy)]),
                           ("Neg", .record "Neg" [("arg", .opt (.named "Expr" []))])])]
def exprTy : Ty := .named "Expr" exprGroup

def depthArms (litBody : List Stmt) : List (Pat × List Stmt) :=
  [(.tag "Lit" "l", litBody),
   (.tag "Neg" "g", [.ret (.val (.int 1))])]

def caseProg (arms : List (Pat × List Stmt)) : Program where
  fns := [
    { name := "value_of", params := [{ name := "e", ty := exprTy }], result := some heightTy
      body := [.case (.var "e") arms] },
    { name := "main", params := [], result := some heightTy
      body := [
        .decl "lit" exprTy (.inject "Lit" (.record "Lit" [("v", .val (.int 3))])),
        .decl "neg" exprTy (.inject "Neg" (.record "Neg" [("arg", .prim .some [.var "lit"])])),
        .decl "below" heightTy (.call "value_of" [.var "neg"]),
        .ret (.call "value_of" [.var "lit"])] }]
  main := "main"

def okProg : Program := caseProg (depthArms [.ret (.field (.var "l") "v")])

#guard accepts okProg
#guard provenProgram okProg
#guard match (run okProg).outcome with
  | .returned (some (.int 3)) => true | _ => false
-- not exhaustive: rejected
#guard !accepts (caseProg [(.tag "Lit" "l", [.ret (.field (.var "l") "v")])])
-- a member the definition does not have: rejected
#guard !accepts (caseProg [(.tag "Lit" "l", [.ret (.field (.var "l") "v")]), (.tag "Neg" "g", [.ret (.val (.int 1))]),
  (.tag "Pos" "q", [.ret (.val (.int 2))])])

end PFEx

/-! ## A recursive group's literals and release functions (#993)

A literal value of a group's member is checked against the member's definition closed with the
group (`valFits`, one unit of fuel per unfolding), at any depth: `Node`'s `left: @Node` holds a
`Node` literal again. A program that declares a `release` function may use a group: `relTyOk` reads
the group's definitions once (`relTyG`), and a group's record with a `release` function has that
function's parameters at its fields' closed types. T1 reads both through `relUnits_ok`
(`namedRecord` / `namedUnion` cases) and T7 through `relUnits_ok7`. -/
namespace S993Ex
open Core.Proof
open S4jEx

-- literals of a member, nested through the group
#guard valFits nodeTy (above (above (leaf 1) 2) 3)
#guard valFits PFEx.exprTy (.tagged "Lit" (.record "Lit" [("v", .int 3)]))
#guard valFits PFEx.exprTy (.tagged "Neg" (.record "Neg"
  [("arg", .some (.tagged "Lit" (.record "Lit" [("v", .int 3)])))]))
-- a record of another name, a non-record, a wrong field at any depth, an unknown member: no fit
#guard !valFits nodeTy (.record "Other" [("left", .none), ("ht", .int 1)])
#guard !valFits nodeTy (.int 3)
#guard !valFits nodeTy (.record "Node" [("left", .some (.int 1)), ("ht", .int 1)])
#guard !valFits nodeTy (above (.record "Node" [("left", .none)]) 1)
#guard !valFits PFEx.exprTy (.tagged "Pos" (.int 1))

/-- A node built from a literal value of the group. -/
def litProg (lit : Val) : Program where
  fns := [
    { name := "ht_of", params := [{ name := "n", ty := nodeTy }], result := some heightTy
      body := [.ret (.field (.var "n") "ht")] },
    { name := "main", params := [], result := some heightTy
      body := [
        .decl "top" nodeTy (.val lit),
        .ret (.call "ht_of" [.var "top"])] }]
  main := "main"

#guard accepts (litProg (above (leaf 1) 2))
#guard provenProgram (litProg (above (leaf 1) 2))
#guard match (run (litProg (above (leaf 1) 2))).outcome with
  | .returned (some (.int 2)) => true | _ => false
-- a literal that is not a node: rejected by `Check`
#guard !accepts (litProg (.int 2))
#guard !accepts (litProg (.record "Node" [("left", .some (.int 1)), ("ht", .int 2)]))
-- a height past its type is a shape that fits, and raises `RangeOverflow` binding it
#guard accepts (litProg (above (leaf 11) 2))
#guard match (run (litProg (above (leaf 11) 2))).outcome with
  | .panicked (.runtime .rangeOverflow) => true | _ => false

/-- A recursive group of `Releasable` records: a node holds a file and the rest of the chain. -/
def hGroup : List (String × Ty) :=
  [("HNode", .record "HNode" [("f", file), ("next", .opt (.named "HNode" []))])]
def hTy : Ty := .named "HNode" hGroup

/-- `HNode`'s declared `release`, with the given body: its parameters are the node's fields, at
the group's closed types. -/
def hRelease (body : List Stmt) : Fn :=
  { name := "hnode_release", releases := some "HNode"
    params := [{ name := "f", ty := file }, { name := "next", ty := .opt hTy }]
    result := none, body := body }

def hProg (body : List Stmt) : Program where
  fns := [hRelease body,
    { name := "main", params := [], result := some .boolean
      body := [
        .with "f" file (.gateway "open" []) [
          .with "n" hTy (.record "HNode" [("f", .var "f"), ("next", .val .none)]) [
            .ret (.val (.bool true))]]] }]
  gateways := files
  main := "main"

#guard accepts (hProg [.release "f", .release "next"])
#guard provenProgram (hProg [.release "f", .release "next"])
#guard (run (hProg [.release "f", .release "next"]) (oracle := fileOracle)).allReleased
#guard match (run (hProg [.release "f", .release "next"]) (oracle := fileOracle)).final.released with
  | [0] => true | _ => false
#guard match (run (hProg [.release "f", .release "next"]) (oracle := fileOracle)).outcome with
  | .returned (some (.bool true)) => true | _ => false
-- a member left owned is a leak
#guard !accepts (hProg [.release "f"])
-- parameters that are not the node's fields at their closed types: rejected
def hOk : Program := hProg [.release "f", .release "next"]
#guard !accepts { hOk with
  fns := { hRelease [.release "f", .release "next"] with
    params := [{ name := "f", ty := file }, { name := "next", ty := file }] } :: hOk.fns.tail }

end S993Ex

namespace S4iEx

/-! A masked shift by a computed amount (finding #991): a product atom renames factor by factor
through a call (`renAtom`), and a fact over a factor is multiplied by the other where it is at
least 0 (`mulScale`), so `shl(band(x, sr(ones, n)), n)` proves from `sr`'s
`result * 2 ** n <= a` and `band`'s `result <= b`; masking with all ones leaves it unproven. -/
def w32 : Ty := .range "" 0 4294967295 [] []
def sh32 : Ty := .range "" 0 31 [] []
def pw (e : Expr) : Expr := .prim .ipow [.val (.int 2), e]
def maskProg (masked : Bool) : Program where
  fns := [{ name := "sr", params := [{ name := "a", ty := w32 }, { name := "n", ty := .integral }]
            result := some w32, external := true, body := []
            ensure := [.prim .le [.prim .mul [.var "result", pw (.var "n")], .var "a"]] },
          { name := "band", params := [{ name := "a", ty := w32 }, { name := "b", ty := w32 }]
            result := some w32, external := true, body := []
            ensure := [.prim .le [.var "result", .var "b"]] },
          { name := "shl", params := [{ name := "a", ty := w32 }, { name := "n", ty := .integral }]
            result := some w32, external := true, body := []
            require := [.prim .le [.prim .mul [.var "a", pw (.var "n")], .val (.int 4294967295)]] },
          { name := "low", params := [{ name := "x", ty := w32 }, { name := "n", ty := sh32 }]
            result := some w32
            body := [.decl "ones" w32 (.val (.int 4294967295)),
                     .decl "mask" w32 (.call "sr" [.var "ones", .var "n"]),
                     .decl "part" w32 (.call "band" [.var "x", .var (if masked then "mask" else "ones")]),
                     .ret (.call "shl" [.var "part", .var "n"])] }]
  main := "low"
-- `sr`, `band` and `shl` are external (proof-mode terms, as the translation gives the `Bits`
-- intrinsics), which `Check` admits only in a translated unit: the proof layer alone is run
#guard (match proveProgram (maskProg true) with | .ok () => true | .error _ => false)
#guard (match proveProgram (maskProg false) with | .ok () => false | .error _ => true)

end S4iEx


/-! Facts through flows (finding #1332): `entails` (one fact, or a sum of two), `factsJoin` (what
both branches know), `popFacts` (Fourier-Motzkin elimination of a popped binding) and
`shiftFactsI` (a bounded increment). -/
section Flows1332
open Core.Proof.RelDom
def fl1 : Lin := ⟨-1, [(("a", []), 1)]⟩
-- `a <= 1` gives `a <= 2`, not `a <= 0`
#guard entails [fl1] ⟨-2, [(("a", []), 1)]⟩
#guard !entails [fl1] ⟨0, [(("a", []), 1)]⟩
-- `i <= 1` and `1 <= n` give `i <= n`
#guard entails [⟨-1, [(("i", []), 1)]⟩, ⟨1, [(("n", []), -1)]⟩] ⟨0, [(("i", []), 1), (("n", []), -1)]⟩
#guard !entails [⟨-1, [(("i", []), 1)]⟩] ⟨0, [(("i", []), 1), (("n", []), -1)]⟩
-- the join keeps the weaker bound both branches give
#guard factsJoin [⟨-1, [(("x", []), 1)]⟩] [⟨-3, [(("x", []), 1)]⟩] == [⟨-3, [(("x", []), 1)]⟩]
#guard factsJoin [⟨-1, [(("x", []), 1)]⟩] [⟨0, [(("y", []), 1)]⟩] == []
-- popping `y` carries `x <= y` and `y <= 5` to `x <= 5`
#guard popFacts [⟨0, [(("x", []), 1), (("y", []), -1)]⟩, ⟨-5, [(("y", []), 1)]⟩]
    [("y", .integral, .top), ("x", .integral, .top)] [("x", .integral, .top)] == [⟨-5, [(("x", []), 1)]⟩]
-- `k` grows by `0..4`: `k <= 10` becomes `k <= 14`, `a <= k` stays; an unbounded step loses `k <= 10`
#guard shiftFactsI "k" (some 0) (some 4) [⟨-10, [(("k", []), 1)]⟩, ⟨0, [(("a", []), 1), (("k", []), -1)]⟩] ==
  [⟨-14, [(("k", []), 1)]⟩, ⟨0, [(("a", []), 1), (("k", []), -1)]⟩]
#guard shiftFactsI "k" (some 0) none [⟨-10, [(("k", []), 1)]⟩, ⟨0, [(("a", []), 1), (("k", []), -1)]⟩] ==
  [⟨0, [(("a", []), 1), (("k", []), -1)]⟩]
end Flows1332


/-- A call written first in a `return` expression is the binding of its result to a local before
the `return` (finding #1333, R-00-VERIFY-5): the translation emits `decl call__1 R f(a)` and the
`return` reads it, so `lo`'s `ensure (not result) or claim <= a` over `return call__1 == 3` is proven from
`cnt`'s `ensure result <= a` (`callFacts`, `condFactsC` of the split return) when `claim` is 3. Not
without that `ensure`, and not when `lo` claims 4. -/
def retCallProg (ens : List Expr) (claim : Int) : Program where
  fns := [{ name := "cnt", params := [{ name := "a", ty := rInvTy }], result := some rInvTy
            ensure := ens, body := [.decl "t" rInvTy (.val (.int 0)), .ret (.var "t")] },
          { name := "lo", params := [{ name := "a", ty := rInvTy }], result := some .boolean
            ensure := [.prim .or [.prim .not [.var "result"], .prim .le [.val (.int claim), .var "a"]]]
            body := [.decl "call__1" rInvTy (.call "cnt" [.var "a"]),
              .ret (.prim .eq [.var "call__1", .val (.int 3)])] }]
  main := "lo"
#guard provenProgram (retCallProg [.prim .le [.var "result", .var "a"]] 3)
#guard !provenProgram (retCallProg [] 3)
#guard !provenProgram (retCallProg [.prim .le [.var "result", .var "a"]] 4)

/-! A group a function returns keeps the facts about the group it copies (finding #1337, R-11-RET-7):
`return Wr(inner = w.inner, …)` copies the group-typed field whole, so `result.inner.keep = w.inner.keep`
and `result.inner.top = w.inner.top` (`retFactsNest`), and the relation `keep < top` of the `require`
holds of the result; not without the `require`. A predicate over a group holding a group gives its
facts (finding #1338, `idConf` of a nested record, `predCondF`): `ok(c)` bounds `c.now` and
`c.cfg.keep`, so their sum does not overflow; not without `require ok(c)`. -/
def nPr : Ty := .record "Pr" [("keep", rInvTy), ("top", rInvTy)]
def nWr : Ty := .record "Wr" [("inner", nPr), ("mark", rInvTy)]
def nIn (v : String) (f : String) : Expr := .field (.field (.var v) "inner") f
def nestCopyProg (req : Bool) : Program where
  fns := [{ name := "cp", params := [{ name := "w", ty := nWr }], result := some nWr
            require := if req then [.prim .lt [nIn "w" "keep", nIn "w" "top"]] else []
            ensure := [.prim .lt [nIn "result" "keep", nIn "result" "top"]]
            body := [.ret (.record "Wr" [("inner", .field (.var "w") "inner"), ("mark", .val (.int 5))])] }]
  main := "cp"
#guard provenProgram (nestCopyProg true)
#guard !provenProgram (nestCopyProg false)

def nCfg : Ty := .record "Cfg" [("keep", rInvTy)]
def nClk : Ty := .record "Clk" [("now", rInvTy), ("cfg", nCfg)]
def predNestProg (guardOk : Bool) : Program where
  fns := [{ name := "ok", params := [{ name := "c", ty := nClk }], result := some .boolean
            body := [.ret (.prim .and [.prim .le [.field (.var "c") "now", .val (.int 500)],
                                       .prim .le [.field (.field (.var "c") "cfg") "keep", .val (.int 5)]])] },
          { name := "adv", params := [{ name := "c", ty := nClk }], result := some rInvTy
            require := if guardOk then [.call "ok" [.var "c"]] else []
            body := [.ret (.prim .add [.field (.var "c") "now", .field (.field (.var "c") "cfg") "keep"])] }]
  main := "adv"
#guard provenProgram (predNestProg true)
#guard !provenProgram (predNestProg false)

/-! Predicates that call predicates, and path arguments (finding #1340): `st_ok(c)` is
`cfg_ok(c.cfg) and c.now <= 500` over a group holding a group, so `require st_ok(c)` bounds both
`c.now` and `c.cfg.keep`; `require cfg_ok(c.cfg)` (a field path argument) bounds `c.cfg.keep` only;
a predicate that calls itself is not unfolded; an enumeration literal is in the fragment. -/
def cfgOk : Fn :=
  { name := "cfg_ok", params := [{ name := "c", ty := nCfg }], result := some .boolean,
    body := [.ret (.prim .le [.field (.var "c") "keep", .val (.int 5)])] }
def stOk : Fn :=
  { name := "st_ok", params := [{ name := "s", ty := nClk }], result := some .boolean,
    body := [.ret (.prim .and [.call "cfg_ok" [.field (.var "s") "cfg"],
                               .prim .le [.field (.var "s") "now", .val (.int 500)]])] }
def nestCallProg (req : List Expr) : Program where
  fns := [cfgOk, stOk,
          { name := "adv2", params := [{ name := "c", ty := nClk }], result := some rInvTy
            require := req
            body := [.ret (.prim .add [.field (.var "c") "now", .field (.field (.var "c") "cfg") "keep"])] }]
  main := "adv2"
#guard provenProgram (nestCallProg [.call "st_ok" [.var "c"]])
#guard !provenProgram (nestCallProg [])
#guard !provenProgram (nestCallProg [.call "cfg_ok" [.field (.var "c") "cfg"]])

def stRec : Ty := .record "Mach" [("now", rInvTy), ("mode", .enum "Mode" ["Idle", "Busy"])]
def modeOkProg (req : Bool) : Program where
  fns := [{ name := "idle", params := [{ name := "m", ty := stRec }], result := some .boolean,
            body := [.ret (.prim .and [.prim .eq [.field (.var "m") "mode", .val (.lit "Mode" 0)],
                                       .prim .le [.field (.var "m") "now", .val (.int 500)]])] },
          { name := "run", params := [{ name := "m", ty := stRec }], result := some rInvTy
            require := if req then [.call "idle" [.var "m"]] else []
            body := [.ret (.prim .add [.field (.var "m") "now", .val (.int 100)])] }]
  main := "run"
#guard provenProgram (modeOkProg true)
#guard !provenProgram (modeOkProg false)

def loopProg : Program where
  fns := [{ name := "p", params := [{ name := "c", ty := nClk }], result := some .boolean,
            body := [.ret (.prim .and [.call "p" [.var "c"], .prim .le [.field (.var "c") "now", .val (.int 5)]])] },
          { name := "adv3", params := [{ name := "c", ty := nClk }], result := some rInvTy
            require := [.call "p" [.var "c"]]
            body := [.ret (.prim .add [.field (.var "c") "now", .val (.int 1000)])] }]
  main := "adv3"
#guard !provenProgram loopProg


-- The `ensure` of a gateway's `is external` binding (R-16-EXT-2, finding #2034): the guard refuses
-- an answer that breaks it, a `ForeignFault`; an answer that keeps it, and one of a gateway with
-- no `ensure`, pass.
def ensGw : Gateway :=
  { name := "ProcGw.pid", params := [.integral], pnames := ["x"], result := .integral,
    ensure := [.prim .eq [.var "result", .var "x"]] }
def ensProg : Program where
  fns := [{ name := "main", params := [], result := some .integral, body := [.ret (.val (.int 0))] }]
  gateways := [ensGw]
  main := "main"
#guard match guardAns ensProg "ProcGw.pid" [.int 7] (.value (.int 7)) with | .value (.int 7) => true | _ => false
#guard match guardAns ensProg "ProcGw.pid" [.int 7] (.value (.int 8)) with | .foreignFault => true | _ => false
#guard match guardAns ensProg "ProcGw.pid" [.int 7] .foreignFault with | .foreignFault => true | _ => false

/-! ### `raise` of a catalogue group (the core's catalogue-panic statement) -/

def raiseProg (g : Catalogue) : Program where
  fns := [{ name := "main", params := [], result := none, body := [.raise g] }]
  main := "main"

-- a raise of the resource group `DuplicateKey` panics with exactly that group
#guard match (run (raiseProg .duplicateKey)).outcome with
  | .panicked (.runtime .duplicateKey) => true | _ => false
-- `Check` accepts it and the proof accepts a raise of a non-logic group
#guard provenProgram (raiseProg .duplicateKey)
#guard provenProgram (raiseProg .allocationFailure)
-- a raise of a logic group is a logic panic: the proof does not accept it
#guard !provenProgram (raiseProg .indexOutOfRange)

/-! ### `decInt`: a decimal rounded to an integer (R-17-MATH-8) -/

def decIntOut (u : Int) (m : RoundMode) : Outcome :=
  (run (mainOnly [.ret (.prim (.decInt 2 m) [.val (.dec u 2)])] (some .integral))).outcome

#guard match decIntOut 250 .halfEven with | .returned (some (.int 2)) => true | _ => false
#guard match decIntOut 250 .halfUp with | .returned (some (.int 3)) => true | _ => false
#guard match decIntOut (-250) .floor with | .returned (some (.int (-3))) => true | _ => false
#guard !accepts (mainOnly [.ret (.prim (.decInt 3 .floor) [.val (.dec 1 2)])] (some .integral))

/-! ### `fconv`: a float in another binary format (R-02-FLOAT-1) -/

def fconvOut (a : Val) (g : Fmt) (t : Ty) : Outcome :=
  (run (mainOnly [.ret (.prim (.fconv g) [.val a])] (some t))).outcome

-- widening keeps the bits; a binary64 value rounds once to the nearest binary32 on narrowing
#guard match fconvOut (.flt .single (fb 0.5)) .double (.float "W" 15 (fb (-1.0e200)) (fb 1.0e200) []) with
  | .returned (some (.flt .double b)) => b == fb 0.5 | _ => false
#guard match fconvOut (.flt .double (fb 0.1)) .single (.float "N" 6 (fb (-1.0e30)) (fb 1.0e30) []) with
  | .returned (some (.flt .single b)) => b == fb 0.10000000149011612 | _ => false
-- a conversion of a non-float is rejected by `Check`
#guard !accepts (mainOnly [.ret (.prim (.fconv .double) [.val (.int 1)])] (some huge))

end Core.Examples
