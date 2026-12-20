import Counted.Validate

/-!
# Hand-written OIR programs with `#guard` checks

Each accepted program runs to its end with only immortal cells live; each rejected one is a
violation the validator names (a leak, a double drop, a use after a move, a loan aliased by a
borrow) and gets stuck when run.
-/

namespace Counted.Examples

open Counted

/-- How a run ended, with the live non-immortal cells at the end. -/
def summary (p : Prog) (fuel : Nat := 10000) : String :=
  match init p with
  | none => "no initial state"
  | some s0 =>
    let rec go : Nat → St → String
      | 0, _ => "out of fuel"
      | k + 1, s =>
        match step p s with
        | .next s' => go k s'
        | .stuck m => s!"stuck: {m}"
        | .done o =>
          let leaked := (liveCells s).filter fun a =>
            match s.heap a with
            | some c => !c.immortal
            | none => false
          let o : String := match o with
            | some (.returned ws) => s!"returned {repr ws}"
            | some (.panicked w) => s!"panicked {repr w}"
            | none => "none"
          s!"{o}; leaked {leaked.length}"
    go fuel s0

/-- Descriptors: 0 a box of one scalar; 1 a pair (box, scalar); 2 a cons cell (scalar, list). -/
def descs : List (List Kind) := [[.raw], [.ref 0, .raw], [.raw, .ref 3], [.raw]]

def mk (fns : List Fn) (lits : List Lit := []) : Prog :=
  { descs, lits, fns, main := 0, panicKind := .raw }

/-- Build, share, update in place and by copy, drop everything. -/
def straight : Fn :=
  { params := [], results := [], nvars := 8, blocks := [
    ⟨[.raw 0 5, .new 1 0 [0], .copy 2 1, .new 3 1 [2, 0],
      .update 4 1 0 0,        -- box 1 is shared with the pair: copied
      .raw 5 7, .new 6 0 [5], .update 7 6 0 5,   -- box 6 is unique: in place
      .drop 4, .drop 3, .drop 7], .ret []⟩] }

#guard validate (mk [straight])
#guard summary (mk [straight]) == "returned []; leaked 0"

/-- The same with the last drop missing: a leak. -/
def leaky : Fn := { straight with blocks := [⟨[.raw 0 5, .new 1 0 [0], .drop 1, .raw 2 1, .new 3 0 [2]], .ret []⟩] }

#guard !validate (mk [leaky])
#guard summary (mk [leaky]) == "stuck: terminator Counted.Term.ret []"

/-- A use after a move. -/
def useAfterMove : Fn :=
  { params := [], results := [], nvars := 4, blocks := [
    ⟨[.raw 0 1, .new 1 0 [0], .move 2 1, .get 3 1 0, .drop 2], .ret []⟩] }

#guard !validate (mk [useAfterMove])

/-- A double drop. -/
def doubleDrop : Fn :=
  { params := [], results := [], nvars := 3, blocks := [
    ⟨[.raw 0 1, .new 1 0 [0], .copy 2 1, .drop 1, .drop 1], .ret []⟩] }

#guard !validate (mk [doubleDrop])

/-- `bump(mutable b)`: increments the box it is lent, in place when unique. -/
def bump : Fn :=
  { params := [⟨0, .ref 0, true⟩], results := [], nvars := 4, blocks := [
    ⟨[.get 1 0 0, .raw 2 1, .prim 3 .add 1 2, .update 0 0 0 3], .ret []⟩] }

/-- `peek(b)`: reads a borrowed box and returns a fresh box with the same value. -/
def peek : Fn :=
  { params := [⟨0, .ref 0, false⟩], results := [.ref 0], nvars := 3, blocks := [
    ⟨[.get 1 0 0, .new 2 0 [1]], .ret [2]⟩] }

/-- A loop calling both, ten times; then a panic caught at the call's panic edge. -/
def loopMain : Fn :=
  { params := [], results := [.raw], nvars := 10, blocks := [
    -- 0: b = box(0); i = 0
    ⟨[.raw 0 0, .new 1 0 [0], .raw 2 0], .goto 1⟩,
    -- 1: loop head: i < 10 ?
    ⟨[.raw 3 10, .prim 4 .lt 2 3], .cbr 4 2 3⟩,
    -- 2: body: bump(mutable b); c = peek(b); drop c; i = i + 1
    ⟨[.call [] 1 [.loan 1] 5 4, .call [6] 2 [.val 1] 5 4, .drop 6,
      .raw 7 1, .prim 2 .add 2 7], .goto 1⟩,
    -- 3: after the loop: r = b.0; drop b; call thrower, whose panic lands in 5
    ⟨[.get 8 1 0, .drop 1, .call [] 3 [] 5 5], .ret [8]⟩,
    -- 4: a panic in the loop body: drop b and re-raise
    ⟨[.drop 1], .panic 5⟩,
    -- 5: the thrower's panic, caught: return r
    ⟨[], .ret [8]⟩] }

/-- Raises a scalar payload after building and dropping a cell. -/
def thrower : Fn :=
  { params := [], results := [], nvars := 3, blocks := [
    ⟨[.raw 0 42, .new 1 0 [0], .drop 1, .raw 2 99], .panic 2⟩] }

def loopProg : Prog := mk [loopMain, bump, peek, thrower]

#guard validate loopProg
#guard summary loopProg == "returned [Counted.Word.raw 10]; leaked 0"

/-- A loan whose variable is also borrowed in the same call: rejected (check 4). -/
def aliasMain : Fn :=
  { params := [], results := [], nvars := 3, blocks := [
    ⟨[.raw 0 0, .new 1 0 [0], .call [] 1 [.val 1, .loan 1] 2 1, .drop 1], .ret []⟩,
    ⟨[.drop 1], .ret []⟩] }

def dropBoth : Fn :=
  { params := [⟨0, .ref 0, false⟩, ⟨1, .ref 0, true⟩], results := [], nvars := 2, blocks := [
    ⟨[], .ret []⟩] }

#guard !validate (mk [aliasMain, dropBoth])

/-- Immortal literals: a list cell pointing at a literal box; dup and drop leave them alone. -/
def litMain : Fn :=
  { params := [], results := [], nvars := 4, blocks := [
    ⟨[.const 0 1, .copy 1 0, .get 2 0 1, .drop 0, .drop 1, .drop 2], .ret []⟩] }

def litProg : Prog := mk [litMain] [⟨3, [.raw 7]⟩, ⟨2, [.raw 1, .ref 0]⟩]

#guard validate litProg
#guard summary litProg == "returned []; leaked 0"


/-! ## Mutants: every program obtained by deleting one instruction of `loopProg`

The validator's soundness theorem, checked by running: every accepted mutant either runs to its
end with no cell leaked or runs on (deleting the loop's increment); the validator rejects the
others, most of which get stuck. -/

def deleteAt {α} (l : List α) (k : Nat) : List α := l.take k ++ l.drop (k + 1)

def mutants (p : Prog) : List Prog :=
  (List.range p.fns.length).flatMap fun f =>
    match p.fns[f]? with
    | none => []
    | some F => (List.range F.blocks.length).flatMap fun b =>
      match F.blocks[b]? with
      | none => []
      | some blk => (List.range blk.instrs.length).map fun k =>
        let F' : Fn := { F with blocks := F.blocks.set b { blk with instrs := deleteAt blk.instrs k } }
        { p with fns := p.fns.set f F' }

/-- (mutants, accepted, accepted and never stuck: ending with nothing leaked or still running when
the fuel runs out, rejected and stuck when run) -/
def mutantStats (p : Prog) : Nat × Nat × Nat × Nat :=
  let ms := mutants p
  let acc := ms.filter validate
  let clean := acc.filter fun m =>
    let r := summary m 2000
    r.endsWith "leaked 0" || r == "out of fuel"
  let rejStuck := (ms.filter fun m => !validate m).filter fun m => (summary m).startsWith "stuck"
  (ms.length, acc.length, clean.length, rejStuck.length)

#guard (mutantStats loopProg).2.1 == (mutantStats loopProg).2.2.1
#guard (mutantStats (mk [straight])).2.1 == (mutantStats (mk [straight])).2.2.1

#guard mutantStats loopProg == (24, 3, 3, 19)
#guard mutantStats (mk [straight]) == (11, 0, 0, 11)

end Counted.Examples
