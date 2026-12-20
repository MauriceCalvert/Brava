import Counted.Model

/-!
# The OIR validator (docs/implement/rc_migration_plan.md §2.6, docs/spec/design/rc_reliability.md W4)

An executable abstract interpretation of each function's OIR. The abstract state gives each
variable a kind: `dead` (holds nothing the function must release), `raw` (a scalar), `own d` (one
counted reference to a cell of descriptor `d`) or `bor d` (a borrowed reference, a parameter).
Each instruction's transfer mirrors its meaning in `Model.lean`; a function is accepted when
every block, run from its entry state, reaches a terminator that leaves nothing owned behind,
and every edge's state fits its target's entry state (an owned variable is owned on both sides;
a scalar or a borrow may be forgotten). Panic edges are ordinary edges (D-RC-14).

The checks of docs/implement/rc_migration_plan.md §2.6:
1. every owned value is consumed or dropped exactly once on every path, panic edges included
   (`checkTerm`'s `aNoOwn`, `fits` at every edge);
2. no use of a consumed variable (`look` gives `dead`, which no read accepts); borrows are
   parameters, alive for the call;
3. (cleanup slots) not needed: panics propagate by return, so the panic edge's state is checked
   like any edge's;
4. a loaned variable is no other operand of the call (`callOK`);
5. no `drop` of a scalar or of a borrow (`aTake` accepts only `own`);
6. a `ret` consumes exactly its results and gives back the loans; borrowed parameters are never
   dropped.

`validate p` infers the block entry states (`infer`, untrusted) and checks them (`checkProg`);
soundness (`Counted.validate_sound`) rests on `checkProg` alone.
-/

namespace Counted

inductive AK where
  | dead
  | raw
  | own (d : Nat)
  | bor (d : Nat)
  deriving DecidableEq, Repr, Inhabited

def AK.isOwn : AK → Bool
  | .own _ => true
  | _ => false

abbrev AState := Nat → AK

def setA (a : AState) (v : Nat) (k : AK) : AState := fun w => if w = v then k else a w

/-- A read of a variable: outside the function's variables it is `dead`. -/
def look (n : Nat) (a : AState) (x : Nat) : AK := if x < n then a x else .dead

/-- The abstract kind of a returned value of kind `k`. -/
def Kind.ak : Kind → AK
  | .raw => .raw
  | .ref d => .own d

/-- Define `t`: in range and not owning. -/
def aDef (n : Nat) (a : AState) (t : Nat) (k : AK) : Option AState :=
  if t < n ∧ (a t).isOwn = false then some (setA a t k) else none

/-- Consume `x`'s reference. -/
def aTake (n : Nat) (a : AState) (x : Nat) : Option (Nat × AState) :=
  match look n a x with
  | .own d => some (d, setA a x .dead)
  | _ => none

/-- Consume values of the given kinds (fields, results). -/
def aVals (n : Nat) (a : AState) : List Nat → List Kind → Option AState
  | [], [] => some a
  | x :: xs, .raw :: ks => if look n a x = .raw then aVals n a xs ks else none
  | x :: xs, .ref d :: ks => if look n a x = .own d then aVals n (setA a x .dead) xs ks else none
  | _, _ => none

def aDefs (n : Nat) (a : AState) : List Nat → List Kind → Option AState
  | [], [] => some a
  | t :: ts, k :: ks => (aDef n a t k.ak).bind fun a' => aDefs n a' ts ks
  | _, _ => none

/-- At an exit: the lent parameters are owned and go back. -/
def aLoans (n : Nat) (a : AState) : List Param → Option AState
  | [] => some a
  | q :: qs =>
    if q.loan then
      match q.kind with
      | .ref d => if look n a q.v = .own d then aLoans n (setA a q.v .dead) qs else none
      | .raw => none
    else aLoans n a qs

def aNoOwn (n : Nat) (a : AState) : Bool := (List.range n).all fun v => !(a v).isOwn

/-- An edge's state `x` fits its target's entry `y`: equal, or a scalar or borrow forgotten. -/
def fitsK : AK → AK → Bool
  | x, y => x == y || (y == .dead && (x == .raw || match x with | .bor _ => true | _ => false))

def fits (n : Nat) (a b : AState) : Bool := (List.range n).all fun v => fitsK (a v) (b v)

def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- An argument against its parameter. -/
def argOK (n : Nat) (a : AState) (loans : List Nat) : Param → Arg → Bool
  | ⟨_, .raw, false⟩, .val v => look n a v == .raw
  | ⟨_, .ref d, false⟩, .val v =>
    (look n a v == .own d || look n a v == .bor d) && !loans.contains v
  | ⟨_, .ref d, true⟩, .loan v => look n a v == .own d
  | _, _ => false

def argsOK (n : Nat) (a : AState) (loans : List Nat) : List Param → List Arg → Bool
  | [], [] => true
  | q :: qs, g :: gs => argOK n a loans q g && argsOK n a loans qs gs
  | _, _ => false

def Prog.litKind (p : Prog) (k : Nat) : Option Nat := (p.lits[k]?).map Lit.desc

/-- The transfer of one instruction in function `F` (block entry states `ann`). -/
def xfer (p : Prog) (F : Fn) (ann : Nat → AState) (a : AState) : Instr → Option AState
  | .raw t _ => aDef F.nvars a t .raw
  | .prim t _ x y =>
    if look F.nvars a x = .raw ∧ look F.nvars a y = .raw then aDef F.nvars a t .raw else none
  | .const t k =>
    match p.lits[k]? with
    | some l => aDef F.nvars a t (.own l.desc)
    | none => none
  | .copy t x =>
    match look F.nvars a x with
    | .raw => aDef F.nvars a t .raw
    | .own d => aDef F.nvars a t (.own d)
    | .bor d => aDef F.nvars a t (.own d)
    | .dead => none
  | .move t x =>
    match aTake F.nvars a x with
    | some (d, a1) => aDef F.nvars a1 t (.own d)
    | none => none
  | .drop x => (aTake F.nvars a x).map Prod.snd
  | .new t d xs =>
    match aVals F.nvars a xs (p.slots d) with
    | some a1 => aDef F.nvars a1 t (.own d)
    | none => none
  | .get t x i =>
    let d? : Option Nat :=
      match look F.nvars a x with
      | .own d => some d
      | .bor d => some d
      | _ => none
    match d? with
    | some d =>
      match (p.slots d)[i]? with
      | some k => aDef F.nvars a t k.ak
      | none => none
    | none => none
  | .update t x i y =>
    match aTake F.nvars a x with
    | some (d, a1) =>
      match (p.slots d)[i]? with
      | some k =>
        match aVals F.nvars a1 [y] [k] with
        | some a2 => aDef F.nvars a2 t (.own d)
        | none => none
      | none => none
    | none => none
  | .call ts f args pv pb =>
    match p.fns[f]? with
    | some G =>
      let loans := loanVars args
      if G.blocks.length > 0 ∧ nodupB loans = true ∧ argsOK F.nvars a loans G.params args = true then
        match aDef F.nvars a pv p.panicKind.ak with
        | some ap =>
          if pb < F.blocks.length ∧ fits F.nvars ap (ann pb) = true then aDefs F.nvars a ts G.results
          else none
        | none => none
      else none
    | none => none

def checkTerm (p : Prog) (F : Fn) (ann : Nat → AState) (a : AState) : Term → Bool
  | .goto b => decide (b < F.blocks.length) && fits F.nvars a (ann b)
  | .cbr x b1 b2 =>
    look F.nvars a x == .raw && decide (b1 < F.blocks.length) && fits F.nvars a (ann b1) &&
      decide (b2 < F.blocks.length) && fits F.nvars a (ann b2)
  | .ret xs =>
    match aVals F.nvars a xs F.results with
    | some a1 =>
      match aLoans F.nvars a1 F.params with
      | some a2 => aNoOwn F.nvars a2
      | none => false
    | none => false
  | .panic x =>
    match aVals F.nvars a [x] [p.panicKind] with
    | some a1 =>
      match aLoans F.nvars a1 F.params with
      | some a2 => aNoOwn F.nvars a2
      | none => false
    | none => false

def checkSeq (p : Prog) (F : Fn) (ann : Nat → AState) : AState → List Instr → Term → Bool
  | a, [], t => checkTerm p F ann a t
  | a, i :: is, t =>
    match xfer p F ann a i with
    | some a' => checkSeq p F ann a' is t
    | none => false

def Param.ak (q : Param) : AK :=
  match q.kind, q.loan with
  | .raw, _ => .raw
  | .ref d, true => .own d
  | .ref d, false => .bor d

/-- The entry state of a function: its parameters, everything else dead. -/
def entryA (ps : List Param) : AState := fun v =>
  match ps.find? (fun q => q.v == v) with
  | some q => q.ak
  | none => .dead

def paramsOK (n : Nat) (ps : List Param) : Bool :=
  nodupB (ps.map Param.v) && ps.all fun q => decide (q.v < n) && (!q.loan || q.kind != .raw)

def checkFn (p : Prog) (F : Fn) (ann : Nat → AState) : Bool :=
  paramsOK F.nvars F.params && decide (0 < F.blocks.length) && fits F.nvars (entryA F.params) (ann 0) &&
    (List.range F.blocks.length).all fun b =>
      match F.blocks[b]? with
      | some blk => checkSeq p F ann (ann b) blk.instrs blk.term
      | none => false

/-- A literal's fields against its descriptor; a reference names an earlier literal of the
slot's descriptor. -/
def litFieldsOK (p : Prog) (k : Nat) : List Word → List Kind → Bool
  | [], [] => true
  | .raw _ :: ws, .raw :: ks => litFieldsOK p k ws ks
  | .ref b :: ws, .ref d :: ks => decide (b < k) && p.litKind b == some d && litFieldsOK p k ws ks
  | _, _ => false

def litsOK (p : Prog) : Bool :=
  litsAcyclic 0 p.lits &&
    (List.range p.lits.length).all fun k =>
      match p.lits[k]? with
      | some l => litFieldsOK p k l.fields (p.slots l.desc)
      | none => false

/-- Block entry states, one function per function of the program. -/
abbrev Ann := Nat → Nat → AState

def checkProg (p : Prog) (ann : Ann) : Bool :=
  litsOK p &&
    (match p.fns[p.main]? with
     | some F => F.params.isEmpty
     | none => false) &&
    (List.range p.fns.length).all fun f =>
      match p.fns[f]? with
      | some F => checkFn p F (ann f)
      | none => false

/-! ## Inference of the block entry states (untrusted) -/

def meetK (x y : AK) : AK := if x = y then x else .dead

/-- A state stored as an array over the function's variables. The inference keeps its states as
data (`Array AK`), so a closure never recomputes them. -/
@[noinline] def ofArr (arr : Array AK) : AState := fun v => arr.getD v .dead

def toArr (n : Nat) (a : AState) : Array AK := (List.range n).toArray.map a

/-- The edges leaving a block run from `a`: (target, state), panic edges included. -/
def edges (p : Prog) (F : Fn) : AState → List Instr → Term → List (Nat × AState)
  | a, [], .goto b => [(b, a)]
  | a, [], .cbr _ b1 b2 => [(b1, a), (b2, a)]
  | _, [], _ => []
  | a, i :: is, t =>
    let pe : List (Nat × AState) :=
      match i with
      | .call _ _ _ pv pb =>
        match aDef F.nvars a pv p.panicKind.ak with
        | some ap => [(pb, ap)]
        | none => []
      | _ => []
    let a' : Option AState :=
      match i with
      | .call ts f _ _ _ =>
        match p.fns[f]? with
        | some G => aDefs F.nvars a ts G.results
        | none => none
      | _ => xfer p F (fun _ => fun _ => .dead) a i
    match a' with
    | some a' => pe ++ edges p F a' is t
    | none => pe

def joinAt (n : Nat) (st : List (Option (Array AK))) (b : Nat) (e : AState) :
    List (Option (Array AK)) :=
  match st[b]? with
  | some (some x) => st.set b (some (Array.zipWith meetK x (toArr n e)))
  | some none => st.set b (some (toArr n e))
  | none => st

def inferRound (p : Prog) (F : Fn) (st : List (Option (Array AK))) : List (Option (Array AK)) :=
  (List.range F.blocks.length).foldl (fun st b =>
    match st[b]?, F.blocks[b]? with
    | some (some arr), some blk =>
      (edges p F (ofArr arr) blk.instrs blk.term).foldl (fun st e => joinAt F.nvars st e.1 e.2) st
    | _, _ => st) st

def inferLoop (p : Prog) (F : Fn) : Nat → List (Option (Array AK)) → List (Option (Array AK))
  | 0, st => st
  | k + 1, st =>
    let st' := inferRound p F st
    if st' == st then st' else inferLoop p F k st'

def inferData (p : Prog) : List (List (Option (Array AK))) :=
  p.fns.map fun F =>
    let st0 : List (Option (Array AK)) :=
      (List.range F.blocks.length).map fun b =>
        if b = 0 then some (toArr F.nvars (entryA F.params)) else none
    inferLoop p F ((F.blocks.length + 1) * (F.nvars + 2)) st0

@[noinline] def annOf (data : List (List (Option (Array AK)))) : Ann := fun f b =>
  match (data[f]?).bind fun l => (l[b]?).join with
  | some arr => ofArr arr
  | none => fun _ => .dead

def infer (p : Prog) : Ann := annOf (inferData p)

/-- The validator: infer the entry states, then check them. -/
def validate (p : Prog) : Bool := checkProg p (infer p)


/-! ## Diagnostics: the first check that fails (for the differential test's reports) -/

/-- The first failing instruction or terminator of a block run from `a`, as an index into the
block (`instrs.length` for the terminator). -/
def firstFailSeq (p : Prog) (F : Fn) (ann : Nat → AState) : AState → List Instr → Term → Nat → Option Nat
  | a, [], t, k => if checkTerm p F ann a t then none else some k
  | a, i :: is, t, k =>
    match xfer p F ann a i with
    | some a' => firstFailSeq p F ann a' is t (k + 1)
    | none => some k

/-- Why `checkProg p ann` fails, or `none` when it holds. -/
def whyNot (p : Prog) (ann : Ann) : Option String :=
  if !litsAcyclic 0 p.lits then some "literal pool: a reference to a later literal"
  else if !litsOK p then some "literal pool: a field against its descriptor"
  else
    match p.fns[p.main]? with
    | none => some "main: no such function"
    | some M =>
      if !M.params.isEmpty then some "main: has parameters" else
      (List.range p.fns.length).findSome? fun f =>
        match p.fns[f]? with
        | none => none
        | some F =>
          if !paramsOK F.nvars F.params then some s!"function {f}: parameters"
          else if F.blocks.length = 0 then some s!"function {f}: no blocks"
          else if !fits F.nvars (entryA F.params) (ann f 0) then some s!"function {f}: entry state"
          else (List.range F.blocks.length).findSome? fun b =>
            match F.blocks[b]? with
            | none => none
            | some blk =>
              (firstFailSeq p F (ann f) (ann f b) blk.instrs blk.term 0).map fun k =>
                if k < blk.instrs.length then s!"function {f}, block {b}, instruction {k}"
                else s!"function {f}, block {b}, terminator"

end Counted
