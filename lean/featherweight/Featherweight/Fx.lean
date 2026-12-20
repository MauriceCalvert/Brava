/-
Featherweight Brava — the effect analysis (R-11-FNTYPE-1 … R-11-FNTYPE-4, R-00-PURITY-5, R-15-TRY-3).

What each function, statement and expression may raise, and whether it may take an oracle step,
read from the program text alone. Evaluation uses it at one point: a call through a function value
checks that the closure's function fits the effects the call names (`Eval.checkFx`), a stuck state
that T1 proves unreachable. `Check` uses it for `try` coverage and where a closure is created
(R-11-FNTYPE-2). `Effects.lean` proves it sound against `Eval`.
-/
import Featherweight.Core

namespace Core

/-- `MAX_LENGTH` (R-07-COLL-6): no collection or string is longer, on every
target. -/
def MAX_LENGTH : Nat := 2 ^ 32

mutual
/-- Every collection and string inside the value respects `MAX_LENGTH`
(R-07-COLL-6). -/
def Val.fitsB : Val → Bool
  | .record _ fvs => Val.fitsFields fvs
  | .tagged _ p | .some p | .closure _ p | .iter p _ => p.fitsB
  | .list vs | .set vs => decide (vs.length ≤ MAX_LENGTH) && Val.fitsList vs
  | .map es => decide (es.length ≤ MAX_LENGTH) && Val.fitsPairs es
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none | .handle _ => true

def Val.fitsFields : List (String × Val) → Bool
  | [] => true
  | (_, v) :: fs => v.fitsB && Val.fitsFields fs

def Val.fitsList : List Val → Bool
  | [] => true
  | v :: vs => v.fitsB && Val.fitsList vs

def Val.fitsPairs : List (Val × Val) → Bool
  | [] => true
  | (k, v) :: es => k.fitsB && v.fitsB && Val.fitsPairs es
end

/-! ## Effect clauses (R-11-FNTYPE-1, R-11-FNTYPE-2) -/

/-- The resource groups every call may raise (R-15-CAT-4): a `panics` clause need not list them,
and `panics none` means no payloads beyond them (R-11-FNTYPE-2). -/
def Catalogue.ambient (g : Catalogue) : Bool := g == .stackExhausted || g == .allocationFailure

/-- A panic clause fits another (R-11-FNTYPE-2): every clause fits `panics any`, and a smaller set
a larger one, up to the ambient groups. -/
def FnPanics.fitsIn (c d : FnPanics) : Bool :=
  d.any || (!c.any && c.groups.all (fun g => g.ambient || d.groups.contains g) && c.names.all d.names.contains)

/-- A call through the function value `fe` of type `t`, naming the type's effects
(R-11-FNTYPE-3); for a type that is not a function type, every effect. -/
def Expr.callThrough (t : Ty) (fe : Expr) (args : List Expr) : Expr :=
  match t with
  | .fn _ _ i c => .callValue fe args i c
  | _ => .callValue fe args true { any := true }

/-! ## Effects: panic sets and purity (R-15-TRY-1, R-15-TRY-3, R-15-TRY-8, R-00-PURITY-5)

The catchable panics a computation may raise, and whether it may take an oracle step, inferred over
the call graph (R-00-PURITY-5): the handlers of a `try` must cover the panics (R-15-TRY-3), a
closure is created only at a function type its function's effects fit (R-11-FNTYPE-2), and a call
through a function value has the effects its type declares (R-11-FNTYPE-3), which the call names
(`Expr.callValue`). A function is impure when it may reach a gateway (R-00-PURITY-1) or release a
handle (`with`, `release`): both are oracle steps, logged in the run's gateway log. -/

def PanicSet.union (a b : PanicSet) : PanicSet :=
  { groups := a.groups ++ b.groups.filter (!a.groups.contains ·)
    names := a.names ++ b.names.filter (!a.names.contains ·)
    other := a.other || b.other
    impure := a.impure || b.impure }

/-- No catchable panic (purity is not a panic). -/
def PanicSet.isEmpty (a : PanicSet) : Bool := a.groups.isEmpty && a.names.isEmpty && !a.other

/-- Every member of `a` is one of `b`, and `a` is impure only if `b` is. -/
def PanicSet.le (a b : PanicSet) : Bool :=
  a.groups.all b.groups.contains && a.names.all b.names.contains && (!a.other || b.other) &&
    (!a.impure || b.impure)

/-- What escapes a `try` body past its handlers (`Eval.catches`): a group or payload named by a
`when`, and everything under `when others` (R-15-TRY-4). -/
def PanicSet.minus (a : PanicSet) (hs : List (Catch × String × List Stmt)) : PanicSet :=
  if hs.any (fun h => match h.1.filter with | .others => true | _ => false) then { impure := a.impure }
  else
    { groups := a.groups.filter fun g => !hs.any fun h => match h.1.filter with | .group g' => g' == g | _ => false
      names := a.names.filter fun n => !hs.any fun h => match h.1.filter with
        | .payload n' | .typedPayload n' _ => n' == n
        | _ => false
      other := a.other
      impure := a.impure }

/-- The effects a function type declares, as a set: `panics any` is open, so only `when others`
covers it (R-15-TRY-8). -/
def FnPanics.toSet (impure : Bool) (c : FnPanics) : PanicSet :=
  { groups := c.groups, names := c.names, other := c.any, impure := impure }

/-- Inferred effects `a` fit a function type's (R-11-FNTYPE-2): impure only where the type says
`impure`, and every catchable panic listed or covered by `panics any`; the ambient groups need not
be listed. -/
def PanicSet.fitsFx (a : PanicSet) (impure : Bool) (c : FnPanics) : Bool :=
  (!a.impure || impure) &&
    (c.any || (!a.other && a.groups.all (fun g => g.ambient || c.groups.contains g) &&
      a.names.all c.names.contains))

def Summaries.get (S : Summaries) (f : String) : PanicSet := (S.lookup f).getD {}

/-- A call in Brava code may raise `StackExhausted` (R-15-CAT-4, R-15-CAT-8). -/
def callRaises : PanicSet := { groups := [.stackExhausted] }

/-- Growing a collection or string may raise `AllocationFailure` (R-07-COLL-6, R-15-CAT-4): the
insertion sites of `Eval`. -/
def growthRaises : PanicSet := { groups := [.allocationFailure] }

/-- The resource panics every call may raise (R-15-CAT-4): a call through a function value raises
them beyond the set its type declares (R-11-FNTYPE-2). -/
def ambientRaises : PanicSet := callRaises.union growthRaises

/-- A handle's release (one oracle step, `Eval.releaseId`): a call of the handle's `release`
operation (`StackExhausted`, R-15-CAT-8) that may allocate (`AllocationFailure`, R-15-CAT-4), the
two groups that occur spontaneously, and an oracle step (impure). -/
def releaseRaises : PanicSet := { ambientRaises with impure := true }

/-- The name under which the oracle answers a handle's release step, and the effect table's entry
for the program's declared `release` functions together (`summaries`). It is not a Brava
identifier, so no translated gateway or function has it. -/
def releaseGw : String := "'release"

/-- What a release may raise (the end of a `with`, or `release`, R-15-WITH-13): a handle's release
step raises `releaseRaises`; a record whose type declares a `release` function (`Fn.releases`,
R-15-WITH-7) is released by a call of it, whose effects are within the table's `releaseGw` entry.
The release units of a value are not known to the untyped analysis, so every release may call any
declared `release` function. -/
def relRaises (S : Summaries) : PanicSet := releaseRaises.union (S.get releaseGw)

def Prim.grows : Prim → Bool
  | .concat | .append | .insert => true
  | _ => false

mutual
/-- An expression's effects. A gateway answers a value, a handle or `ForeignFault` (§7), so it
raises nothing, but it is an oracle step. A call through a function value has the effects it
names (R-11-FNTYPE-3), beside the ambient groups. -/
def exprPanics (S : Summaries) : Expr → PanicSet
  | .val v => if v.fitsB then {} else growthRaises
  | .var _ => {}
  | .prim op args => (if op.grows then growthRaises else {}).union (argsPanics S args)
  | .record _ fs => fieldsPanics S fs
  | .field e _ => exprPanics S e
  | .inject _ e => exprPanics S e
  | .call f args => (callRaises.union (S.get f)).union (argsPanics S args)
  | .callValue fe args i c =>
      ((ambientRaises.union (FnPanics.toSet i c)).union (exprPanics S fe)).union (argsPanics S args)
  | .gateway _ args => ({ impure := true } : PanicSet).union (argsPanics S args)
  -- a proof-mode term (finding #910), which `Check` rejects: an unknown step, as a gateway's
  | .opaque _ args .. => ({ impure := true } : PanicSet).union (argsPanics S args)

def argsPanics (S : Summaries) : List Expr → PanicSet
  | [] => {}
  | e :: es => (exprPanics S e).union (argsPanics S es)

def fieldsPanics (S : Summaries) : List (String × Expr) → PanicSet
  | [] => {}
  | (_, e) :: fs => (exprPanics S e).union (fieldsPanics S fs)
end

/-- A `panic e`'s payload: a record literal is caught by its name, a payload whose `panic` names
its record type `r` (`Stmt.panic`, checked by evaluation) by `r`, anything else only by
`when others`. -/
def payloadPanics (e : Expr) (r : Option String) : PanicSet :=
  if r == some endedNm then growthRaises else
  match e, r with
  | .record n _, _ => { names := [n] }
  | _, some r => { names := [r] }
  | _, none => { other := true }

/-- The values a statement-level call passes. -/
def Arg.values (args : List Arg) : List Expr :=
  args.filterMap fun | .value e => some e | .loan _ => none

mutual
/-- A statement's effects. A nested `try` lets out what its handlers do not catch, and what they
raise themselves. -/
def stmtPanics (S : Summaries) : Stmt → PanicSet
  | .decl _ _ e => exprPanics S e
  | .assign _ e => exprPanics S e
  | .ret e => exprPanics S e
  | .loanCall f args => (callRaises.union (S.get f)).union (argsPanics S (Arg.values args))
  | .cond c t f => (exprPanics S c).union ((blockPanics S t).union (blockPanics S f))
  | .case scr arms => (exprPanics S scr).union (armsPanics S arms)
  | .while c invs body => ((exprPanics S c).union (argsPanics S invs)).union (blockPanics S body)
  | .panic e r _ => (exprPanics S e).union (payloadPanics e r)
  | .raise g => { groups := [g] }
  | .try body hs => ((blockPanics S body).minus hs).union (handlersPanics S hs)
  | .with _ _ e body => ((exprPanics S e).union (blockPanics S body)).union (relRaises S)
  | .withMatch _ _ t _ f => ((blockPanics S t).union (blockPanics S f)).union (relRaises S)
  | .release _ => relRaises S
  | .mapRelease _ k => (exprPanics S k).union (relRaises S)
  | .mapClear _ => relRaises S
  | .mapPut _ k _ => (exprPanics S k).union (relRaises S)
  -- the resolver's calls (as a call statement's) and the releases of both inputs
  | .mapMerge _ _ f => (callRaises.union (S.get f)).union (relRaises S)
  | .mapTake _ _ k body => ((exprPanics S k).union (blockPanics S body)).union (relRaises S)
  | .exit => {}
  | .next => {}
  | .move _ _ => {}
  -- proof-mode statements (finding #910), which `Check` rejects
  | .opaque es _ _ => ({ impure := true } : PanicSet).union (argsPanics S es)
  | .opaqueBlock body => blockPanics S body

def blockPanics (S : Summaries) : List Stmt → PanicSet
  | [] => {}
  | s :: ss => (stmtPanics S s).union (blockPanics S ss)

def armsPanics (S : Summaries) : List (Pat × List Stmt) → PanicSet
  | [] => {}
  | (_, b) :: as => (blockPanics S b).union (armsPanics S as)

def handlersPanics (S : Summaries) : List (Catch × String × List Stmt) → PanicSet
  | [] => {}
  | (_, _, b) :: hs => (blockPanics S b).union (handlersPanics S hs)
end

/-- The effects of a function's `require`, body and `ensure` (a call evaluates all three). -/
def fnBasePanics (S : Summaries) (fn : Fn) : PanicSet :=
  ((argsPanics S fn.require).union (blockPanics S fn.body)).union (argsPanics S fn.ensure)

/-- A function's effects given its callees': those of its `require`, body and `ensure`, and, for a
function with a `mutable` parameter whose type carries a handle, the releases of the handles that
parameter still owns when the body panics (`unwindMut`, R-15-WITH-14, #811). -/
def fnPanics (S : Summaries) (fn : Fn) : PanicSet :=
  if fn.params.any (fun q => q.isMutable && q.ty.hasHandle) then (fnBasePanics S fn).union (relRaises S)
  else fnBasePanics S fn

/-- The effects of the program's declared `release` functions together: the `releaseGw` entry of
the effect table, which every release consults (`relRaises`). -/
def releasePanics (S : Summaries) (p : Program) : PanicSet :=
  (p.fns.filter (·.releases.isSome)).foldr (fun fn acc => (fnPanics S fn).union acc) {}

/-- The call-graph fixpoint (R-15-TRY-3, R-00-PURITY-5). The nodes are the functions and the
release entry `releaseGw` (a release may call any declared `release` function). Round `k` holds
every member raised along a chain of at most `k` nodes; a chain that repeats a node can be
shortened to one that does not, so `p.fns.length + 2` rounds reach the least fixpoint. -/
def summaries (p : Program) : Summaries :=
  Nat.repeat (fun S => p.fns.map (fun fn => (fn.name, fnPanics S fn)) ++ [(releaseGw, releasePanics S p)])
    (p.fns.length + 2) []

/-- The effects of the program's functions: those it gives (`Program.fx`), else the inferred
ones. -/
def Program.fxTable (p : Program) : Summaries := p.fx.getD (summaries p)

/-- Keep the effect table available for repeated reads during a checked run. -/
def Program.cacheFx (p : Program) : Program := { p with fx := some p.fxTable }

theorem Program.cacheFx_fxTable (p : Program) : p.cacheFx.fxTable = p.fxTable := rfl

/-- The effects are closed under the call graph: each function's effects, computed from the table,
are within its own entry, and a declared `release` function's also within the release entry
`releaseGw`. `accepts` checks it, so the soundness of the analysis
(`Effects.callFn_fx`) is an induction over the run that relies on this alone. -/
def summariesClosed (p : Program) : Bool :=
  p.fns.all fun fn => (fnPanics p.fxTable fn).le (p.fxTable.get fn.name) &&
    (fn.releases.isNone || (fnPanics p.fxTable fn).le (p.fxTable.get releaseGw))

/-- Computing the table once preserves the check on supplied and inferred effects. -/
theorem summariesClosed_cacheFx (p : Program) :
    summariesClosed p.cacheFx = summariesClosed p := rfl

end Core
