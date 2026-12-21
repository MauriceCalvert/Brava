/-
Featherweight Brava — the purity rule and its checker (findings #814, #819).

`pureE P e`, `pureS P s` state the syntactic rule of a pure call (see `PureCall.lean`, which
proves `pure_det`); `pureSet p` is the set of functions of `p` that are pure over it, a
fixpoint check. The proof layer (`Proof.lean`, `RelDom.callAtom`) reads a call of a function
of `pureSet p` as an atom of its linear facts.
-/
import Featherweight.Core

namespace Core.PureCall

open Core

/-! ## The purity rule -/

mutual
def pureE (P : List String) : Expr → Bool
  | .val _ => true
  | .var _ => true
  | .prim _ args => pureA P args
  | .record _ fs => pureF P fs
  | .field e _ => pureE P e
  | .inject _ e => pureE P e
  | .call f args => P.contains f && pureA P args
  | .callValue .. => false
  | .gateway .. => false
  -- proof mode (finding #910): the compile-time value of a constant (R-12-CONST-1) is a value,
  -- and a constant read is as pure as its initialiser (a read keeps both its value and its
  -- purity, #814); the trusted-base power (`libPowWhy`, R-17-MATH-15) is as pure as `**`, and an
  -- operation on a circle (`isModularWhy`, R-02-MOD-3) as pure as its operands; any other opaque
  -- term is not pure (a conversion's binding form is `decl`)
  | .opaque _ args why _ _ _ _ inl constval =>
      (constval && args.isEmpty) || (inl && pureA P args) || (why == libPowWhy && pureA P args) ||
        (isModularWhy why && pureA P args)

def pureA (P : List String) : List Expr → Bool
  | [] => true
  | a :: as => pureE P a && pureA P as

def pureF (P : List String) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: fs => pureE P e && pureF P fs
end

mutual
def pureS (P : List String) : Stmt → Bool
  | .decl _ _ e => pureE P e
  | .assign _ e => pureE P e
  | .ret e => pureE P e
  | .panic e _ _ => pureE P e
  | .cond c t f => pureE P c && pureB P t && pureB P f
  | .case scr arms => pureE P scr && pureArms P arms
  | .while c invs body => pureE P c && pureA P invs && pureB P body
  | .exit => true
  | .next => true
  | _ => false

def pureB (P : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => pureS P s && pureB P ss

def pureArms (P : List String) : List (Pat × List Stmt) → Bool
  | [] => true
  | (_, b) :: as => pureB P b && pureArms P as
end

/-! ## A checker for the rule -/

def pureStep (p : Program) (P : List String) : List String :=
  P.filter fun f => match p.fns.find? (·.name == f) with
    -- an external function (proof mode, finding #910) has no body to decide it: it is pure when
    -- its interface records it so (`isPure`, R-12-MULTIFILE-9)
    | some fn => (!fn.external || !fn.body.isEmpty || fn.isPure) &&
        pureA P fn.require && pureA P fn.ensure && pureB P fn.body &&
        !fn.params.any (fun q => q.isMutable && q.ty.hasHandle)
    | none => false

def pureIter (p : Program) : Nat → List String → List String
  | 0, P => P
  | k + 1, P =>
    let next := pureStep p P
    if next = P then P else pureIter p k next

/-- The bounded loop has the original iteration equation even when it stops
    at a fixed point instead of spending the remaining fuel. -/
theorem pureIter_succ (p : Program) (k : Nat) (P : List String) :
    pureIter p (k + 1) P = pureIter p k (pureStep p P) := by
  simp only [pureIter]
  split
  · rename_i stable
    rw [stable]
    cases k <;> simp [pureIter, stable]
  · rfl

/-- The pure functions of a program: the names that survive `pureStep` until it changes nothing
(each step drops a name whose body calls a dropped one or is impure itself). -/
def pureSet (p : Program) : List String :=
  let P := pureIter p (p.fns.length + 1) (p.fns.map (·.name))
  if pureStep p P = P then P else []

end Core.PureCall
