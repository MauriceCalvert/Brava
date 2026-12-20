/-
Featherweight Brava — the fields `x = T(from x, …)` keeps (finding #1343).

`copiedFields x t e` (Proof.lean) names the fields of the record `e` that are the field of `x` itself,
for a record type that binds identically. After the assignment the field of `x` holds what it held:
`copied_path`, the premise `RelEval.fholds_partKeep` needs, so the facts over those fields stay.
-/
import Featherweight.CallFacts

namespace Core.Proof

open Core

variable {cx : Ctx}

/-- A retained field can be read through the destination as through its source. -/
theorem copied_path_to {src dst : String} {t : Ty} {e : Expr} {n : Nat} {s s2 : St} {v0 v : Val}
    {env' : List (String × Binding)}
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s2)) (hconf : ConfOK t v0 v)
    (hx : (env'.lookup dst).bind (·.val) = some v) :
    ∀ g ∈ copiedFields src t e, ∀ gs : List String,
      RelDom.pathValA env' (dst, g :: gs) = RelDom.pathValA s.env (src, g :: gs) := by
  intro g hg gs
  simp only [RelDom.pathValA, List.foldl_cons]
  rw [(Core.copied_field_views hrun hconf hx g hg).1]

/-- For an in-place copy the source and destination names coincide. -/
theorem copied_path {x : String} {t : Ty} {e : Expr} {n : Nat} {s s2 : St} {v0 v : Val}
    {env' : List (String × Binding)}
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s2)) (hconf : ConfOK t v0 v)
    (hx : (env'.lookup x).bind (·.val) = some v) :
    ∀ g ∈ copiedFields x t e, ∀ gs : List String,
      RelDom.pathValA env' (x, g :: gs) = RelDom.pathValA s.env (x, g :: gs) :=
  copied_path_to hrun hconf hx

end Core.Proof
