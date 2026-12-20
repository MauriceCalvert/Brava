import Lean
import Featherweight

/-!
# Axiom audit (counterchecks step 1)

`#audit_axioms` fails the build unless
 * every theorem the README names resolves to a declaration and depends on a subset of
   `{propext, Classical.choice, Quot.sound}` (no `sorryAx`, no other axiom), and
 * the margin of `Math.power` (`pow_margin`) depends on that set and the two axioms of the
   trusted base it reads (`ln_correctly_rounded`, `power_within_bound`), and
 * the declarations of the `Featherweight.*` modules depend on exactly Lean's three and the named
   axioms of the trusted base (R-17-MATH-15, `MathAxioms.lean`, `mathAxioms` below): no other axiom,
   and every named one declared (a whole-library scan, which also covers lemmas the roots do not
   mention).
Opaque constants of the library are listed; `Lean.collectAxioms` records only `axiom`
declarations, so an `opaque` adds none (README claim, `Eval.lean` ~618).

Build it with `lake build Featherweight.Audit` (also run by `review.cmd`).
-/

open Lean Elab Command

namespace Core.Audit

/-- Short names the README / counterchecks.md name; each is resolved by its last component among
the `Featherweight` declarations (the namespace differs between files). -/
def roots : List String :=
  ["t1", "t2", "t3", "t4", "t4_noAlias", "t4_send", "t6", "t7", "t1_t7", "t5", "deloan_clean", "guardOracle_sound", "t1_t7_guarded", "t2_guarded", "t3_guarded", "t5_guarded",
   "callFn_fx", "stmt_fx", "callValue_fx", "callValue_sound", "cleanB_sound",
   "relItv_sound", "factsOf_sound", "assign_sound", "callFacts_sound",
   "rnd_mono", "fltKey_fltAdd", "fltArith_sound", "relSubscript_valid", "relSlice_valid", "slice_no_oob"]

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The named axioms of the trusted base (R-17-MATH-15): Math's kernels' accuracy, one per
function (`MathAxioms.names`, checked equal below). -/
def mathAxioms : List Name :=
  [`Core.MathAxioms.sin_correctly_rounded, `Core.MathAxioms.cos_correctly_rounded,
   `Core.MathAxioms.tan_correctly_rounded, `Core.MathAxioms.asin_correctly_rounded,
   `Core.MathAxioms.acos_correctly_rounded, `Core.MathAxioms.atan_correctly_rounded,
   `Core.MathAxioms.atan2_within_bound, `Core.MathAxioms.exp_correctly_rounded,
   `Core.MathAxioms.ln_correctly_rounded, `Core.MathAxioms.log2_correctly_rounded,
   `Core.MathAxioms.log10_correctly_rounded, `Core.MathAxioms.cbrt_correctly_rounded,
   `Core.MathAxioms.power_within_bound]

#guard mathAxioms == Core.MathAxioms.names

/-- Theorems that may rest on named axioms of the trusted base, with the ones each may use. -/
def trustedRoots : List (String × List Name) :=
  [("pow_margin", [`Core.MathAxioms.ln_correctly_rounded, `Core.MathAxioms.power_within_bound])]

def inLib (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Featherweight
  | none => false

/-- Axioms reachable from `n`, sharing a visited set across calls. -/
partial def visit (env : Environment) (n : Name) :
    StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains n then return
  modify fun (v, a) => (v.insert n, a)
  match env.find? n with
  | none => pure ()
  | some ci =>
    if let .axiomInfo _ := ci then modify fun (v, a) => (v, a.insert n)
    for c in ci.getUsedConstantsAsSet do visit env c
where
  _unused := ()

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut bad : Array String := #[]
  for r in roots do
    let hits := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
      if inLib env n && (match n with | .str _ s => s == r | _ => false) && !n.isInternal then acc.push n else acc
    if hits.isEmpty then bad := bad.push s!"{r}: no declaration found"
    for n in hits do
      let (_, axs) := (visit env n).run (({} : NameSet), ({} : NameSet)) |>.2
      let l := axs.toList
      let extra := l.filter (!standard.contains ·)
      logInfo m!"{n}: {l}"
      unless extra.isEmpty do bad := bad.push s!"{n}: {extra}"
  for (r, allowed) in trustedRoots do
    let hits := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
      if inLib env n && (match n with | .str _ s => s == r | _ => false) && !n.isInternal then acc.push n else acc
    if hits.isEmpty then bad := bad.push s!"{r}: no declaration found"
    for n in hits do
      let (_, axs) := (visit env n).run (({} : NameSet), ({} : NameSet)) |>.2
      let l := axs.toList
      let extra := l.filter fun a => !standard.contains a && !allowed.contains a
      logInfo m!"{n}: {l}"
      unless extra.isEmpty do bad := bad.push s!"{n}: {extra}"
      unless allowed.all l.contains do bad := bad.push s!"{n}: does not rest on {allowed}"
  -- whole-library scan
  let mut st : NameSet × NameSet := ({}, {})
  let mut total : Nat := 0
  let mut opaques : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if inLib env n then
      total := total + 1
      if let .opaqueInfo _ := ci then opaques := opaques.push n
      st := ((visit env n).run st).2
  let extra := st.2.toList.filter fun a => !standard.contains a && !mathAxioms.contains a
  let missing := mathAxioms.filter (!st.2.contains ·)
  logInfo m!"library scan: {total} declarations, axioms used: {st.2.toList}; opaque constants: {opaques.size} {opaques.toList.take 20}"
  unless extra.isEmpty do bad := bad.push s!"library uses {extra}"
  unless missing.isEmpty do bad := bad.push s!"the trusted base's axioms {missing} are not declared"
  unless bad.isEmpty do
    throwError "axiom audit FAILED:\n{"\n".intercalate bad.toList}"

#audit_axioms

end Core.Audit
