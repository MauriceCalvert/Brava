import Lean
import Counted

/-!
# Axiom audit of Counted Featherweight

`#audit_axioms` fails the build unless every theorem named below resolves to a declaration of the
`Counted` library and depends only on `propext`, `Classical.choice` and `Quot.sound` (no
`sorryAx`), and no declaration of any `Counted.*` module depends on anything else.
Build it with `lake build Counted.Audit`.
-/

open Lean Elab Command

namespace Counted.Audit

/-- Short names the README / counterchecks.md name; each is resolved by its last component among
the `Counted` declarations. -/
def roots : List String :=
  ["invA_step", "invA_reach", "drain_live", "immortal_stays", "exit_no_leak",
   "invB_reach", "checkProg_sound", "validate_sound", "validate_init", "validate_run",
   "validate_no_leak", "validate_refs_live", "count_eq_holders", "inplace_unobserved"]

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

def inLib (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Counted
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
  -- whole-library scan
  let mut st : NameSet × NameSet := ({}, {})
  let mut total : Nat := 0
  let mut opaques : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if inLib env n then
      total := total + 1
      if let .opaqueInfo _ := ci then opaques := opaques.push n
      st := ((visit env n).run st).2
  let extra := st.2.toList.filter (!standard.contains ·)
  logInfo m!"library scan: {total} declarations, axioms used: {st.2.toList}; opaque constants: {opaques.size} {opaques.toList.take 20}"
  unless extra.isEmpty do bad := bad.push s!"library uses {extra}"
  unless bad.isEmpty do
    throwError "axiom audit FAILED:\n{"\n".intercalate bad.toList}"

#audit_axioms

end Counted.Audit
