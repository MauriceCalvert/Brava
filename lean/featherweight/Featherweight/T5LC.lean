/-
Featherweight Brava — T5: the loan call statement, part 1 (the rebinding loop).
-/
import Featherweight.T5Args

namespace Core
namespace Deloan

open Core.Proof

theorem checkPos_posfree : ∀ (t : Ty) (v : Val), t.hasPosition = false → checkPos t v = pure ()
  | t, v, h => by
    unfold checkPos
    split
    · simp [Ty.hasPosition] at h
    · exact checkPos_posfree _ _ (by simpa [Ty.hasPosition] using h)
    · rfl

/-- The original's copy-back body (as `Eval` elaborates it). -/
abbrev cbBody (xv : String × Val) (_ : PUnit.{1}) : M (ForInStep PUnit.{1}) :=
  match xv with
  | (x, v) => do
    let b ← lookup x
    match b.ty with
    | some t => do
      let v' ← conform t v
      setVal x (some v')
      pure (ForInStep.yield PUnit.unit)
    | _ => do
      stuck (toString x ++ toString " is read-only")
      pure (ForInStep.yield PUnit.unit)

/-- The original's kill on a panicked loan. -/
abbrev killBody (x : String) (_ : PUnit.{1}) : M (ForInStep PUnit.{1}) := do
  setVal x none
  pure (ForInStep.yield PUnit.unit)

def killAll : List String → BEnv → BEnv
  | [], e => e
  | x :: xs, e => killAll xs (updateEnv x (fun b => { b with val := none }) e)

theorem kills_run : ∀ (xs : List String) (s : St),
    (ExceptT.run (forIn xs PUnit.unit killBody)).run s = (.ok (), { s with env := killAll xs s.env })
  | [], s => rfl
  | x :: xs, s => by
      rw [List.forIn_cons, run_bind_eq]
      exact kills_run xs _

theorem EnvRev.killAll {LN : List String} : ∀ (xs : List String) {e0 e : BEnv}, EnvRev LN e0 e → (∀ x ∈ xs, x ∈ LN) →
    EnvRev LN (Deloan.killAll xs e0) e
  | [], _, _, h, _ => h
  | x :: xs, e0, e, h, hx => by
      refine EnvRev.killAll xs ?_ fun y hy => hx y (List.mem_cons_of_mem _ hy)
      exact kill_rev x (hx x (List.mem_cons_self ..)) h
where
  kill_rev (x : String) (hx : x ∈ LN) : ∀ {e0 e : BEnv}, EnvRev LN e0 e →
      EnvRev LN (updateEnv x (fun b => { b with val := none }) e0) e
    | _, _, .nil => .nil
    | (y0, b0) :: e0, (y, b) :: e, .cons ⟨h1, h2, h3⟩ r => by
        simp only at h1; subst y
        unfold updateEnv
        by_cases hy : y0 = x
        · subst hy
          simp only [beq_self_eq_true, ↓reduceIte]
          exact .cons ⟨rfl, h2, by
            rcases h3 with h3 | ⟨h3, h4⟩
            · exact .inr ⟨rfl, hx⟩
            · exact .inr ⟨rfl, h4⟩⟩ r
        · simp only [beq_false_of_ne hy, Bool.false_eq_true, ↓reduceIte]
          exact .cons ⟨rfl, h2, h3⟩ (kill_rev x hx r)

/-! ## The rewrite's own bindings in front of the frame -/

theorem lookup_append_notin {T E : BEnv} {x : String} (h : x ∉ T.map Prod.fst) :
    (T ++ E).lookup x = E.lookup x := by
  induction T with
  | nil => rfl
  | cons q T ih =>
      obtain ⟨y, b⟩ := q
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, List.lookup_cons, beq_false_of_ne h.1, ih h.2]

theorem updateEnv_append_notin {T E : BEnv} {x : String} {f : Binding → Binding} (h : x ∉ T.map Prod.fst) :
    updateEnv x f (T ++ E) = T ++ updateEnv x f E := by
  induction T with
  | nil => rfl
  | cons q T ih =>
      obtain ⟨y, b⟩ := q
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, updateEnv, beq_false_of_ne (Ne.symm h.1), Bool.false_eq_true, ↓reduceIte, ih h.2]

/-- Frames during the loan call: the rewrite's bindings `T` in front of a frame related as usual. -/
def RR (p : Program) (F : Fn) (L : Option (List Param)) (T : BEnv) (N : List String) (t0 t : St) : Prop :=
  t = { t0 with env := t.env } ∧ ∃ E, t.env = T ++ E ∧ E.map Prod.fst = N ∧ (KS p F L).S t0 { t with env := E }

theorem hash_notin {p : Program} {F : Fn} {E : BEnv} (hI : Inv p F E) {x : String} {b : Binding}
    (hl : E.lookup x = some b) (T : BEnv) (hT : ∀ y ∈ T.map Prod.fst, '#' ∈ y.toList) : x ∉ T.map Prod.fst := by
  intro hm
  have := hT x hm
  exact (hI.fresh x (List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hl))).1 this

/-! ## One step of each side -/

theorem cb_run (x : String) (v : Val) (st : St) (b0 : Binding) (hl : st.env.lookup x = some b0) (ty : Ty)
    (hty : b0.ty = some ty) :
    (ExceptT.run (cbBody (x, v) PUnit.unit)).run st =
      match (ExceptT.run (conform ty v)).run st with
      | (.ok v', _) => (.ok (.yield PUnit.unit), { st with env := updateEnv x (fun b => { b with val := some v' }) st.env })
      | (.error ec, _) => (.error ec, st) := by
  simp only [cbBody]
  rw [run_bind_eq, lookup_run, hl]
  dsimp only
  rw [hty]
  dsimp only
  rw [run_bind_eq]
  have hst := conform_st ty v st
  revert hst
  generalize (ExceptT.run (conform ty v)).run st = c
  obtain ⟨r, t⟩ := c
  intro hst
  simp only at hst
  subst hst
  cases r with
  | error _ => rfl
  | ok v' => rfl

theorem assign_run_rw (cx : Ctx) (k : Nat) (x : String) (e' : Expr) (st : St) (b : Binding)
    (hl : st.env.lookup x = some b) (ty : Ty) (hty : b.ty = some ty) (hnh : ∀ i, b.val ≠ some (.handle i)) (v : Val)
    (he : (ExceptT.run (evalExpr cx k e')).run st = (.ok v, st)) (hpos : ty.hasPosition = false) :
    (ExceptT.run (execStmt cx (k + 1) (.assign x e'))).run st =
      match (ExceptT.run (conform ty v)).run st with
      | (.ok v', _) => (.ok (), { st with env := updateEnv x (fun b => { b with val := some v' }) st.env })
      | (.error ec, _) => (.error ec, st) := by
  rw [execStmt, run_bind_eq, lookup_run, hl]
  dsimp only
  rw [hty]
  dsimp only
  have hrest : ∀ (z : M PUnit), z = (do let v ← conform ty (← evalExpr cx k e'); checkPos ty v; setVal x (some v)) →
      (ExceptT.run z).run st = match (ExceptT.run (conform ty v)).run st with
        | (.ok v', _) => (.ok (), { st with env := updateEnv x (fun b => { b with val := some v' }) st.env })
        | (.error ec, _) => (.error ec, st) := by
    intro z hz
    subst hz
    rw [run_bind_eq, he]
    dsimp only
    rw [run_bind_eq]
    have hst := conform_st ty v st
    revert hst
    generalize (ExceptT.run (conform ty v)).run st = c
    obtain ⟨r, t⟩ := c
    intro hst
    simp only at hst
    subst hst
    cases r with
    | error _ => rfl
    | ok v' =>
        dsimp only
        rw [run_bind_eq, checkPos_posfree ty v' hpos]
        rfl
  split
  · rename_i i heq; exact absurd heq (hnh i)
  · exact hrest _ rfl

theorem eval_finalsBase (cx : Ctx) (r : Val) (finals : List Val) (bA : Binding) (E : BEnv) (st : St)
    (he : st.env = [("#t", ⟨none, some (recV r finals)⟩), ("#a", bA)] ++ E) :
    ∀ k, 2 ≤ k → (ExceptT.run (evalExpr cx k (.field (.var "#t") "#f"))).run st = (.ok (chainV finals), st) := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine field_run cx k' (.var "#t") "#f" st (chainV finals) [("#v", r), ("#f", chainV finals)] (nm := "#L") ?_ rfl
  exact eval_var cx "#t" st none (recV r finals) (by rw [he]; rfl) k' (by omega)

theorem forIn_congr_body {l : List (String × Val)} {bd : String × Val → PUnit → M (ForInStep PUnit)}
    (hbd : ∀ x v, bd (x, v) PUnit.unit = cbBody (x, v) PUnit.unit) :
    forIn l PUnit.unit bd = forIn l PUnit.unit cbBody := by
  have : bd = cbBody := funext fun xv => funext fun u => by obtain ⟨x, v⟩ := xv; cases u; exact hbd x v
  rw [this]

theorem forIn_congr_kill {l : List String} {bd : String → PUnit → M (ForInStep PUnit)}
    (hbd : ∀ x, bd x PUnit.unit = killBody x PUnit.unit) :
    forIn l PUnit.unit bd = forIn l PUnit.unit killBody := by
  have : bd = killBody := funext fun x => funext fun u => by cases u; exact hbd x
  rw [this]

theorem rebinds_sim {p : Program} {o : Oracle} {F : Fn} {L : Option (List Param)}
    (r : Val) (finals : List Val) (bA : Binding) (N : List String) :
    ∀ (xs : List String) (j k : Nat) (t0 t : St),
      RR p F L [("#t", ⟨none, some (recV r finals)⟩), ("#a", bA)] N t0 t →
      j + xs.length ≤ finals.length → (∀ x ∈ xs, x ∈ loanedNames p) → 2 * xs.length + j + 8 ≤ k →
      GoodR Good5 ((ExceptT.run (forIn (xs.zip (finals.drop j)) PUnit.unit cbBody)).run t0).1 →
      ((ExceptT.run (execBlock (cx1 p o) k (rebinds j xs))).run t).1 =
          ((ExceptT.run (forIn (xs.zip (finals.drop j)) PUnit.unit cbBody)).run t0).1 ∧
        RR p F L [("#t", ⟨none, some (recV r finals)⟩), ("#a", bA)] N
          ((ExceptT.run (forIn (xs.zip (finals.drop j)) PUnit.unit cbBody)).run t0).2
          ((ExceptT.run (execBlock (cx1 p o) k (rebinds j xs))).run t).2
  | [], j, k, t0, t, hR, _, _, hk, _ => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [rebinds, execBlock]
      · exact ⟨rfl, hR⟩
      · exact Nat.succ_ne_zero _
  | x :: xs, j, k, t0, t, hR, hj, hx, hk, hg => by
      have hjl : j < finals.length := by simp at hj; omega
      have hd : finals.drop j = finals[j] :: finals.drop (j + 1) := List.drop_eq_getElem_cons hjl
      rw [hd, List.zip_cons_cons, List.forIn_cons, run_bind_eq] at hg ⊢
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      rw [rebinds, execBlock, run_bind_eq]
      obtain ⟨hsame, E, hE, hN, hS⟩ := hR
      obtain ⟨⟨hsame', henv⟩, hI, hLv⟩ := hS
      simp only at henv hI hLv
      -- the original's lookup
      rcases EnvRev.lookup henv x with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _, hty, hv⟩
      · exfalso; revert hg; simp only [cbBody]; rw [run_bind_eq, lookup_run, h1]; exact id
      · have hxT : x ∉ [("#t", (⟨none, some (recV r finals)⟩ : Binding)), ("#a", bA)].map Prod.fst :=
          hash_notin hI h2 _ (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> decide)
        cases hb0 : b0.ty with
        | none =>
            exfalso; revert hg; simp only [cbBody]; rw [run_bind_eq, lookup_run, h1]; dsimp only; rw [hb0]
            exact id
        | some ty =>
            have hbt : b.ty = some ty := by rw [hty, hb0]
            have hlt : LoanTy ty := hI.lent x b (mem_of_lookup h2) (hx x (List.mem_cons_self ..)) ty hbt
            have hnh : ∀ i, b.val ≠ some (.handle i) := fun i hbv =>
              hI.notHandle (mem_of_lookup h2) hbt hlt hbv (hx x (List.mem_cons_self ..)) i rfl
            have hlT : t.env.lookup x = some b := by rw [hE, lookup_append_notin hxT]; exact h2
            have hev := eval_access (cx1 p o) (.field (.var "#t") "#f") finals 2 t
              (eval_finalsBase (cx1 p o) r finals bA E t hE) j hjl k'' (by simp at hk; omega)
            rw [assign_run_rw (cx1 p o) k'' x _ t b hlT ty hbt hnh finals[j] hev hlt.1]
            rw [cb_run x finals[j] t0 b0 h1 ty hb0] at hg ⊢
            obtain ⟨rc, hrc⟩ := conform_const ty finals[j]
            rw [hrc t0] at hg ⊢
            rw [hrc t]
            cases rc with
            | error ec =>
                exact ⟨rfl, hsame, E, hE, hN, ⟨hsame', henv⟩, hI, hLv⟩
            | ok v' =>
                dsimp only at hg ⊢
                have hok : ConformOk ty finals[j] v' := by
                  have := conform_spec ty finals[j] t0 t0 rfl
                  rw [hrc] at this
                  exact this.2
                have hR' : RR p F L [("#t", ⟨none, some (recV r finals)⟩), ("#a", bA)] N
                    { t0 with env := updateEnv x (fun b => { b with val := some v' }) t0.env }
                    { t with env := updateEnv x (fun b => { b with val := some v' }) t.env } := by
                  refine ⟨by rw [hsame], updateEnv x (fun b => { b with val := some v' }) E,
                    by rw [hE, updateEnv_append_notin hxT], by rw [updateEnv_fst]; exact hN,
                    ⟨⟨?_, EnvRev.update x _ henv⟩, ?_, ?_⟩⟩
                  · cases t; cases t0
                    simp only [St.mk.injEq] at hsame' ⊢
                    exact ⟨trivial, hsame'.2⟩
                  · refine hI.update fun b' w hb' hw t' ht' hp' => ?_
                    cases hw
                    have : b' = b := by
                      have := lookup_of_mem_nd hI.nd hb'
                      rw [h2] at this; exact (Option.some.inj this).symm
                    subst this
                    rw [hbt] at ht'; cases ht'
                    exact hok.1 hp'
                  · intro ps hps; exact (hLv ps hps).update x v'
                exact rebinds_sim r finals bA N xs (j + 1) (k'' + 1) _ _ hR' (by simp at hj; omega)
                  (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by simp at hk; omega) hg

/-! ## A step that can only be stuck -/

def SO (x : M α) : Prop := ∀ s e, ((ExceptT.run x).run s).1 = .error e → ¬ Good5 e

theorem SO.pure' (a : α) : SO (pure a : M α) := fun _ _ h => by cases h
theorem SO.stuck' (m : String) : SO (stuck m : M α) := fun _ _ h => by cases h; exact id
theorem SO.bind' {x : M α} {f : α → M β} (hx : SO x) (hf : ∀ a, SO (f a)) : SO (x >>= f) := by
  intro s e
  rw [run_bind_eq]
  have h := hx s
  revert h
  generalize (ExceptT.run x).run s = q
  obtain ⟨r, t⟩ := q
  cases r with
  | ok a => intro _; exact hf a t e
  | error e' => intro h he; cases he; exact h e rfl
theorem SO.forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a, SO (f a ⟨⟩)) :
    SO (forIn l ⟨⟩ f) := by
  induction l with
  | nil => exact SO.pure' _
  | cons a l ih =>
      rw [List.forIn_cons]
      refine SO.bind' (hf a) fun r => ?_
      cases r with
      | done b => exact SO.pure' _
      | yield b => exact ih

theorem checkModes_so (fn : Fn) (args : List Arg) : SO (checkModes fn args) := by
  unfold checkModes
  dsimp only
  have rest : SO (do
      forIn (fn.params.zip args) PUnit.unit cmBody
      let loans := args.filterMap fun | .loan x => some x | _ => none
      if loans.eraseDups.length != loans.length then stuck "variable loaned twice in one call" : M Unit) := by
    refine SO.bind' (SO.forIn' fun pa => ?_) fun _ => ?_
    · obtain ⟨q, a⟩ := pa
      simp only [cmBody]
      cases a <;> by_cases hq : q.isMutable = true <;> simp only [hq, ↓reduceIte, Bool.false_eq_true] <;>
        first | exact SO.pure' _ | exact SO.bind' (SO.stuck' _) fun _ => SO.pure' _
    · dsimp only
      split
      · exact SO.stuck' _
      · exact SO.pure' _
  split
  · exact SO.bind' (SO.stuck' _) fun _ => rest
  · exact rest

end Deloan
end Core
