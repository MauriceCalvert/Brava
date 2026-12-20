/-
Featherweight Brava — T5: facts about the loan copy's own steps.

Appending the final `return` to a block; evaluating the record of finals; `conform`
on that record; parameters live after `bindParams`.
-/
import Featherweight.T5Rel

namespace Core
namespace Deloan

open Core.Proof

/-! ## A block with something after it -/

theorem execBlock_append_ok (cx : Ctx) : ∀ (l1 l2 : List Stmt) (k : Nat) (s t : St),
    (ExceptT.run (execBlock cx k l1)).run s = (.ok (), t) →
      (ExceptT.run (execBlock cx k (l1 ++ l2))).run s = (ExceptT.run (execBlock cx (k - l1.length) l2)).run t
  | [], l2, 0, s, t, h => by rw [execBlock] at h; cases h
  | [], l2, k + 1, s, t, h => by
      rw [execBlock] at h
      · cases h; simp
      · exact Nat.succ_ne_zero _
  | _ :: _, _, 0, s, t, h => by rw [execBlock] at h; cases h
  | st :: ss, l2, k + 1, s, t, h => by
      rw [execBlock, run_bind_eq] at h
      rw [List.cons_append, execBlock, run_bind_eq]
      revert h
      generalize (ExceptT.run (execStmt cx k st)).run s = q
      obtain ⟨r, t1⟩ := q
      cases r with
      | ok _ =>
          intro h
          dsimp only at h ⊢
          rw [execBlock_append_ok cx ss l2 k t1 t h]
          simp
      | error _ => intro h; cases h

theorem execBlock_append_err (cx : Ctx) : ∀ (l1 l2 : List Stmt) (k : Nat) (s t : St) (e : Signal), e ≠ .fuel →
    (ExceptT.run (execBlock cx k l1)).run s = (.error e, t) →
      (ExceptT.run (execBlock cx k (l1 ++ l2))).run s = (.error e, t)
  | [], l2, 0, s, t, e, he, h => by rw [execBlock] at h; cases h; exact absurd rfl he
  | [], l2, k + 1, s, t, e, he, h => by
      rw [execBlock] at h
      · cases h
      · exact Nat.succ_ne_zero _
  | _ :: _, _, 0, s, t, e, he, h => by rw [execBlock] at h; cases h; exact absurd rfl he
  | st :: ss, l2, k + 1, s, t, e, he, h => by
      rw [execBlock, run_bind_eq] at h
      rw [List.cons_append, execBlock, run_bind_eq]
      revert h
      generalize (ExceptT.run (execStmt cx k st)).run s = q
      obtain ⟨r, t1⟩ := q
      cases r with
      | ok _ =>
          intro h
          dsimp only at h ⊢
          exact execBlock_append_err cx ss l2 k t1 t e he h
      | error _ => intro h; exact h

/-! ## The record of finals -/

theorem readAll_cons (q : Param) (ps : List Param) (e : BEnv) (b : Binding) (v : Val)
    (h1 : e.lookup q.name = some b) (h2 : b.val = some v) (fins : List Val) (h : readAll ps e = some fins) :
    readAll (q :: ps) e = some (v :: fins) := by
  unfold readAll at h ⊢
  rw [List.mapM_cons, h1, Option.bind_some, h2, h]
  rfl

theorem readAll_live {ps : List Param} {e : BEnv} (h : LiveP ps e) : ∃ fins, readAll ps e = some fins := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons q ps ih =>
      obtain ⟨b, v, h1, h2⟩ := h q (List.mem_cons_self ..)
      obtain ⟨fins, hf⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      exact ⟨v :: fins, readAll_cons q ps e b v h1 h2 fins hf⟩

theorem readAll_inv : ∀ {ps : List Param} {e : BEnv} {fins : List Val}, readAll ps e = some fins →
    fins.length = ps.length ∧ ∀ (i : Nat) (q : Param) (v : Val), ps[i]? = some q → fins[i]? = some v →
      ∃ b, e.lookup q.name = some b ∧ b.val = some v
  | [], e, fins, h => by cases h; exact ⟨rfl, fun i q v hq _ => by simp at hq⟩
  | q :: ps, e, fins, h => by
      unfold readAll at h
      rw [List.mapM_cons] at h
      cases h1 : e.lookup q.name with
      | none => rw [h1] at h; simp at h
      | some b =>
          rw [h1] at h
          cases h2 : b.val with
          | none => rw [Option.bind_some, h2] at h; simp at h
          | some v =>
              rw [Option.bind_some, h2] at h
              cases h3 : List.mapM (fun q => (e.lookup q.name).bind (·.val)) ps with
              | none => rw [h3] at h; simp at h
              | some vs =>
                  rw [h3] at h
                  have h' : some (v :: vs) = some fins := h
                  cases h'
                  obtain ⟨hl, hr⟩ := readAll_inv (ps := ps) (e := e) h3
                  refine ⟨by simp [hl], fun i q' v' hq hv => ?_⟩
                  cases i with
                  | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq hv
                      subst hq; subst hv
                      exact ⟨b, h1, h2⟩
                  | succ i => exact hr i q' v' (by simpa using hq) (by simpa using hv)

/-- The chain of finals evaluates to the chain of their values. -/
theorem eval_chain (cx : Ctx) : ∀ (ps : List Param) (fins : List Val) (j : Nat) (s : St),
    readAll ps s.env = some fins → 3 * ps.length + 2 ≤ j →
    (ExceptT.run (evalExpr cx j (chainE (ps.map fun q => .var q.name)))).run s = (.ok (chainV fins), s)
  | [], fins, j, s, h, hj => by
      cases h
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [List.map_nil, chainE, evalExpr]
      show (ExceptT.run (do pure (Val.record "#N" (← evalFields cx (j + 1) [])))).run s = _
      rw [evalFields]
      · rfl
      · exact Nat.succ_ne_zero _
  | q :: ps, fins, j, s, h, hj => by
      unfold readAll at h
      rw [List.mapM_cons] at h
      cases h1 : s.env.lookup q.name with
      | none => rw [h1] at h; simp at h
      | some b =>
          rw [h1] at h
          cases h2 : b.val with
          | none => rw [Option.bind_some, h2] at h; simp at h
          | some v =>
              rw [Option.bind_some, h2] at h
              cases h3 : List.mapM (fun q => (s.env.lookup q.name).bind (·.val)) ps with
              | none => rw [h3] at h; simp at h
              | some vs =>
                  rw [h3] at h
                  have h' : some (v :: vs) = some fins := h
                  cases h'
                  simp only [List.length_cons] at hj
                  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
                  have hrest := eval_chain cx ps vs k s h3 (by omega)
                  rw [List.map_cons, chainE, evalExpr]
                  show (ExceptT.run (do pure (Val.record "#C" (← evalFields cx (k + 2) _)))).run s = _
                  rw [evalFields, run_bind_eq, run_bind_eq]
                  have hv : (ExceptT.run (evalExpr cx (k + 1) (.var q.name))).run s = (.ok v, s) := by
                    rw [evalExpr, readVar_run, h1]
                    obtain ⟨bt, bv⟩ := b
                    simp only at h2; subst h2; rfl
                  rw [hv]
                  dsimp only
                  rw [run_bind_eq, evalFields, run_bind_eq, hrest]
                  dsimp only
                  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                  rw [run_bind_eq, evalFields]
                  · rfl
                  · exact Nat.succ_ne_zero _

/-- The loan copy's `return`: its expression, then the finals. -/
theorem eval_recE (cx : Ctx) (e : Expr) (ps : List Param) (fins : List Val) (k : Nat) (s : St)
    (hr : readAll ps s.env = some fins) (hk : 3 * ps.length + 2 ≤ k) :
    (ExceptT.run (evalExpr cx (k + 3) (recE e ps))).run s =
      match (ExceptT.run (evalExpr cx (k + 1) e)).run s with
      | (.ok v, t) => (.ok (recV v fins), t)
      | (.error x, t) => (.error x, t) := by
  rw [recE, evalExpr]
  show (ExceptT.run (do pure (Val.record "#L" (← evalFields cx (k + 2) _)))).run s = _
  rw [evalFields, run_bind_eq, run_bind_eq]
  have henv := (eval_env cx (k + 1)).1 e s
  revert henv
  generalize (ExceptT.run (evalExpr cx (k + 1) e)).run s = q
  obtain ⟨r, t⟩ := q
  intro henv
  simp only at henv
  cases r with
  | error x => rfl
  | ok v =>
      dsimp only
      rw [run_bind_eq, evalFields, run_bind_eq]
      have hch := eval_chain cx ps fins k t (by rw [henv]; exact hr) hk
      rw [hch]
      dsimp only
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [run_bind_eq, evalFields]
      · rfl
      · exact Nat.succ_ne_zero _

/-! ## `conform` on the loan copy's record -/

theorem hasTy_chain : ∀ {ts : List Ty} {fins : List Val}, All2 HasTy ts fins → HasTy (chainTy ts) (chainV fins)
  | [], [], .nil => .record .nil
  | _ :: _, _ :: _, .cons h r => .record (.cons h (.cons (hasTy_chain r) .nil))

theorem conform_recTy (fn : Fn) (v : Val) (fins : List Val) (hf : All2 HasTy ((muts fn).map (·.ty)) fins) (s : St) :
    (ExceptT.run (conform (recTy fn) (recV v fins))).run s =
      match (ExceptT.run (conform (fn.result.getD .boolean) v)).run s with
      | (.ok v', t) => (.ok (recV v' fins), t)
      | (.error x, t) => (.error x, t) := by
  have hc := conform_of_hasTy s (hasTy_chain hf)
  have hst1 := conform_st (fn.result.getD .boolean) v s
  unfold recTy recV
  rw [conform]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [← bind_pure_comp, conformFields]
  simp only [beq_self_eq_true, ↓reduceIte, run_bind_eq]
  revert hst1
  generalize (ExceptT.run (conform (fn.result.getD .boolean) v)).run s = q
  obtain ⟨r, t⟩ := q
  intro hst1
  simp only at hst1
  subst hst1
  cases r with
  | error x => rfl
  | ok v' =>
      dsimp only
      rw [conformFields]
      simp only [beq_self_eq_true, ↓reduceIte, run_bind_eq]
      have := hc t rfl
      revert this
      generalize (ExceptT.run (conform (chainTy ((muts fn).map (·.ty))) (chainV fins))).run t = q
      obtain ⟨r, t'⟩ := q
      cases r with
      | error _ => intro h; exact h.elim
      | ok w =>
          intro h
          obtain ⟨h1, h2⟩ := h
          subst h1; subst h2
          rw [conformFields]
          rfl

theorem checkPos_recTy (fn : Fn) (x : Val) : checkPos (recTy fn) x = pure () := by
  unfold recTy checkPos; rfl

/-! ## The parameters are live after binding them -/

def Alive (x : String) (e : BEnv) : Prop := ∃ b v, e.lookup x = some b ∧ b.val = some v

theorem alive_cons {x y : String} {e : BEnv} {b : Binding} (h : Alive x e) (hl : (e.lookup y).isSome = false) :
    Alive x ((y, b) :: e) := by
  obtain ⟨c, v, h1, h2⟩ := h
  have hxy : x ≠ y := by
    intro he; subst he; rw [h1] at hl; cases hl
  exact ⟨c, v, by rw [List.lookup_cons, beq_false_of_ne hxy]; exact h1, h2⟩

theorem declare_alive {x : String} {ty : Option Ty} {v : Val} {s t : St} {u : Unit}
    (h : (ExceptT.run (declare x ty v)).run s = (.ok u, t)) :
    (∀ y, Alive y s.env → Alive y t.env) ∧ Alive x t.env := by
  rw [declare_run] at h
  split at h
  · cases h
  · rename_i hl
    cases h
    refine ⟨fun y hy => alive_cons hy ((Bool.not_eq_true _).mp hl), ⟨⟨ty, some v⟩, v, by simp, rfl⟩⟩

def bpBody (qv : Param × Val) (_ : PUnit) : M (ForInStep PUnit) :=
  match qv with
  | (p, v) => do
    let v ← conform p.ty v
    checkPos p.ty v
    declare p.name (some p.ty) v
    declare (p.name ++ "'old") none v
    pure (ForInStep.yield PUnit.unit)

theorem bindParams_eq (fn : Fn) (vs : List Val) :
    bindParams fn vs = (forIn (fn.params.zip vs) PUnit.unit bpBody >>= fun _ => pure ()) := rfl

theorem bp_step (qv : Param × Val) {s t : St} {y : ForInStep PUnit}
    (h : (ExceptT.run (bpBody qv ⟨⟩)).run s = (.ok y, t)) :
    (∀ x, Alive x s.env → Alive x t.env) ∧ Alive qv.1.name t.env ∧ y = .yield ⟨⟩ := by
  obtain ⟨q, v⟩ := qv
  unfold bpBody at h
  dsimp only at h
  rw [run_bind_eq] at h
  have hc := conform_st q.ty v s
  revert h hc
  generalize (ExceptT.run (conform q.ty v)).run s = c
  obtain ⟨rc, s1⟩ := c
  intro h hc
  simp only at hc
  subst s1
  cases rc with
  | error _ => cases h
  | ok v' =>
      dsimp only at h
      rw [run_bind_eq] at h
      have hp := checkPos_sig q.ty v' s s rfl
      revert h hp
      generalize (ExceptT.run (checkPos q.ty v')).run s = c
      obtain ⟨rp, s2⟩ := c
      intro h hp
      cases rp with
      | error _ => cases h
      | ok _ =>
          simp only [Post] at hp
          subst s2
          dsimp only at h
          rw [run_bind_eq] at h
          revert h
          generalize hd : (ExceptT.run (declare q.name (some q.ty) v')).run s = c
          obtain ⟨rd, s3⟩ := c
          intro h
          cases rd with
          | error _ => cases h
          | ok u =>
              obtain ⟨hd1, hd2⟩ := declare_alive hd
              dsimp only at h
              rw [run_bind_eq] at h
              revert h
              generalize hd' : (ExceptT.run (declare (q.name ++ "'old") none v')).run s3 = c
              obtain ⟨rd', s4⟩ := c
              intro h
              cases rd' with
              | error _ => cases h
              | ok u' =>
                  obtain ⟨hd3, _⟩ := declare_alive hd'
                  cases h
                  exact ⟨fun x hx => hd3 x (hd1 x hx), hd3 _ hd2, rfl⟩

theorem bp_loop : ∀ (l : List (Param × Val)) {s t : St},
    (ExceptT.run (forIn l PUnit.unit bpBody)).run s = (.ok (), t) →
      (∀ x, Alive x s.env → Alive x t.env) ∧ ∀ qv ∈ l, Alive qv.1.name t.env
  | [], s, t, h => by cases h; exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | qv :: l, s, t, h => by
      rw [List.forIn_cons, run_bind_eq] at h
      revert h
      generalize hb : (ExceptT.run (bpBody qv ⟨⟩)).run s = c
      obtain ⟨rb, s1⟩ := c
      intro h
      cases rb with
      | error _ => cases h
      | ok y =>
          obtain ⟨h1, h2, hy⟩ := bp_step qv hb
          subst hy
          · dsimp only at h
            obtain ⟨h3, h4⟩ := bp_loop l h
            refine ⟨fun x hx => h3 x (h1 x hx), fun qv' hm => ?_⟩
            cases hm with
            | head => exact h3 _ h2
            | tail _ hm => exact h4 qv' hm

theorem mem_zip_left {α β : Type} {a : α} : ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length → a ∈ l1 →
    ∃ b, (a, b) ∈ l1.zip l2
  | [], _, _, h => by cases h
  | x :: l1, [], hl, _ => by cases hl
  | x :: l1, y :: l2, hl, h => by
      cases h with
      | head => exact ⟨y, List.mem_cons_self ..⟩
      | tail _ h =>
          obtain ⟨b, hb⟩ := mem_zip_left (l2 := l2) (by simpa using hl) h
          exact ⟨b, List.mem_cons_of_mem _ hb⟩

theorem bindParams_live (fn : Fn) (vs : List Val) {s t : St} (hl : fn.params.length = vs.length)
    (h : (ExceptT.run (bindParams fn vs)).run s = (.ok (), t)) : ∀ q ∈ fn.params, Alive q.name t.env := by
  rw [bindParams_eq, run_bind_eq] at h
  revert h
  generalize hf : (ExceptT.run (forIn (fn.params.zip vs) PUnit.unit bpBody)).run s = c
  obtain ⟨r, t1⟩ := c
  intro h
  cases r with
  | error _ => cases h
  | ok u =>
      cases h
      obtain ⟨_, h2⟩ := bp_loop _ hf
      intro q hq
      obtain ⟨v, hv⟩ := mem_zip_left hl hq
      exact h2 (q, v) hv

theorem readVars_run (ps : List Param) (s : St) {fins : List Val}
    (h : ((ExceptT.run (ps.mapM fun q => readVar q.name)).run s).1 = .ok fins) : readAll ps s.env = some fins := by
  induction ps generalizing fins with
  | nil => cases h; rfl
  | cons q ps ih =>
      rw [List.mapM_cons, run_bind_eq, readVar_run] at h
      revert h
      rcases hq : s.env.lookup q.name with _ | ⟨bt, _ | v⟩
      · intro h; cases h
      · intro h; cases h
      · intro h
        dsimp only at h
        rw [run_bind_eq] at h
        revert h ih
        generalize (ExceptT.run (ps.mapM fun q => readVar q.name)).run s = c
        obtain ⟨r, t⟩ := c
        cases r with
        | error _ => intro _ h; cases h
        | ok vs =>
            intro ih h
            cases h
            exact readAll_cons q ps s.env ⟨bt, some v⟩ v hq rfl vs (ih rfl)

theorem readAll_rev {LN : List String} {ps : List Param} {e0 e : BEnv} (hr : EnvRev LN e0 e) {fins : List Val}
    (h : readAll ps e0 = some fins) : readAll ps e = some fins := by
  unfold readAll at h ⊢
  refine mapM_mono (fun q v hv => ?_) h
  cases h1 : e0.lookup q.name with
  | none => rw [h1] at hv; cases hv
  | some b0 =>
      rw [h1] at hv
      obtain ⟨b, hb, hbv, _⟩ := EnvRev.val hr h1 hv
      rw [hb]; exact hbv

theorem mapM_mono_mem {g g' : Param → Option Val} :
    ∀ {ps : List Param} {fins : List Val}, (∀ q ∈ ps, ∀ v, g' q = some v → g q = some v) →
      ps.mapM g' = some fins → ps.mapM g = some fins
  | [], _, _, h => h
  | q :: ps, fins, hg, h => by
      rw [List.mapM_cons] at h ⊢
      cases h1 : g' q with
      | none => rw [h1] at h; simp at h
      | some v =>
          rw [h1] at h
          rw [hg q (List.mem_cons_self ..) v h1]
          cases h2 : ps.mapM g' with
          | none => rw [h2] at h; simp at h
          | some vs =>
              rw [h2] at h
              rw [mapM_mono_mem (fun q hq => hg q (List.mem_cons_of_mem _ hq)) h2]
              exact h

theorem readAll_result {ps : List Param} {e : BEnv} {b : Binding} (hps : ∀ q ∈ ps, q.name ≠ "result")
    {fins : List Val} (h : readAll ps (("result", b) :: e) = some fins) : readAll ps e = some fins := by
  unfold readAll at h ⊢
  refine mapM_mono_mem (fun q hq v hv => ?_) h
  rw [List.lookup_cons, beq_false_of_ne (hps q hq)] at hv
  exact hv

end Deloan
end Core
