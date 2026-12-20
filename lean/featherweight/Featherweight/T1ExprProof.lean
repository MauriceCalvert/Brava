/-
Featherweight Brava — T1 for expressions, case by case: from fuel `n` (expressions, argument
lists, field lists, calls), expressions are never stuck at fuel `n + 1`.
-/
import Featherweight.T1Expr

namespace Core

open Core.Proof

/-! ## Reading the frame -/

theorem readVar_live {x : String} {s0 : St} {b : Binding} {v : Val} (hb : s0.env.lookup x = some b)
    (hv : b.val = some v) : Hoare (· = s0) (readVar x) (fun w s => s = s0 ∧ w = v) (fun _ _ => False) := by
  unfold readVar lookup
  refine Hoare.bind' (R := fun b' s => s = s0 ∧ b' = b) (Hoare.bind' Hoare.get' fun st => ?_) fun b' => ?_
  · refine Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
    subst h1; subst e1
    rw [hb]
    exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  · refine Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
    subst e1; rw [hv]; exact Hoare.pure' fun _ h => ⟨h.trans h1, rfl⟩

theorem lookup_live {x : String} {s0 : St} {b : Binding} (hb : s0.env.lookup x = some b) :
    Hoare (· = s0) (lookup x) (fun b' s => s = s0 ∧ b' = b) (fun _ _ => False) := by
  unfold lookup
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst h1; subst e1
  rw [hb]
  exact Hoare.pure' fun _ h => ⟨h, rfl⟩

/-! ## Typing -/

theorem typed_infer1 {fc : FnCx} {Γ : Env} {ap : Bool} {e : Expr} {T : Ty} (h : TypedAt fc Γ ap e T)
    (hv : ∀ v, e ≠ .val v) (hr : ∀ n fs, e ≠ .record n fs) (hi : ∀ t p, e ≠ .inject t p) :
    ∃ T0, infer fc Γ ap e = .ok T0 ∧ (∀ (p : Program) v, WT p T0 v → WT p T v) ∧
      ∀ env v, ValTy env T0 v → ValTy env T v := by
  rcases h with h | h
  · exact ⟨T, h, fun _ _ h => h, fun _ _ h => h⟩
  · rcases check_cases h with ⟨v, rfl, _⟩ | ⟨n, fs, _, _, rfl, _⟩ | ⟨t, p, _, _, _, rfl, _⟩ | ⟨te, hte, hf⟩
    · exact absurd rfl (hv v)
    · exact absurd rfl (hr n fs)
    · exact absurd rfl (hi t p)
    · exact ⟨te, hte, fun _ _ h => fits_wt h hf, fun _ _ h => fits_valTy hf h⟩

theorem EPost1.up {p : Program} {s : St} {T0 T : Ty} {r : Except Signal Val × St} (h : EPost1 p s T0 r)
    (hw : ∀ v, WT p T0 v → WT p T v) (hv : ∀ v, ValTy s.env T0 v → ValTy s.env T v) : EPost1 p s T r := by
  obtain ⟨q, s'⟩ := r
  cases q with
  | ok v => exact ⟨hw v h.1, hv v h.2.1, h.2.2⟩
  | error e => exact h

/-! ## Handles in a value: literals and primitives -/

mutual
/-- A literal holds no handle (`valFits` admits none). -/
theorem valFitsS_handles {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → v.handles = []) :
    ∀ {t : Ty} {v : Val}, valFitsS rec t v = true → v.handles = []
  | t, v, h => by
    by_cases hn : ∃ n g, t = .named n g
    · obtain ⟨n, g, rfl⟩ := hn
      rcases valFitsS_named h with ⟨m, fts, hu, hr⟩ | ⟨m, ms, hu, hr⟩
      · exact hrec hr
      · exact hrec hr
    unfold valFitsS at h
    split at h
    all_goals first
      | (cases h; done)
      | rfl
      | (rw [Val.handles]; exact valFitsS_handles hrec h)
      | (rw [Val.handles]; exact handlesList_nil fun w hw => valFitsS_handles hrec (List.all_eq_true.mp h w hw))
      | (simp only [Bool.and_eq_true] at h
         rw [Val.handles]; exact handlesList_nil fun w hw => valFitsS_handles hrec (List.all_eq_true.mp h.1.2 w hw))
      | (simp only [Bool.and_eq_true] at h
         rw [Val.handles]
         exact handlesPairs_nil (fun kv hkv => valFitsS_handles hrec (by
             have := List.all_eq_true.mp h.1.2 kv hkv
             simp only [Bool.and_eq_true] at this; exact this.1))
           (fun kv hkv => valFitsS_handles hrec (by
             have := List.all_eq_true.mp h.1.2 kv hkv
             simp only [Bool.and_eq_true] at this; exact this.2)))
      | (simp only [Bool.and_eq_true] at h
         rw [Val.handles]; exact fieldValsFitS_handles hrec h.2)
      | (rw [Val.handles]; exact memberFitsS_handles hrec h)
      | (exfalso; exact hn ⟨_, _, rfl⟩)

theorem fieldValsFitS_handles {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → v.handles = []) : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)},
    fieldValsFitS rec fts fvs = true → Val.handlesFields fvs = []
  | [], [], _ => rfl
  | (f, t) :: fts, (g, v) :: fvs, h => by
      simp only [fieldValsFitS, Bool.and_eq_true] at h
      rw [Val.handlesFields, valFitsS_handles hrec h.1.2, fieldValsFitS_handles hrec h.2]; rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [fieldValsFitS] at h

theorem memberFitsS_handles {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → v.handles = []) {tag : String} {p : Val} :
    ∀ {ms : List (String × Ty)}, memberFitsS rec tag p ms = true → p.handles = []
  | [], h => by simp [memberFitsS] at h
  | (m, t') :: ms, h => by
      simp only [memberFitsS] at h
      split at h
      · exact valFitsS_handles hrec h
      · exact memberFitsS_handles hrec h
end

theorem valFitsN_handles : ∀ (n : Nat) {t : Ty} {v : Val}, valFitsN n t v = true → v.handles = []
  | 0, _, _, h => by simp [valFitsN] at h
  | n + 1, _, _, h => valFitsS_handles (fun h' => valFitsN_handles n h') h

/-- A literal holds no handle (`valFits` admits none). -/
theorem valFits_handles {t : Ty} {v : Val} (h : valFits t v = true) : v.handles = [] :=
  valFitsN_handles _ h

theorem literalFits_handles {p : Program} {t : Ty} {v : Val} (h : literalFits p t v = true) : v.handles = [] := by
  unfold literalFits at h
  split at h
  · rename_i ps r _ _ f env
    unfold closureFits at h
    split at h
    · split at h
      · simp only [Bool.and_eq_true] at h
        rw [Val.handles]; exact valFits_handles h.1.2
      · cases h
    · cases h
  · exact valFits_handles h

/-- What `infer` gives a list literal: every element a code point, the type `List(CodePoint)`. -/
theorem infer_list_lit {fc : FnCx} {Γ : Env} {ap : Bool} {vs : List Val} {T : Ty}
    (h : infer fc Γ ap (.val (.list vs)) = .ok T) : vs.all codePointLit = true ∧ T = .list codePointTy := by
  simp only [infer] at h
  split at h
  · rename_i hv
    simp [pure, Except.pure] at h
    exact ⟨hv, h.symm⟩
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

/-- A list of code point literals is a `List(CodePoint)`. -/
theorem cpLits_wt {p : Program} {vs : List Val} (h : vs.all codePointLit = true) :
    WT p (.list codePointTy) (.list vs) :=
  .list fun w hw => by
    have := List.all_eq_true.mp h w hw
    cases w <;> simp [codePointLit] at this
    first | exact .range | (unfold codePointTy; exact .range)

/-- A list of code point literals holds no handle. -/
theorem cpLits_handles {vs : List Val} (h : vs.all codePointLit = true) : (Val.list vs).handles = [] := by
  rw [Val.handles]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have hv : ∃ n, v = .int n := by
        cases v <;> simp [codePointLit] at h1 <;> exact ⟨_, rfl⟩
      obtain ⟨n, rfl⟩ := hv
      have := ih h2
      simp [Val.handlesList, Val.handles, this]

/-- A literal expression holds no handle. -/
theorem typedVal_handles {fc : FnCx} {Γ : Env} {ap : Bool} {v : Val} {T : Ty} (h : TypedAt fc Γ ap (.val v) T) :
    v.handles = [] := by
  rcases h with h | h
  · by_cases hl : ∃ vs, v = .list vs
    · obtain ⟨vs, rfl⟩ := hl
      exact cpLits_handles (infer_list_lit h).1
    · cases v <;> simp [infer] at h <;> first | rfl | exact absurd ⟨_, rfl⟩ hl
  · rcases check_cases h with ⟨w, e, hl⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ | ⟨te, hte, _⟩
    · cases e; exact literalFits_handles hl
    · cases e
    · cases e
    · by_cases hl : ∃ vs, v = .list vs
      · obtain ⟨vs, rfl⟩ := hl
        exact cpLits_handles (infer_list_lit hte).1
      · cases v <;> simp [infer] at hte <;> first | rfl | exact absurd ⟨_, rfl⟩ hl

/-- A primitive other than `index` and `append` has a handle-free type in any position. -/
theorem infer_prim_noHandle {fc : FnCx} {Γ : Env} {ap : Bool} {op : Prim} {args : List Expr} {T : Ty}
    (hinf : infer fc Γ ap (.prim op args) = .ok T) (hi : op ≠ .index) (ha : op ≠ .append)
    (hit : ¬(op = .iterOf ∨ op = .iterNext ∨ op = .iterAdvance)) : T.hasHandle = false := by
  unfold infer at hinf
  split at hinf
  all_goals (try dsimp only at hinf)
  all_goals (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and, and_false,
    exists_false] at hinf)
  all_goals decomp
  all_goals (try subst hinf)
  all_goals first
    | nhclose
    | exact absurd rfl hi
    | exact absurd rfl ha
    | exact absurd (.inl rfl) hit
    | exact absurd (.inr (.inl rfl)) hit
    | exact absurd (.inr (.inr rfl)) hit

theorem infer_index_inv {fc : FnCx} {Γ : Env} {ap : Bool} {args : List Expr} {T : Ty}
    (hinf : infer fc Γ ap (.prim .index args) = .ok T) : ∃ a b, args = [a, b] ∧ infer fc Γ true a = .ok (.list T) := by
  match args, hinf with
  | [a, b], hinf =>
      unfold infer at hinf
      simp only [except_bind_eq_ok] at hinf
      obtain ⟨ta, hta, hinf⟩ := hinf
      split at hinf
      · rename_i t
        simp only [except_bind_eq_ok] at hinf
        obtain ⟨_, _, hinf⟩ := hinf
        split at hinf
        · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hinf
        · simp only [except_pure_eq_ok] at hinf; subst hinf; exact ⟨a, b, rfl, hta⟩
      · simp at hinf
  | [], hinf | [_], hinf | _ :: _ :: _ :: _, hinf => unfold infer at hinf; simp at hinf

theorem infer_append_inv {fc : FnCx} {Γ : Env} {ap : Bool} {args : List Expr} {T : Ty}
    (hinf : infer fc Γ ap (.prim .append args) = .ok T) :
    ∃ a b et, args = [a, b] ∧ infer fc Γ ap a = .ok (.list et) ∧ check fc Γ ap b et = .ok () ∧ T = .list et := by
  match args, hinf with
  | [a, b], hinf =>
      unfold infer at hinf
      simp only [except_bind_eq_ok] at hinf
      obtain ⟨ta, hta, hinf⟩ := hinf
      split at hinf
      · rename_i et
        simp only [except_bind_eq_ok, except_pure_eq_ok] at hinf
        obtain ⟨u, hcb, rfl⟩ := hinf; exact ⟨a, b, et, rfl, hta, hcb, rfl⟩
      · simp at hinf
  | [], hinf | [_], hinf | _ :: _ :: _ :: _, hinf => unfold infer at hinf; simp at hinf

theorem handlesPairs_entries : ∀ {es : List (Val × Val)} {i : HandleId},
    i ∈ Val.handlesList (es.map fun kv => entryVal kv.1 kv.2) → i ∈ Val.handlesPairs es
  | [], _, h => by simp [Val.handlesList] at h
  | (k, v) :: es, i, h => by
      simp only [List.map_cons, Val.handlesList, entryVal, Val.handles, Val.handlesFields,
        List.mem_append, List.append_nil] at h
      simp only [Val.handlesPairs, List.mem_append]
      rcases h with (h | h) | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (handlesPairs_entries h)

theorem strElems_handles {s : String} {i : HandleId} (h : i ∈ Val.handlesList (strElems s)) : False := by
  obtain ⟨w, hw, hi⟩ := mem_handlesList.mp h
  simp only [strElems, List.mem_map] at hw
  obtain ⟨c, _, rfl⟩ := hw
  simp [codePointVal, Val.handles] at hi

/-- An iterator, its next element and its advance carry only handles of their operand: they
borrow the collection's elements (R-10-LOOP-4, R-15-WITH-17). -/
theorem iterPrim_handles {op : Prim} (hop : op = .iterOf ∨ op = .iterNext ∨ op = .iterAdvance)
    {va v : Val} {s s' : St} (h : (ExceptT.run (evalPrim op [va])).run s = (.ok v, s')) :
    ∀ i ∈ v.handles, i ∈ va.handles := by
  intro i hi
  rcases hop with rfl | rfl | rfl
  all_goals (cases va <;> (try (rename_i p _; cases p)) <;>
    simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h))
  all_goals first
    | (simp only [Val.handles] at hi ⊢; exact hi)
    | (simp only [Val.handles] at hi ⊢; exact handlesPairs_entries hi)
    | (simp only [Val.handles] at hi ⊢; exact (strElems_handles hi).elim)
    | (split at hi
       · simp only [Val.handles] at hi ⊢; exact mem_handlesList.mpr ⟨_, List.mem_of_getElem? ‹_›, hi⟩
       · simp [Val.handles] at hi)

theorem index_mem {ws : List Val} {vi v : Val} {s s' : St}
    (h : (ExceptT.run (evalPrim .index [.list ws, vi])).run s = (.ok v, s')) : v ∈ ws := by
  cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
  split at h
  · cases h; rename_i k hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
    obtain ⟨j, _, hj⟩ := hk
    exact List.mem_of_getElem? hj
  · cases h

theorem append_eq {ws : List Val} {vw v : Val} {s s' : St}
    (h : (ExceptT.run (evalPrim .append [.list ws, vw])).run s = (.ok v, s')) : v = .list (ws ++ [vw]) := by
  simp only [evalPrim] at h
  obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
  rfl

/-! ## The invariant after a step -/

section steps
variable {p : Program} {Γ : Env}

theorem step_expr {cx : Ctx} {n : Nat} {e : Expr} {s s1 : St} {r : Except Signal Val}
    (h : (ExceptT.run (evalExpr cx n e)).run s = (r, s1)) (hinv : EInv1 p Γ s) (hl : s1.live.Perm s.live) :
    EInv1 p Γ s1 := by
  have he := (eval_env cx n).1 e s
  have ho := (ownAt cx n).expr e s hinv.own
  rw [h] at he ho
  exact hinv.step he hl (by cases r <;> exact ho)

theorem step_args {cx : Ctx} {n : Nat} {as : List Expr} {s s1 : St} {r : Except Signal (List Val)}
    (h : (ExceptT.run (evalArgs cx n as)).run s = (r, s1)) (hinv : EInv1 p Γ s) (hl : s1.live.Perm s.live) :
    EInv1 p Γ s1 := by
  have he := (eval_env cx n).2.1 as s
  have ho := (ownAt cx n).args as s hinv.own
  rw [h] at he ho
  exact hinv.step he hl (by cases r <;> exact ho)

theorem step_fields {cx : Ctx} {n : Nat} {fs : List (String × Expr)} {s s1 : St}
    {r : Except Signal (List (String × Val))}
    (h : (ExceptT.run (evalFields cx n fs)).run s = (r, s1)) (hinv : EInv1 p Γ s) (hl : s1.live.Perm s.live) :
    EInv1 p Γ s1 := by
  have he := (eval_env cx n).2.2 fs s
  have ho := (ownAt cx n).fields fs s hinv.own
  rw [h] at he ho
  exact hinv.step he hl (by cases r <;> exact ho)

theorem env_expr {cx : Ctx} {n : Nat} {e : Expr} {s s1 : St} {r : Except Signal Val}
    (h : (ExceptT.run (evalExpr cx n e)).run s = (r, s1)) : s1.env = s.env := by
  have he := (eval_env cx n).1 e s; rw [h] at he; exact he

theorem env_args {cx : Ctx} {n : Nat} {as : List Expr} {s s1 : St} {r : Except Signal (List Val)}
    (h : (ExceptT.run (evalArgs cx n as)).run s = (r, s1)) : s1.env = s.env := by
  have he := (eval_env cx n).2.1 as s; rw [h] at he; exact he

theorem env_fields {cx : Ctx} {n : Nat} {fs : List (String × Expr)} {s s1 : St}
    {r : Except Signal (List (String × Val))}
    (h : (ExceptT.run (evalFields cx n fs)).run s = (r, s1)) : s1.env = s.env := by
  have he := (eval_env cx n).2.2 fs s; rw [h] at he; exact he

end steps

/-! ## Fuel 0 -/

theorem exprOK1_zero (cx : Ctx) : ExprOK1 cx 0 := by
  intro _ _ s _ _ _ _ _ _
  rw [evalExpr]; exact ⟨trivial, fun _ h => by cases h⟩

theorem argsOK1_zero (cx : Ctx) : ArgsOK1 cx 0 := by
  intro _ _ s _ _ _ _
  rw [evalArgs]; exact ⟨trivial, fun _ h => by cases h⟩

theorem fieldsOK1_zero (cx : Ctx) : FieldsOK1 cx 0 := by
  intro _ _ s _ _ _ _
  rw [evalFields]; exact ⟨trivial, fun _ h => by cases h⟩

/-! ## Argument and field lists -/

theorem argsOK1_succ {cx : Ctx} {n : Nat} (ihE : ExprOK1 cx n) (ihA : ArgsOK1 cx n) : ArgsOK1 cx (n + 1) := by
  intro fc Γ s args hP hinv hty
  cases args with
  | nil =>
      rw [evalArgs]; exact ⟨.nil, List.Perm.refl _⟩; exact Nat.succ_ne_zero _
  | cons a as =>
      obtain ⟨ap, Ta, hta⟩ := hty a (List.mem_cons_self ..)
      rw [evalArgs]
      refine run_bind_cases (fun v s1 h1 => ?_) (fun e s1 h1 => ?_)
      · have hE := ihE fc Γ s a Ta ap hP hinv hta
        rw [h1] at hE
        obtain ⟨_, _, hhl, hl1⟩ := hE
        have hinv1 := step_expr h1 hinv hl1
        have he1 := env_expr h1
        refine run_bind_cases (fun vs s2 h2 => ?_) (fun e s2 h2 => ?_)
        · have hA := ihA fc Γ s1 as hP hinv1 (fun b hb => hty b (List.mem_cons_of_mem _ hb))
          rw [h2] at hA
          obtain ⟨hall, hl2⟩ := hA
          refine ⟨.cons ⟨fun ap' Ta' ht' => ?_, fun x hx => ?_, hhl⟩ ?_, hl2.trans hl1⟩
          · have := ihE fc Γ s a Ta' ap' hP hinv ht'
            rw [h1] at this
            exact ⟨this.1, this.2.1⟩
          · subst hx
            have hv := (readVar_post x s s rfl)
            have : evalExpr cx n (.var x) = readVar x := by
              cases n with
              | zero => rw [evalExpr] at h1; cases h1
              | succ m => rw [evalExpr]
            rw [this] at h1
            rw [h1] at hv
            obtain ⟨_, b, hb, hbv⟩ := hv
            exact ⟨b, hb, hbv⟩
          · refine All2.imp (fun b w h => ?_) hall
            obtain ⟨h1', h2', h3'⟩ := h
            exact ⟨fun ap Ta ht => by rw [← he1]; exact h1' ap Ta ht, fun x hx => by
              rw [← he1]; exact h2' x hx, fun i hi => hl1.mem_iff.mp (h3' i hi)⟩
        · have hA := ihA fc Γ s1 as hP hinv1 (fun b hb => hty b (List.mem_cons_of_mem _ hb))
          rw [h2] at hA
          exact ⟨hA.1, fun q hq => (hA.2 q hq).trans hl1⟩
      · have hE := ihE fc Γ s a Ta ap hP hinv hta
        rw [h1] at hE
        exact hE

theorem fieldsOK1_succ {cx : Ctx} {n : Nat} (ihE : ExprOK1 cx n) (ihF : FieldsOK1 cx n) :
    FieldsOK1 cx (n + 1) := by
  intro fc Γ s fs hP hinv hty
  cases fs with
  | nil =>
      rw [evalFields]; exact ⟨.nil, List.Perm.refl _⟩; exact Nat.succ_ne_zero _
  | cons fe fs =>
      obtain ⟨f, e⟩ := fe
      obtain ⟨ap, Ta, hta⟩ := hty (f, e) (List.mem_cons_self ..)
      rw [evalFields]
      refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
      · have hE := ihE fc Γ s e Ta ap hP hinv hta
        rw [h1] at hE
        obtain ⟨_, _, hhl, hl1⟩ := hE
        have hinv1 := step_expr h1 hinv hl1
        have he1 := env_expr h1
        refine run_bind_cases (fun fvs s2 h2 => ?_) (fun err s2 h2 => ?_)
        · have hF := ihF fc Γ s1 fs hP hinv1 (fun q hq => hty q (List.mem_cons_of_mem _ hq))
          rw [h2] at hF
          obtain ⟨hall, hl2⟩ := hF
          refine ⟨.cons ⟨rfl, fun ap' Ta' ht' => ?_, hhl⟩ ?_, hl2.trans hl1⟩
          · have := ihE fc Γ s e Ta' ap' hP hinv ht'
            rw [h1] at this
            exact ⟨this.1, this.2.1⟩
          · refine All2.imp (fun b w h => ⟨h.1, fun ap Ta ht => ?_, fun i hi => hl1.mem_iff.mp (h.2.2 i hi)⟩) hall
            rw [← he1]; exact h.2.1 ap Ta ht
        · have hF := ihF fc Γ s1 fs hP hinv1 (fun q hq => hty q (List.mem_cons_of_mem _ hq))
          rw [h2] at hF
          exact ⟨hF.1, fun q hq => (hF.2 q hq).trans hl1⟩
      · have hE := ihE fc Γ s e Ta ap hP hinv hta
        rw [h1] at hE
        exact hE

/-! ## The expression forms -/

section cases
variable {cx : Ctx} {n : Nat}

theorem expr1_val {fc : FnCx} {Γ : Env} {s : St} {v : Val} {T : Ty} {ap : Bool} (hP : fc.prog = cx.prog)
    (hty : TypedAt fc Γ ap (.val v) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.val v))).run s) := by
  have : evalExpr cx (n + 1) (.val v) =
      (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
  rw [this]
  split
  · have hw : WT cx.prog T v := by
      rcases hty with h | h
      · by_cases hl : ∃ vs, v = .list vs
        · obtain ⟨vs, rfl⟩ := hl
          obtain ⟨ha, rfl⟩ := infer_list_lit h
          exact cpLits_wt ha
        · cases v <;> simp [infer] at h <;> (try (split at h <;> simp [fail, throw, throwThe, MonadExceptOf.throw] at h)) <;> subst h <;> first | exact absurd ⟨_, rfl⟩ hl | constructor | exact WT.flt_ty
      · rcases check_cases h with ⟨w, e, hl⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ | ⟨te, hte, hf⟩
        · cases e; rw [hP] at hl; exact literalFits_wt hl
        · cases e
        · cases e
        · refine fits_wt ?_ hf
          by_cases hl : ∃ vs, v = .list vs
          · obtain ⟨vs, rfl⟩ := hl
            obtain ⟨ha, rfl⟩ := infer_list_lit hte
            exact cpLits_wt ha
          · cases v <;> simp [infer] at hte <;> (try (split at hte <;> simp [fail, throw, throwThe, MonadExceptOf.throw] at hte)) <;> subst hte <;> first | exact absurd ⟨_, rfl⟩ hl | constructor | exact WT.flt_ty
    refine ⟨hw, ?_, (fun i hi => by rw [typedVal_handles hty] at hi; cases hi), List.Perm.refl _⟩
    rcases hty with h | h
    · apply ValTy.free
      cases v <;> simp [infer] at h <;> (try (split at h <;> simp [fail, throw, throwThe, MonadExceptOf.throw] at h)) <;> (try (rcases h with rfl; rfl)) <;> (try (subst h; rfl))
    · rcases check_cases h with ⟨w, e, hl⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ | ⟨te, hte, hf⟩
      · cases e; exact literalFits_valTy hl
      · cases e
      · cases e
      · refine fits_valTy hf (.free ?_)
        cases v <;> simp [infer] at hte <;> (try (split at hte <;> simp [fail, throw, throwThe, MonadExceptOf.throw] at hte)) <;> (try (subst hte; rfl))
  · exact ⟨trivial, fun _ _ => List.Perm.refl _⟩

theorem expr1_var {fc : FnCx} {Γ : Env} {s : St} {x : String} {T : Ty} {ap : Bool}
    (hinv : EInv1 cx.prog Γ s) (hty : TypedAt fc Γ ap (.var x) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.var x))).run s) := by
  obtain ⟨T0, hinf, hupw, hupv⟩ := typed_infer1 hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  simp only [infer, except_bind_eq_ok] at hinf
  obtain ⟨vi, hvi, hrest⟩ := hinf
  have hT0 : T0 = vi.ty := by
    split at hrest
    · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hrest
    · simp [pure, Except.pure] at hrest; exact hrest.symm
  subst hT0
  obtain ⟨hl, hd⟩ := lookupVar_ok hvi
  have : evalExpr cx (n + 1) (.var x) = readVar x := by rw [evalExpr]
  rw [this]
  obtain ⟨b, v, hb, hbv⟩ := hinv.live x vi hl hd
  have hr := readVar_live hb hbv s rfl
  revert hr
  generalize (ExceptT.run (readVar x)).run s = q
  obtain ⟨r, s'⟩ := q
  cases r with
  | ok w =>
      rintro ⟨rfl, rfl⟩
      exact ⟨hupw _ _ (hinv.wt x vi b w hl hd hb hbv), hupv _ _ (hinv.valty x vi b w hl hd hb hbv),
        fun i hi => hinv.hlive x vi b w hl hd hb hbv i hi, List.Perm.refl _⟩
  | error e => intro h; exact h.elim

theorem expr1_andor {fc : FnCx} {Γ : Env} {s : St} {op : Prim} {a b : Expr} {T : Ty} {ap : Bool}
    (hop : op = .and ∨ op = .or) (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (hty : TypedAt fc Γ ap (.prim op [a, b]) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.prim op [a, b]))).run s) := by
  obtain ⟨T0, hinf, hupw, hupv⟩ := typed_infer1 hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  have hca : check fc Γ false a .boolean = .ok () ∧ check fc Γ false b .boolean = .ok () ∧ T0 = .boolean := by
    rcases hop with rfl | rfl <;> unfold infer at hinf <;>
      simp only [except_bind_eq_ok, except_pure_eq_ok] at hinf <;>
      obtain ⟨u1, h1, u2, h2, rfl⟩ := hinf <;> exact ⟨h1, h2, rfl⟩
  obtain ⟨hca, hcb, rfl⟩ := hca
  refine EPost1.up ?_ (hupw _) (hupv _)
  have hE := ihE fc Γ s a .boolean false hP hinv (.inr hca)
  have key : ∀ (k : Val → M Val), (∀ w, WT cx.prog .boolean w → ∀ s1, s1.env = s.env →
        s1.live.Perm s.live → EInv1 cx.prog Γ s1 → EPost1 cx.prog s .boolean ((ExceptT.run (k w)).run s1)) →
      EPost1 cx.prog s .boolean ((ExceptT.run (evalExpr cx n a >>= k)).run s) := by
    intro k hk
    refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
    · rw [h1] at hE
      exact hk v hE.1 s1 (env_expr h1) hE.2.2.2 (step_expr h1 hinv hE.2.2.2)
    · rw [h1] at hE; exact hE
  have hb : ∀ s1, s1.env = s.env → s1.live.Perm s.live → EInv1 cx.prog Γ s1 →
      EPost1 cx.prog s .boolean ((ExceptT.run (evalExpr cx n b)).run s1) := by
    intro s1 he hl hinv1
    have hE2 := ihE fc Γ s1 b .boolean false hP hinv1 (.inr hcb)
    revert hE2
    generalize (ExceptT.run (evalExpr cx n b)).run s1 = q
    obtain ⟨r, s2⟩ := q
    cases r with
    | ok w =>
        rintro ⟨h1, _, _, h4⟩
        exact ⟨h1, .free rfl, (fun i hi => by obtain ⟨c, rfl⟩ := h1.bool_inv; simp [Val.handles] at hi), h4.trans hl⟩
    | error e => rintro ⟨h1, h2⟩; exact ⟨h1, fun q hq => (h2 q hq).trans hl⟩
  rcases hop with rfl | rfl
  · have : evalExpr cx (n + 1) (.prim .and [a, b]) = (do
        match ← evalExpr cx n a with
        | .bool false => pure (.bool false)
        | .bool true => evalExpr cx n b
        | _ => stuck "`and` on a non-Boolean") := by rw [evalExpr]; rfl
    rw [this]
    refine key _ fun w hw s1 he hl hinv1 => ?_
    obtain ⟨c, rfl⟩ := hw.bool_inv
    cases c
    · exact ⟨.boolean _, .free rfl, (fun i hi => by simp [Val.handles] at hi), hl⟩
    · exact hb s1 he hl hinv1
  · have : evalExpr cx (n + 1) (.prim .or [a, b]) = (do
        match ← evalExpr cx n a with
        | .bool true => pure (.bool true)
        | .bool false => evalExpr cx n b
        | _ => stuck "`or` on a non-Boolean") := by rw [evalExpr]; rfl
    rw [this]
    refine key _ fun w hw s1 he hl hinv1 => ?_
    obtain ⟨c, rfl⟩ := hw.bool_inv
    cases c
    · exact hb s1 he hl hinv1
    · exact ⟨.boolean _, .free rfl, (fun i hi => by simp [Val.handles] at hi), hl⟩

theorem expr1_prim {fc : FnCx} {Γ : Env} {s : St} {op : Prim} {args : List Expr} {T : Ty} {ap : Bool}
    (ihA : ArgsOK1 cx n) (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (hab : ¬((op = .and ∨ op = .or) ∧ args.length = 2)) (hty : TypedAt fc Γ ap (.prim op args) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.prim op args))).run s) := by
  obtain ⟨T0, hinf, hupw, hupv⟩ := typed_infer1 hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  refine EPost1.up ?_ (hupw _) (hupv _)
  rw [evalExpr_prim_gen hab]
  refine run_bind_cases (fun vs s1 h1 => ?_) (fun e s1 h1 => ?_)
  · have hA := ihA fc Γ s args hP hinv (prim_args_typed hinf)
    rw [h1] at hA
    obtain ⟨hall, hl1⟩ := hA
    have hst := evalPrim_st op vs s1
    have hpo := prim_ok (p := cx.prog) hinf (All2.imp (fun a w h => fun ap Ta ht => (h.1 ap Ta ht).1) hall)
      s1 s1 rfl
    rcases hq : (ExceptT.run (evalPrim op vs)).run s1 with ⟨q, s2⟩
    rw [hq] at hst hpo
    simp only at hst
    subst hst
    cases q with
    | ok v =>
        have hw : WT cx.prog T0 v := hpo.2
        refine ⟨hw, prim_valTy hinf (All2.imp (fun a w h => fun ap Ta ht => (h.1 ap Ta ht).2) hall)
          (All2.imp (fun a w h => h.2.1) hall) hq, fun i hi => ?_, hl1⟩
        -- an element of a list argument, an `append` of arguments, or of a handle-free type
        by_cases hix : op = .index
        · subst hix
          obtain ⟨a, b, rfl, ha⟩ := infer_index_inv hinf
          cases hall with
          | cons hA hall2 =>
            obtain ⟨ws, rfl, _⟩ := ((hA.1 true _ (.inl ha)).1).list_inv
            cases hall2 with
            | cons _ hall3 =>
              cases hall3
              exact hA.2.2 i (by simp only [Val.handles]; exact mem_handlesList.mpr ⟨v, index_mem hq, hi⟩)
        by_cases hap : op = .append
        · subst hap
          obtain ⟨a, b, et, rfl, ha, _⟩ := infer_append_inv hinf
          cases hall with
          | cons hA hall2 =>
            obtain ⟨ws, rfl, _⟩ := ((hA.1 ap _ (.inl ha)).1).list_inv
            cases hall2 with
            | cons hB hall3 =>
              cases hall3
              rw [append_eq hq] at hi
              simp only [Val.handles, handlesList_append, List.mem_append] at hi
              rcases hi with hi | hi
              · exact hA.2.2 i (by simp only [Val.handles]; exact hi)
              · simp only [Val.handlesList, List.append_nil] at hi; exact hB.2.2 i hi
        by_cases hit : op = .iterOf ∨ op = .iterNext ∨ op = .iterAdvance
        · -- an iterator over, the next element of, or the advance of its operand
          match args, vs, hall, hq with
          | [_], [_], .cons hA .nil, hq => exact hA.2.2 i (iterPrim_handles hit hq i hi)
          | [], [], .nil, hq | _ :: _ :: _, _ :: _ :: _, .cons _ (.cons _ _), hq =>
              rcases hit with rfl | rfl | rfl <;>
                simp only [evalPrim, run_throw, stuck, raise] at hq <;> cases hq
        · rw [WT.handles_nil hw (infer_prim_noHandle hinf hix hap hit)] at hi; cases hi
    | error e =>
        obtain ⟨_, g, rfl⟩ := hpo
        exact ⟨trivial, fun _ _ => hl1⟩
  · have hA := ihA fc Γ s args hP hinv (prim_args_typed hinf)
    rw [h1] at hA
    exact hA

end cases

/-! ## Records, fields, injections -/

theorem record_typed1 {fc : FnCx} {Γ : Env} {ap : Bool} {name : String} {fs : List (String × Expr)} {T : Ty}
    (h : TypedAt fc Γ ap (.record name fs) T) :
    ∃ fts, All2 (fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ ∃ ap', TypedAt fc Γ ap' fe.2 ft.2)
      fs fts ∧ (∀ (p : Program) v, WT p (.record name fts) v → WT p T v) ∧
      ∀ env v, ValTy env (.record name fts) v → ValTy env T v := by
  have hinf : ∀ T0, infer fc Γ ap (.record name fs) = .ok T0 → ∃ fts, T0 = .record name fts ∧
      All2 (fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ ∃ ap', TypedAt fc Γ ap' fe.2 ft.2) fs fts := by
    intro T0 h
    simp only [infer, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨fts, hf, rfl⟩ := h
    exact ⟨fts, rfl, All2.imp (fun _ _ h => ⟨h.1, false, h.2⟩) (inferFields_all2 hf)⟩
  rcases h with h | h
  · obtain ⟨fts, rfl, ha⟩ := hinf T h
    exact ⟨fts, ha, fun _ _ h => h, fun _ _ h => h⟩
  · rcases check_cases h with ⟨v, e, _⟩ | ⟨n', fs', m, fts, e, hT, hnm, hcf⟩ | ⟨_, _, _, _, _, e, _⟩ |
        ⟨te, hte, hf⟩
    · cases e
    · cases e; subst hnm
      have ha := All2.imp
        (S := fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ ∃ ap', TypedAt fc Γ ap' fe.2 ft.2)
        (fun _ _ h => ⟨h.1, ap, h.2⟩) (checkFields_all2 hcf)
      rcases hT with rfl | ⟨n0, g0, rfl, hu⟩
      · exact ⟨fts, ha, fun _ _ hv => hv, fun _ _ hv => hv⟩
      · -- a recursive group's member (#897), built as its definition
        exact ⟨fts, ha, fun _ _ hv => WT.named_of_record hu hv, fun _ _ hv => .named hu hv⟩
    · cases e
    · obtain ⟨fts, rfl, ha⟩ := hinf te hte
      exact ⟨fts, ha, fun _ _ hv => fits_wt hv hf, fun _ _ hv => fits_valTy hf hv⟩

theorem wtFields_of {p : Program} {fc : FnCx} {Γ : Env} {s0 : St} :
    ∀ {fs : List (String × Expr)} {fts : List (String × Ty)} {fvs : List (String × Val)},
    All2 (fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ ∃ ap', TypedAt fc Γ ap' fe.2 ft.2) fs fts →
    All2 (fun (fe : String × Expr) (fv : String × Val) => fe.1 = fv.1 ∧
      (∀ ap Ta, TypedAt fc Γ ap fe.2 Ta → WT p Ta fv.2 ∧ ValTy s0.env Ta fv.2) ∧
      ∀ i ∈ fv.2.handles, i ∈ s0.live) fs fvs →
    WTFields p fts fvs
  | _, _, _, .nil, .nil => .nil
  | (f, e) :: _, (g, t) :: _, (h, w) :: _, .cons ⟨h1, ap', ht⟩ r1, .cons ⟨h2, hw, _⟩ r2 => by
      simp only at h1 h2 ht hw
      subst h1; subst h2
      exact .cons (hw ap' t ht).1 (wtFields_of r1 r2)

section cases2
variable {cx : Ctx} {n : Nat}

theorem expr1_record {fc : FnCx} {Γ : Env} {s : St} {name : String} {fs : List (String × Expr)} {T : Ty}
    {ap : Bool} (ihF : FieldsOK1 cx n) (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (hty : TypedAt fc Γ ap (.record name fs) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.record name fs))).run s) := by
  obtain ⟨fts, hall, hupw, hupv⟩ := record_typed1 hty
  have : evalExpr cx (n + 1) (.record name fs) = (do pure (.record name (← evalFields cx n fs))) := by
    rw [evalExpr]
  rw [this]
  have hty' : ∀ p ∈ fs, ∃ ap Ta, TypedAt fc Γ ap p.2 Ta := fun p hp => by
    obtain ⟨ft, _, ap', ht⟩ := hall.mem_left p hp
    exact ⟨ap', ft.2, ht⟩
  refine run_bind_cases (fun fvs s1 h1 => ?_) (fun e s1 h1 => ?_)
  · have hF := ihF fc Γ s fs hP hinv hty'
    rw [h1] at hF
    obtain ⟨hvt, hl1⟩ := hF
    refine ⟨hupw _ _ (.record (wtFields_of hall hvt)), hupv _ _ (.record fun f t w ht hw => ?_),
      (fun i hi => ?_), hl1⟩
    · obtain ⟨e, hp, hq⟩ := All2.lookup_both (P := fun e t => ∃ ap', TypedAt fc Γ ap' e t)
        (Q := fun e w => (∀ ap Ta, TypedAt fc Γ ap e Ta → WT cx.prog Ta w ∧ ValTy s.env Ta w) ∧
          ∀ i ∈ w.handles, i ∈ s.live) hall hvt f t w ht hw
      obtain ⟨ap', hp⟩ := hp
      exact (hq.1 _ _ hp).2
    · simp only [Val.handles] at hi
      obtain ⟨q, hq, hi⟩ := mem_handlesFields.mp hi
      obtain ⟨fe, _, hfe⟩ := hvt.mem_right q hq
      exact hfe.2.2 i hi
  · have hF := ihF fc Γ s fs hP hinv hty'
    rw [h1] at hF
    exact hF

theorem expr1_inject {fc : FnCx} {Γ : Env} {s : St} {tag : String} {e : Expr} {T : Ty} {ap : Bool}
    (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (hty : TypedAt fc Γ ap (.inject tag e) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.inject tag e))).run s) := by
  obtain ⟨nm, mems, mt, hT, hm, hcp⟩ := typed_inject hty
  have : evalExpr cx (n + 1) (.inject tag e) = (do pure (.tagged tag (← evalExpr cx n e))) := by
    rw [evalExpr]
  rw [this]
  have hE := ihE fc Γ s e mt ap hP hinv (.inr hcp)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · rw [h1] at hE
    obtain ⟨hw, hv, hhl, hl1⟩ := hE
    have hwU : WT cx.prog (.union nm mems) (.tagged tag v) := .union hm hw
    have hvU : ValTy s.env (.union nm mems) (.tagged tag v) :=
      .union fun t ht => by rw [hm] at ht; cases ht; exact hv
    have hh : ∀ i ∈ (Val.tagged tag v).handles, i ∈ s.live :=
      fun i hi => by simp only [Val.handles] at hi; exact hhl i hi
    rcases hT with rfl | ⟨n0, g0, rfl, hu⟩
    · exact ⟨hwU, hvU, hh, hl1⟩
    · -- a recursive group's union member (#897), injected as its definition
      exact ⟨WT.named_of_union hu hwU, .named hu hvU, hh, hl1⟩
  · rw [h1] at hE
    exact hE

theorem expr1_field {fc : FnCx} {Γ : Env} {s : St} {e : Expr} {f : String} {T : Ty} {ap : Bool}
    (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (hty : TypedAt fc Γ ap (.field e f) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.field e f))).run s) := by
  obtain ⟨T0, hinf, hupw, hupv⟩ := typed_infer1 hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  refine EPost1.up ?_ (hupw _) (hupv _)
  unfold infer at hinf
  simp only [except_bind_eq_ok] at hinf
  obtain ⟨Tr, hTr, hrest⟩ := hinf
  obtain ⟨nm, fts, hTr', hft⟩ : ∃ nm fts,
      (Tr = .record nm fts ∨ ∃ n g, Tr = .named n g ∧ Tr.unfold = some (.record nm fts)) ∧
      fts.lookup f = some T0 := by
    split at hrest
    · rename_i nm fts
      split at hrest
      · rename_i t ht
        split at hrest
        · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind] at hrest
        · simp only [except_pure_eq_ok] at hrest
          exact ⟨nm, fts, .inl rfl, hrest ▸ ht⟩
      · simp at hrest
    · -- a field of a recursive group's member (#897): of its definition, closed
      rename_i n g
      split at hrest
      · rename_i nm fts hu
        split at hrest
        · rename_i t ht
          split at hrest
          · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind] at hrest
          · simp only [except_pure_eq_ok] at hrest
            exact ⟨nm, fts, .inr ⟨n, g, rfl, hu⟩, hrest ▸ ht⟩
        · simp at hrest
      · simp at hrest
    · simp at hrest
  have : evalExpr cx (n + 1) (.field e f) = (do
      match ← evalExpr cx n e with
      | .record _ fvs => match fvs.lookup f with
        | some v => pure v
        | none => stuck s!"no field {f}"
      | _ => stuck "field read of a non-record") := by rw [evalExpr]; rfl
  rw [this]
  have hE := ihE fc Γ s e Tr true hP hinv (.inl hTr)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · rw [h1] at hE
    obtain ⟨hw0, hv0, hhl, hl1⟩ := hE
    have hw : WT cx.prog (.record nm fts) v := by
      rcases hTr' with rfl | ⟨n0, g0, rfl, hu⟩
      · exact hw0
      · exact WT.named_to_record hu hw0
    have hv : ValTy s.env (.record nm fts) v := by
      rcases hTr' with rfl | ⟨n0, g0, rfl, hu⟩
      · exact hv0
      · exact hv0.named_inv hu
    cases hw with
    | record hwf =>
        rename_i fvs
        obtain ⟨w, hw', hww⟩ := WT.fields_lookup hwf hft
        dsimp only
        rw [hw']
        exact ⟨hww, hv.record_inv f T0 w hft hw',
          fun i hi => hhl i (by simp only [Val.handles]; exact mem_handlesFields.mpr ⟨(f, w), List.lookup_mem' hw', hi⟩),
          hl1⟩
  · rw [h1] at hE
    exact hE

end cases2

/-! ## Gateways -/

theorem checkLive_live {v : Val} {s0 : St} (h : ∀ i, v = .handle i → i ∈ s0.live) :
    Hoare (· = s0) (checkLive v) (fun _ s => s = s0) (fun _ _ => False) := by
  unfold checkLive
  split
  · rename_i i
    refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
    subst h1; subst e1
    split
    · exact Hoare.pure' fun _ h => h
    · rename_i hc
      exact absurd (List.contains_iff_mem.mpr (h i rfl)) hc
  · exact Hoare.pure' fun _ h => h

/-- **A typed gateway step is never stuck**: its handle arguments are live, and the trusted
oracle answers a value of the result type, or a fault. -/
theorem gatewayStep1 {cx : Ctx} (G : GlobalOK1 cx) {g : String} {gw : Gateway} {vs : List Val} {s0 : St}
    (hgw : cx.prog.gateways.find? (·.name == g) = some gw) (hlen : gw.params.length = vs.length)
    (hlive : ∀ v ∈ vs, ∀ i ∈ v.handles, i ∈ s0.live) (hnh : gw.result.hasHandle = false) :
    Hoare (· = s0) (gatewayStep cx g vs)
      (fun v s => s.env = s0.env ∧ s.live = s0.live ∧ WT cx.prog gw.result v)
      (fun e s => s.env = s0.env ∧ s.live = s0.live ∧ ESig e) := by
  unfold gatewayStep
  rw [hgw]
  dsimp only
  split
  · rename_i hne; simp [hlen] at hne
  refine Hoare.bind' (R := fun _ s => s = s0)
    (Hoare.forIn' (I := (· = s0)) fun v hv => Hoare.bind' (Hoare.conseq
      (checkLive_live (fun i hi => hlive v hv i (by subst hi; simp [Val.handles])))
      (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.elim)) fun _ =>
      Hoare.pure' fun _ h => h) fun _ => ?_
  refine Hoare.bind' Hoare.get' fun st => ?_
  refine Hoare.bind' (R := fun _ s => s.env = s0.env ∧ s.live = s0.live) (Hoare.intro fun s1 ⟨h0, e0⟩ =>
    Hoare.post Hoare.set' fun _ _ e => by subst e; subst e0; subst h0; exact ⟨rfl, rfl⟩) fun _ => ?_
  have ht := G.oracle g vs st.gwCalls gw hgw
  split
  · exact Hoare.throw' fun _ h => ⟨h.1, h.2, trivial⟩
  · rename_i hk
    rw [hk] at ht
    obtain ⟨nm, hnm⟩ := ht
    rw [hnm] at hnh; cases hnh
  · rename_i v hk
    rw [hk] at ht
    obtain ⟨_, hty⟩ := ht
    exact Hoare.intro fun s1 h1 => Hoare.conseq (conform_ok s1 hty) (fun _ h => h)
      (fun _ s ⟨e, hc⟩ => by subst e; exact ⟨h1.1, h1.2, hc.1⟩)
      (fun _ s ⟨e, he⟩ => by subst e; subst he; exact ⟨h1.1, h1.2, trivial⟩)
  · rename_i hk
    rw [hk] at ht
    exact ht.elim

/-! ## Arguments of calls -/

theorem All2.of_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length →
      (∀ (i : Nat) (a : α) (b : β), as[i]? = some a → bs[i]? = some b → R a b) → All2 R as bs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, h, hr => .cons (hr 0 a b rfl rfl)
      (All2.of_getElem? (by simpa using h) fun i a' b' ha hb => hr (i + 1) a' b' (by simpa using ha) (by simpa using hb))

/-- The arguments of a typed call have the callee's parameter shapes. -/
theorem args_wt {p : Program} {fc : FnCx} {Γ : Env} {s0 : St} {fn : Fn} {args : List Expr} {vs : List Val}
    {pts : List Ty} (hpt : paramTys fn (argSubst fn args) = .ok pts) (hca : checkArgs fc Γ args pts = .ok ())
    (hA : All2 (ArgFacts p fc Γ s0) args vs) : All2 (fun (q : Param) v => WT p q.ty v) fn.params vs := by
  have hall := checkArgs_all2 hca
  have h1 : args.length = pts.length := hall.length'
  have h2 : args.length = vs.length := hA.length'
  have h3 := paramTys_length' hpt
  refine All2.of_getElem? (by omega) fun i q v hq hv => ?_
  obtain ⟨ti, hti, hpi⟩ := paramTys_getElem? hpt hq
  have hi : i < args.length := by have := (List.getElem?_eq_some_iff.mp hv).1; omega
  obtain ⟨ai, hai⟩ : ∃ ai, args[i]? = some ai := ⟨_, List.getElem?_eq_getElem hi⟩
  have hck : check fc Γ true ai ti = .ok () :=
    All2.getElem? (R := fun a t => check fc Γ true a t = .ok ()) hall hai hpi
  exact wt_of_instTy hti ((All2.getElem? hA hai hv).1 true ti (.inr hck)).1

theorem args_live {p : Program} {fc : FnCx} {Γ : Env} {s0 s1 : St} {args : List Expr} {vs : List Val}
    (hA : All2 (ArgFacts p fc Γ s0) args vs) (hl : s1.live.Perm s0.live) :
    ∀ v ∈ vs, ∀ i ∈ v.handles, i ∈ s1.live := fun v hv i hi => by
  obtain ⟨a, _, h⟩ := hA.mem_right v hv
  exact hl.mem_iff.mpr (h.2.2 i hi)

theorem handleOf_nil {v : Val} (h : v.handles = []) : handleOf (some v) = [] := h

section cases3
variable {cx : Ctx} {n : Nat}

theorem expr1_gateway {fc : FnCx} {Γ : Env} {s : St} {g : String} {args : List Expr} {T : Ty} {ap : Bool}
    (G : GlobalOK1 cx) (ihA : ArgsOK1 cx n) (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (hty : TypedAt fc Γ ap (.gateway g args) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.gateway g args))).run s) := by
  obtain ⟨T0, hinf, hupw, hupv⟩ := typed_infer1 hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  refine EPost1.up ?_ (hupw _) (hupv _)
  unfold infer at hinf
  simp only [except_bind_eq_ok, except_pure_eq_ok] at hinf
  obtain ⟨gw, hfg, _, hca, u, hnh, rfl⟩ := hinf
  have hnh := noHandle_ok hnh
  unfold findGw at hfg
  split at hfg
  · rename_i gw' hgw
    have e : gw' = gw := by simpa using hfg
    rw [e, hP] at hgw
    have hfree := G.gwFree g gw hgw
    have : evalExpr cx (n + 1) (.gateway g args) = (do gatewayStep cx g (← evalArgs cx n args)) := by
      rw [evalExpr]
    rw [this]
    have hA := ihA fc Γ s args hP hinv (checkArgs_typed hca)
    refine run_bind_cases (fun vs s1 h1 => ?_) (fun e s1 h1 => ?_)
    · rw [h1] at hA
      obtain ⟨hall, hl1⟩ := hA
      have hlen : gw.params.length = vs.length := by
        have := (checkArgs_all2 hca).length'; have := hall.length'; omega
      have hg := gatewayStep1 G hgw hlen (args_live hall hl1) hnh s1 rfl
      revert hg
      generalize (ExceptT.run (gatewayStep cx g vs)).run s1 = q
      obtain ⟨r, s2⟩ := q
      cases r with
      | ok v =>
          rintro ⟨_, hl2, hw⟩
          exact ⟨hw, .free hfree, (fun i hi => by rw [WT.handles_nil hw hnh] at hi; cases hi), by rw [hl2]; exact hl1⟩
      | error e => rintro ⟨_, hl2, he⟩; exact ⟨he, fun _ _ => by rw [hl2]; exact hl1⟩
    · rw [h1] at hA
      exact hA
  · simp at hfg

theorem expr1_call {fc : FnCx} {Γ : Env} {s : St} {f : String} {args : List Expr} {T : Ty} {ap : Bool}
    (G : GlobalOK1 cx) (ihA : ArgsOK1 cx n) (ihC : CallOK1 cx n) (hP : fc.prog = cx.prog)
    (hinv : EInv1 cx.prog Γ s) (hty : TypedAt fc Γ ap (.call f args) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.call f args))).run s) := by
  obtain ⟨T0, hinf, hupw, hupv⟩ := typed_infer1 hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  refine EPost1.up ?_ (hupw _) (hupv _)
  unfold infer at hinf
  simp only [except_bind_eq_ok] at hinf
  obtain ⟨fn, hfn, hrest⟩ := hinf
  split at hrest
  · simp at hrest
  rename_i hmut
  simp only [except_bind_eq_ok] at hrest
  obtain ⟨pts, hpt, _, hca, hrest⟩ := hrest
  obtain ⟨t, hres, hnh, rfl⟩ : ∃ t, fn.result = some t ∧ t.hasHandle = false ∧
      T0 = resultTy (argSubst fn args) t := by
    split at hrest
    · rename_i t hres
      simp only [except_bind_eq_ok, except_pure_eq_ok] at hrest
      obtain ⟨u, hnh, rfl⟩ := hrest
      exact ⟨t, hres, noHandle_ok hnh, rfl⟩
    · simp at hrest
  unfold findFnC at hfn
  split at hfn
  · rename_i fn' hfind
    simp only [except_pure_eq_ok] at hfn
    subst fn
    rw [hP] at hfind
    have hname : fn'.name = f := by simpa using List.find?_some hfind
    have hfind' : cx.prog.fns.find? (·.name == fn'.name) = some fn' := by rw [hname]; exact hfind
    have : evalExpr cx (n + 1) (.call f args) = (do
        let fn ← findFn cx f
        if fn.params.any (·.isMutable) then stuck s!"{f} takes a loan: call it as a statement"
        let (r, _) ← callFn cx n fn (← evalArgs cx n args)
        match r with
        | some v => pure v
        | none => stuck s!"{f} returns no value") := by rw [evalExpr]; rfl
    rw [this]
    have hff : findFn cx f = pure fn' := by unfold findFn; rw [hfind]
    rw [hff, pure_bind]
    simp only [hmut]
    have hA := ihA fc Γ s args hP hinv (checkArgs_typed hca)
    refine run_bind_cases (fun vs s1 h1 => ?_) (fun e s1 h1 => ?_)
    · rw [h1] at hA
      obtain ⟨hall, hl1⟩ := hA
      have hinv1 := step_args h1 hinv hl1
      have hlen : fn'.params.length = vs.length := by
        have := (checkArgs_all2 hca).length'; have := hall.length'; have := paramTys_length' hpt; omega
      have hK := CallOK1.n ihC fn' vs s1 hfind' (G.noRel_of (List.mem_of_find?_eq_some hfind') hres) hlen (args_wt hpt hca hall) (posArgs_of hpt hca hall)
        (args_live hall hl1) hinv1.own (Bool.eq_false_iff.mpr fun hm => by simp_all)
      refine run_bind_cases (fun q s2 h2 => ?_) (fun e s2 h2 => ?_)
      · rw [h2] at hK
        obtain ⟨res, finals⟩ := q
        obtain ⟨hr1, hr2, _, _, hl2⟩ := hK
        rw [hres] at hr1
        cases res with
        | none => exact hr1.elim
        | some v =>
            dsimp only
            have hok := G.fnResult f fn' t hfind hres
            have hw : WT cx.prog (resultTy (argSubst fn' args) t) v := wt_resultTy hok hr1
            have hnv : v.handles = [] := WT.handles_nil hw (resultTy_noHandle hnh)
            refine ⟨hw, call_valTy1 (G.fnNodup f fn' hfind) hres hok
              (All2.imp (fun a w h => h.2.1) hall) (hr2 v rfl (by simpa using hmut)) hr1,
              (fun i hi => by rw [hnv] at hi; cases hi), ?_⟩
            rw [handleOf_nil hnv] at hl2
            exact hl2.trans hl1
      · rw [h2] at hK
        exact ⟨hK.1, fun q hq => (hK.2 q hq).trans hl1⟩
    · rw [h1] at hA
      exact hA
  · simp at hfn

theorem expr1_callValue {fc : FnCx} {Γ : Env} {s : St} {fe : Expr} {args : List Expr} {i : Bool}
    {c : FnPanics} {T : Ty} {ap : Bool}
    (G : GlobalOK1 cx) (ihE : ExprOK1 cx n) (ihA : ArgsOK1 cx n) (ihC : CallOK1 cx n) (hP : fc.prog = cx.prog)
    (hinv : EInv1 cx.prog Γ s) (hty : TypedAt fc Γ ap (.callValue fe args i c) T) :
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx (n + 1) (.callValue fe args i c))).run s) := by
  obtain ⟨T0, hinf, hupw, hupv⟩ := typed_infer1 hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  refine EPost1.up ?_ (hupw _) (hupv _)
  unfold infer at hinf
  simp only [except_bind_eq_ok] at hinf
  obtain ⟨tf, hfe0, hrest⟩ := hinf
  obtain ⟨ps, r, fi, fc0, hfe, hfit, hca, hnh, rfl⟩ : ∃ ps r fi fc0, infer fc Γ false fe = .ok (.fn ps r fi fc0) ∧
      ((!fi || i) && fc0.fitsIn c) = true ∧
      checkArgs fc Γ args ps = .ok () ∧ r.hasHandle = false ∧ r = T0 := by
    cases tf with
    | fn ps r fi fc0 =>
        dsimp only at hrest
        split at hrest
        · simp only [except_bind_eq_ok, except_pure_eq_ok] at hrest
          obtain ⟨_, hca, u, hnh, rfl⟩ := hrest
          exact ⟨ps, r, fi, fc0, hfe0, ‹_›, hca, noHandle_ok hnh, rfl⟩
        · simp at hrest
    | _ => simp at hrest
  have : evalExpr cx (n + 1) (.callValue fe args i c) = (do
      match ← evalExpr cx n fe with
      | .closure f env => do
          checkFx cx f i c
          let fn ← findFn cx f
          let (r, _) ← callFn cx n fn (env :: (← evalArgs cx n args))
          match r with
          | some v => pure v
          | none => stuck s!"{f} returns no value"
      | _ => stuck "call of a non-function") := by rw [evalExpr]; rfl
  rw [this]
  have hE := ihE fc Γ s fe (.fn ps r fi fc0) false hP hinv (.inl hfe)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun e s1 h1 => ?_)
  · rw [h1] at hE
    obtain ⟨hw, _, _, hl1⟩ := hE
    have hinv1 := step_expr h1 hinv hl1
    cases hw with
    | @fn _ _ _ _ f env fn envP rest hfind hpar hrest hres hmut hpos henvh hrpos henv hfx =>
        dsimp only
        -- R-11-FNTYPE-2: the closure was created at a type its function's effects fit, and the
        -- call names effects that type fits, so the check of the call passes
        have hfx' : (cx.prog.fxTable.get f).fitsFx i c = true := by
          simp only [Bool.and_eq_true] at hfit
          exact PanicSet.fitsFx_trans hfx hfit.1 hfit.2
        have hck : checkFx cx f i c = pure () := by unfold checkFx; rw [if_pos hfx']
        rw [hck, pure_bind]
        have hname : fn.name = f := by simpa using List.find?_some hfind
        have hfind' : cx.prog.fns.find? (·.name == fn.name) = some fn := by rw [hname]; exact hfind
        have hff : findFn cx f = pure fn := by unfold findFn; rw [hfind]
        rw [hff, pure_bind]
        have hA := ihA fc Γ s1 args hP hinv1 (checkArgs_typed hca)
        refine run_bind_cases (fun vs s2 h2 => ?_) (fun e s2 h2 => ?_)
        · rw [h2] at hA
          obtain ⟨hall, hl2⟩ := hA
          have hinv2 := step_args h2 hinv1 hl2
          have hcall := checkArgs_all2 hca
          have hl1' := hcall.length'
          have hl2' := hall.length'
          have hl3' : rest.length = ps.length := by rw [← hrest]; simp
          have hlen : fn.params.length = (env :: vs).length := by
            rw [hpar]; simp; omega
          have hwt : All2 (fun (q : Param) v => WT cx.prog q.ty v) fn.params (env :: vs) := by
            rw [hpar]
            refine .cons henv (All2.of_getElem? (by omega) fun i q v hq hv => ?_)
            have hpi : ps[i]? = some q.ty := by rw [← hrest]; simp [hq]
            have hi : i < args.length := by
              have := (List.getElem?_eq_some_iff.mp hv).1; have := hall.length'; omega
            obtain ⟨ai, hai⟩ : ∃ ai, args[i]? = some ai := ⟨_, List.getElem?_eq_getElem hi⟩
            have hck : check fc Γ true ai q.ty = .ok () :=
              All2.getElem? (R := fun a t => check fc Γ true a t = .ok ()) hcall hai hpi
            exact ((All2.getElem? hall hai hv).1 true _ (.inr hck)).1
          have hpa : PosArgs fn (env :: vs) := by
            intro i q l v hq hl _
            have : q.ty.hasPosition = true := by
              rcases positionList_cases hl with h | h <;> rw [h] <;> rfl
            have hm : q ∈ fn.params := List.mem_of_getElem? hq
            have := List.any_eq_false.mp hpos q hm
            simp_all
          have hlive : ∀ w ∈ env :: vs, ∀ i ∈ w.handles, i ∈ s2.live := by
            intro w hw i hi
            rcases List.mem_cons.mp hw with rfl | hw
            · rw [WT.handles_nil henv henvh] at hi; cases hi
            · exact args_live hall hl2 w hw i hi
          have hK := CallOK1.n ihC fn (env :: vs) s2 hfind' (G.noRel_of (List.mem_of_find?_eq_some hfind') hres) hlen hwt hpa hlive hinv2.own hmut
          refine run_bind_cases (fun q s3 h3 => ?_) (fun e s3 h3 => ?_)
          · rw [h3] at hK
            obtain ⟨res, finals⟩ := q
            obtain ⟨hr1, _, _, _, hl3⟩ := hK
            rw [hres] at hr1
            cases res with
            | none => exact hr1.elim
            | some v =>
                dsimp only
                have hnv : v.handles = [] := WT.handles_nil hr1 hnh
                refine ⟨hr1, .free hrpos, (fun i hi => by rw [hnv] at hi; cases hi), ?_⟩
                rw [handleOf_nil hnv] at hl3
                exact hl3.trans (hl2.trans hl1)
          · rw [h3] at hK
            exact ⟨hK.1, fun q hq => (hK.2 q hq).trans (hl2.trans hl1)⟩
        · rw [h2] at hA
          exact ⟨hA.1, fun q hq => (hA.2 q hq).trans hl1⟩
  · rw [h1] at hE
    exact hE

/-- **Expressions are never stuck, one fuel step up.** -/
theorem exprOK1_succ (G : GlobalOK1 cx) (ihE : ExprOK1 cx n) (ihA : ArgsOK1 cx n) (ihF : FieldsOK1 cx n)
    (ihC : CallOK1 cx n) : ExprOK1 cx (n + 1) := by
  intro fc Γ s e T ap hP hinv hty
  cases e with
  | val v => exact expr1_val hP hty
  | var x => exact expr1_var hinv hty
  | prim op args =>
      by_cases hab : (op = .and ∨ op = .or) ∧ args.length = 2
      · obtain ⟨hop, hl⟩ := hab
        match args, hl with
        | [a, b], _ => exact expr1_andor hop ihE hP hinv hty
      · exact expr1_prim ihA hP hinv hab hty
  | record name fs => exact expr1_record ihF hP hinv hty
  | field r f => exact expr1_field ihE hP hinv hty
  | inject tag p => exact expr1_inject ihE hP hinv hty
  | call f args => exact expr1_call G ihA ihC hP hinv hty
  | callValue fe args i c => exact expr1_callValue G ihE ihA ihC hP hinv hty
  | gateway g args => exact expr1_gateway G ihA hP hinv hty
  | «opaque» ty args w t o c sc i cv => exact (typedAt_opaque hty).elim

end cases3

def ExprsOK1 (cx : Ctx) (n : Nat) : Prop := ExprOK1 cx n ∧ ArgsOK1 cx n ∧ FieldsOK1 cx n

theorem exprsOK1_zero (cx : Ctx) : ExprsOK1 cx 0 := ⟨exprOK1_zero cx, argsOK1_zero cx, fieldsOK1_zero cx⟩

theorem exprsOK1_succ {cx : Ctx} {n : Nat} (G : GlobalOK1 cx) (ih : ExprsOK1 cx n) (ihC : CallOK1 cx n) :
    ExprsOK1 cx (n + 1) :=
  ⟨exprOK1_succ G ih.1 ih.2.1 ih.2.2 ihC, argsOK1_succ ih.1 ih.2.1, fieldsOK1_succ ih.1 ih.2.2⟩

end Core
