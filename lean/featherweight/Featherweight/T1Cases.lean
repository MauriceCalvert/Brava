/-
Featherweight Brava — T1 and T2, statement by statement: declarations, jumps, `return`, `panic`,
and blocks.
-/
import Featherweight.T1Stmt

namespace Core

open Core.Proof

/-! ## Small steps -/

theorem checkPos_ok : ∀ {t : Ty} {w : Val} {s0 : St}, ValTy s0.env t w →
    Hoare (· = s0) (checkPos t w) (fun _ s => s = s0) (fun _ _ => False)
  | .position xs, .int n, s0, hv => by
      obtain ⟨m, hm, b, vs, hb, hbv, h1, h2⟩ := hv.position_inv
      cases hm
      rw [checkPos]
      refine Hoare.bind' (lookup_live hb) fun b' => ?_
      refine Hoare.intro fun s1 ⟨h1', e1⟩ => ?_
      subst e1; rw [hbv]
      simp only
      rw [if_pos ⟨h1, h2⟩]
      exact Hoare.pure' fun _ h => h.trans h1'
  | .opt t, .some w, s0, hv => by
      rw [checkPos]; exact checkPos_ok hv.opt_inv
  | t, v, s0, hv => by
      unfold checkPos
      split
      · rename_i xs n
        obtain ⟨m, hm, b, vs, hb, hbv, h1, h2⟩ := hv.position_inv
        cases hm
        refine Hoare.bind' (lookup_live hb) fun b' => ?_
        refine Hoare.intro fun s1 ⟨h1', e1⟩ => ?_
        subst e1; rw [hbv]
        simp only
        rw [if_pos ⟨h1, h2⟩]
        exact Hoare.pure' fun _ h => h.trans h1'
      · exact checkPos_ok hv.opt_inv
      · exact Hoare.pure' fun _ h => h

theorem declare_fresh {x : String} {ty : Option Ty} {v : Val} {s0 : St} (hx : s0.env.lookup x = none) :
    Hoare (· = s0) (declare x ty v) (fun _ s => s = { s0 with env := (x, ⟨ty, some v⟩) :: s0.env })
      (fun _ _ => False) := by
  unfold declare
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst h1; subst e1
  simp only [hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  exact Hoare.post Hoare.modify' fun _ _ ⟨s0', h0, he⟩ => by subst h0; exact he

/-- What `conform` returns is valid wherever the value it was given was. -/
theorem valTy_conf {p : Program} {t : Ty} {v w : Val} {env : List (String × Binding)} (hok : t.positionOk = true)
    (hc : ConfPost p t v w) (hv : ValTy env t v) : ValTy env t w := by
  cases hl : t.positionList? with
  | some xs => rw [hc.2.2 (by rw [hl]; rfl)]; exact hv
  | none =>
      refine .free ?_
      unfold Ty.positionOk at hok
      unfold Ty.positionList? at hl
      split at hok <;> simp_all

theorem mutablesLive_ok {fn : Fn} {Γ : Env} {u : Unit} (h : mutablesLive fn Γ = .ok u) : MutLive fn Γ := by
  intro q hq hm
  unfold mutablesLive at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨u', h, _⟩ := h
  have key : ∀ (y : C Unit) (r : ForInStep PUnit), (y >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
      Except.ok r → (∃ u, y = .ok u) ∧ r = .yield PUnit.unit := by
    intro y r h; cases y <;> simp_all [bind, Except.bind, pure, Except.pure]
  obtain ⟨r, hr⟩ := forIn_ok (f := fun (q : Param) (_ : PUnit) => (if q.isMutable = true then do
      let _ ← lookupVar Γ q.name
      pure (ForInStep.yield PUnit.unit)
    else pure (ForInStep.yield PUnit.unit) : C (ForInStep PUnit))) (fun a r h => by
      split at h
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at h; obtain ⟨_, _, h⟩ := h; exact h.symm
      · simp only [except_pure_eq_ok] at h; exact h.symm) h q hq
  simp only [hm, ↓reduceIte, except_bind_eq_ok] at hr
  obtain ⟨vi, hvi, _⟩ := hr
  obtain ⟨hl, hd⟩ := lookupVar_ok hvi
  exact ⟨vi, hl, hd⟩

/-! ## The simple statements -/

section simple
variable {cx : Ctx} {n : Nat}

/-- **Declaring a borrower iterator** (`declBorrow`, #520): `decl x t (iterOf(src))` over the
`Releasable` collection of a live owner or a borrowed parameter. The iterator holds only handles of
`src`'s value (`eval_iterVar_handles`): the owner's, so `BorrowOK` (R-15-WITH-17: the lender keeps
ownership), or a borrowed parameter's, which lie outside the frame. -/
theorem stmt1_declB {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {x : String} {t : Ty} {e : Expr}
    {src : String} {u : Unit} (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L)
    (hfr : fresh Γ x = .ok u) (hcp : checkPositionTy Γ s!"declaration of {x}" t = .ok ())
    (hdb : declBorrow Γ t e = some src) (hce : check fc Γ true e t = .ok ()) :
    TPost cx.prog fc Γ L [.decl x t e] (some ((x, ⟨t, .borrower src, false⟩) :: Γ))
      ((ExceptT.run (execStmt cx (n + 1) (.decl x t e))).run s) := by
  obtain ⟨hxΓ, hxr⟩ := fresh_ok1 hfr
  obtain ⟨hok, hpl⟩ := checkPositionTy_ok hcp
  obtain ⟨rfl, _, vs, hls, hds, hrs⟩ := declBorrow_some hdb
  have hsx : src ≠ x := by intro h; subst h; rw [hxΓ] at hls; cases hls
  rw [execStmt]
  have hE := ihE fc Γ s _ t true hP hs.einv (.inr hce)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · obtain ⟨bs, ws, hbs, hws, hsub⟩ := eval_iterVar_handles (Or.inl rfl) h1
    rw [h1] at hE
    obtain ⟨hw, hvt, _, hl1⟩ := hE
    have hs1 := step_expr (p := cx.prog) (Γ := Γ) h1 hs.einv hl1
    have he1 := env_expr h1
    have hT1 : TInvN cx.prog Γ s1 L := hs.step he1 hl1 hs1.own
    have hcf := conform_ok (p := cx.prog) s1 hw s1 rfl
    have hch := conform_handles (p := cx.prog) s1 hw s1 rfl
    refine run_bind_cases (fun w s2 h2 => ?_) (fun err s2 h2 => ?_)
    · rw [h2] at hcf hch
      obtain ⟨rfl, hcp'⟩ := hcf
      obtain ⟨_, hwh⟩ := hch
      have hvw : ValTy s2.env t w := valTy_conf hok hcp' (he1 ▸ hvt)
      have hck := checkPos_ok hvw s2 rfl
      refine run_bind_cases (fun u s3 h3 => ?_) (fun err s3 h3 => ?_)
      · rw [h3] at hck
        subst hck
        have hd := declare_fresh (x := x) (ty := some t) (v := w) (hT1.envNone hxΓ) s3 rfl
        revert hd
        generalize (ExceptT.run (declare x (some t) w)).run s3 = q
        obtain ⟨q, s4⟩ := q
        cases q with
        | error e => intro h; exact h.elim
        | ok u =>
            intro hs4
            subst hs4
            refine ⟨_, rfl, ?_, Ext.cons _ (Ext.refl _ Γ), fun y vi hy hΓ => ?_⟩
            · have hBk : BindOK cx.prog ((x, ⟨some t, some w⟩) :: s3.env) ⟨t, .borrower src, false⟩
                  ⟨some t, some w⟩ := by
                refine ⟨fun _ v hv => ?_, fun _ => rfl, fun _ v hv => ?_, fun _ => rfl, fun hr => ?_, fun hr => ?_,
                  fun hr => by cases hr⟩
                · cases hv; exact hcp'.1
                · cases hv
                  exact ValTy.move hok (fun xs _ c hc => by
                    have : xs ≠ x := fun e => by subst e; rw [hT1.envNone hxΓ] at hc; cases hc
                    rw [lookup_cons_ne this]; exact hc) hvw
                · rcases hr with hr | hr <;> cases hr
                · cases hr
              refine hT1.pushB hxΓ hxr rfl hBk
                ⟨hok, fun xs hxs => ?_, (fun hr => by cases hr), (fun hr => by cases hr), fun xs vl hxs hxl => ?_⟩ ?_
                rfl (mem_names_of_lookup hls) (fun _ v hv => ?_) ?_
              · obtain ⟨vl, el, hvl, hel⟩ := hpl xs hxs
                have : xs ≠ x := fun e => by subst e; rw [hxΓ] at hvl; cases hvl
                exact ⟨vl, el, by rw [lookup_cons_ne this]; exact hvl, hel⟩
              · obtain ⟨vl0, el, hvl, _⟩ := hpl xs hxs
                have hne : xs ≠ x := fun e => by subst e; rw [hxΓ] at hvl; cases hvl
                rw [lookup_cons_ne hne] at hxl
                exact checkPositionTy_own hcp xs vl hxs hxl
              · rw [ownedOf_push hxΓ]
                simp only [ownerItem, reduceCtorEq, ↓reduceIte, Option.toList_none, List.nil_append]
                have := ownedOf_congr (Γ := Γ) (env1 := (x, ⟨some t, some w⟩) :: s3.env) (env2 := s3.env)
                  fun y hy => by
                    have : y ≠ x := fun e => by
                      subst e; have := isSome_iff_mem.mpr hy; rw [hxΓ] at this; cases this
                    exact lookup_cons_ne this
                exact hT1.own
              · simp only [Option.some.injEq] at hv; subst hv
                have hbs1 : s3.env.lookup src = some bs := by rw [he1]; exact hbs
                rcases hrs with hro | hro
                · exact .inr ⟨Deeper.front _ (mem_names_of_lookup hls), vs, bs, ws,
                    by rw [lookup_cons_ne hsx]; exact hls, hro, by rw [lookup_cons_ne hsx]; exact hbs1, hws,
                    fun i hi => hsub i (hwh ▸ hi)⟩
                · exact .inl fun i hi => hs.outer src vs bs ws hls (by rw [hro]; decide)
                    (fun _ h => by rw [hro] at h; cases h) (.inl hds) hbs hws i (hsub i (hwh ▸ hi))
              · exact hs1.own
            · by_cases hyx : y = x
              · subst hyx; simp at hy; subst hy; simp
              · rw [lookup_cons_ne hyx] at hy; rw [hΓ] at hy; cases hy
      · rw [h3] at hck; exact hck.elim
    · rw [h2] at hcf
      obtain ⟨rfl, rfl⟩ := hcf
      exact ⟨Γ, AtP.refl hT1⟩
  · rw [h1] at hE
    exact tpost_expr_err hs h1 hE

theorem stmt1_decl {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {x : String} {t : Ty} {e : Expr}
    {r : Option Env} (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L)
    (hc : checkStmt fc Γ (.decl x t e) = .ok r) :
    TPost cx.prog fc Γ L [.decl x t e] r ((ExceptT.run (execStmt cx (n + 1) (.decl x t e))).run s) := by
  simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at hc
  obtain ⟨u1, hfr, role, hdr, rfl⟩ := hc
  obtain ⟨hcp, hdc⟩ := declRole_cases hdr
  rcases hdc with ⟨rfl, hnh, hce⟩ | ⟨src, rfl, hdb, hce⟩
  rotate_left
  · exact stmt1_declB ihE hP hs hfr hcp hdb hce
  obtain ⟨hxΓ, hxr⟩ := fresh_ok1 hfr
  have hnh := noHandle_ok hnh
  obtain ⟨hok, hpl⟩ := checkPositionTy_ok hcp
  rw [execStmt]
  have hE := ihE fc Γ s e t false hP hs.einv (.inr hce)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · rw [h1] at hE
    obtain ⟨hw, hvt, _, hl1⟩ := hE
    have hs1 := step_expr (p := cx.prog) (Γ := Γ) h1 hs.einv hl1
    have he1 := env_expr h1
    have hT1 : TInvN cx.prog Γ s1 L := hs.step he1 hl1 hs1.own
    have hcf := conform_ok (p := cx.prog) s1 hw s1 rfl
    refine run_bind_cases (fun w s2 h2 => ?_) (fun err s2 h2 => ?_)
    · rw [h2] at hcf
      obtain ⟨rfl, hcp'⟩ := hcf
      have hvw : ValTy s2.env t w := valTy_conf hok hcp' (he1 ▸ hvt)
      have hck := checkPos_ok hvw s2 rfl
      refine run_bind_cases (fun u s3 h3 => ?_) (fun err s3 h3 => ?_)
      · rw [h3] at hck
        subst hck
        have hd := declare_fresh (x := x) (ty := some t) (v := w) (hT1.envNone hxΓ) s3 rfl
        revert hd
        generalize (ExceptT.run (declare x (some t) w)).run s3 = q
        obtain ⟨q, s4⟩ := q
        cases q with
        | error e => intro h; exact h.elim
        | ok u =>
            intro hs4
            subst hs4
            refine ⟨_, rfl, ?_, Ext.cons _ (Ext.refl _ Γ), fun y vi hy hΓ => ?_⟩
            · have hBk : BindOK cx.prog ((x, ⟨some t, some w⟩) :: s3.env) ⟨t, .plain, false⟩ ⟨some t, some w⟩ := by
                refine ⟨fun _ v hv => ?_, fun _ => rfl, fun _ v hv => ?_, fun _ => rfl, fun hr => ?_, fun hr => ?_,
                  fun hr => by cases hr⟩
                · cases hv; exact hcp'.1
                · cases hv
                  exact ValTy.move hok (fun xs _ c hc => by
                    have : xs ≠ x := fun e => by subst e; rw [hT1.envNone hxΓ] at hc; cases hc
                    rw [lookup_cons_ne this]; exact hc) hvw
                · rcases hr with hr | hr <;> cases hr
                · cases hr
              refine hT1.push hxΓ hxr rfl hBk
                ⟨hok, fun xs hxs => ?_, fun _ => hnh, (fun hr => by cases hr), fun xs vl hxs hxl => ?_⟩ ?_
                (fun _ _ v hv i hi => ?_) ?_
              · obtain ⟨vl, el, hvl, hel⟩ := hpl xs hxs
                have : xs ≠ x := fun e => by subst e; rw [hxΓ] at hvl; cases hvl
                exact ⟨vl, el, by rw [lookup_cons_ne this]; exact hvl, hel⟩
              · obtain ⟨vl0, el, hvl, _⟩ := hpl xs hxs
                have hne : xs ≠ x := fun e => by subst e; rw [hxΓ] at hvl; cases hvl
                rw [lookup_cons_ne hne] at hxl
                exact checkPositionTy_own hcp xs vl hxs hxl
              · rw [ownedOf_push hxΓ]
                simp only [ownerItem, Role.plain, reduceCtorEq, ↓reduceIte, Option.toList_none, List.nil_append]
                have := ownedOf_congr (Γ := Γ) (env1 := (x, ⟨some t, some w⟩) :: s3.env) (env2 := s3.env)
                  fun y hy => by
                    have : y ≠ x := fun e => by
                      subst e; have := isSome_iff_mem.mpr hy; rw [hxΓ] at this; cases this
                    exact lookup_cons_ne this
                exact hT1.own
              · simp only [Option.some.injEq] at hv; subst hv
                rw [WT.handles_nil hcp'.1 hnh] at hi; cases hi
              · exact hs1.own
            · by_cases hyx : y = x
              · subst hyx; simp at hy; subst hy; simp
              · rw [lookup_cons_ne hyx] at hy; rw [hΓ] at hy; cases hy
      · rw [h3] at hck; exact hck.elim
    · rw [h2] at hcf
      obtain ⟨rfl, rfl⟩ := hcf
      exact ⟨Γ, AtP.refl hT1⟩
  · rw [h1] at hE
    exact tpost_expr_err hs h1 hE

end simple

theorem Hoare.anyE {α : Type} {P : St → Prop} {x : M α} {Q : α → St → Prop} {E : Signal → St → Prop}
    (h : Hoare P x Q (fun _ _ => False)) : Hoare P x Q E :=
  Hoare.conseq h (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.elim)

theorem tpost_of_hoare {x : M Unit} {s : St} {P : Except Signal Unit × St → Prop}
    (h : Hoare (· = s) x (fun a s' => P (.ok a, s')) (fun e s' => P (.error e, s'))) :
    P ((ExceptT.run x).run s) :=
  run_hoare h (fun _ _ h => h) (fun _ _ h => h)

theorem setVal_eq {x : String} {o : Option Val} {s0 : St} :
    Hoare (· = s0) (setVal x o) (fun _ s => s = { s0 with env := updateEnv x (fun b => { b with val := o }) s0.env })
      (fun _ _ => False) := by
  unfold setVal
  exact Hoare.post Hoare.modify' fun _ _ ⟨s1, h1, he⟩ => by subst h1; subst he; rfl

/-- A computation whose only abrupt end is a fault: any signal postcondition true of a fault. -/
theorem Hoare.onlyFatal {α : Type} {P : St → Prop} {x : M α} {Q : α → St → Prop} {E : Signal → St → Prop}
    (h : Hoare P x Q (fun e _ => e = .fatal)) (hE : ∀ s, E .fatal s) : Hoare P x Q E :=
  Hoare.conseq h (fun _ h => h) (fun _ _ h => h) (fun _ s h => h ▸ hE s)

theorem releaseId_live {cx : Ctx} {i : HandleId} {s0 : St} (hi : i ∈ s0.live) :
    Hoare (· = s0) (releaseId cx i) (fun _ s => s = s0.releasing i) (fun e _ => e = .fatal) :=
  Hoare.releaseId' (fun _ h _ _ _ => by rw [h]) (fun _ _ _ => rfl)
    (fun _ _ h hc => by subst h; rw [List.contains_iff_mem.mpr hi] at hc; cases hc)

/-- What releasing distinct live handles does: the owner table loses exactly them, in order. -/
def RelPost (hs : List HandleId) (s0 s : St) : Prop :=
  s.env = s0.env ∧ s0.live.Perm (hs ++ s.live) ∧ (OwnInv s0 → OwnInv s)

theorem relPost_cons {i : HandleId} {is : List HandleId} {s0 s : St} (hi : i ∈ s0.live)
    (h : RelPost is (s0.releasing i) s) : RelPost (i :: is) s0 s := by
  obtain ⟨he, hp, ho⟩ := h
  refine ⟨he, (List.perm_cons_erase hi).trans (hp.cons i), fun h0 => ho ?_⟩
  exact OwnP.ownInv_releasing (by simpa using hi) h0

theorem releaseLive_tail {i : HandleId} {is : List HandleId} {s0 : St} (hnd : (i :: is).Nodup)
    (hl : ∀ j ∈ i :: is, j ∈ s0.live) : is.Nodup ∧ ∀ j ∈ is, j ∈ (s0.releasing i).live := by
  have hnd' := List.nodup_cons.mp hnd
  exact ⟨hnd'.2, fun j hj =>
    (List.mem_erase_of_ne (fun e => hnd'.1 (by subst e; exact hj))).mpr (hl j (.tail _ hj))⟩

theorem releaseUnwind_live {cx : Ctx} : ∀ {p : Panic} {hs : List HandleId} {s0 : St}, hs.Nodup →
    (∀ i ∈ hs, i ∈ s0.live) →
    Hoare (· = s0) (releaseUnwind (releaseId cx) p hs) (fun _ s => RelPost hs s0 s) (fun e _ => e = .fatal)
  | _, [], s0, _, _ => by
      rw [releaseUnwind]; exact Hoare.pure' fun s h => by subst h; exact ⟨rfl, List.Perm.refl _, id⟩
  | _, i :: is, s0, hnd, hl => by
      rw [releaseUnwind]
      have ⟨hnd', hl'⟩ := releaseLive_tail hnd hl
      refine Hoare.bind' (releaseId_live (hl i (.head _))) fun q => Hoare.intro fun s1 h1 => ?_
      subst h1
      cases q <;> exact Hoare.post (releaseUnwind_live hnd' hl') fun _ _ h => relPost_cons (hl i (.head _)) h

/-- Releasing distinct live handles: the owner table loses exactly them, in order; a release
step can fault, never get stuck. -/
theorem releaseAll_live {cx : Ctx} : ∀ {hs : List HandleId} {s0 : St}, hs.Nodup → (∀ i ∈ hs, i ∈ s0.live) →
    Hoare (· = s0) (releaseAll (releaseId cx) hs) (fun _ s => RelPost hs s0 s) (fun e _ => e = .fatal)
  | [], s0, _, _ => by
      rw [releaseAll]; exact Hoare.pure' fun s h => by subst h; exact ⟨rfl, List.Perm.refl _, id⟩
  | i :: is, s0, hnd, hl => by
      rw [releaseAll]
      have ⟨hnd', hl'⟩ := releaseLive_tail hnd hl
      refine Hoare.bind' (releaseId_live (hl i (.head _))) fun q => Hoare.intro fun s1 h1 => ?_
      subst h1
      cases q with
      | none => exact Hoare.post (releaseAll_live hnd' hl') fun _ _ h => relPost_cons (hl i (.head _)) h
      | some q =>
          exact Hoare.map' (Hoare.post (releaseUnwind_live hnd' hl') fun _ _ h => relPost_cons (hl i (.head _)) h)

/-- The handles an owner holds are distinct (the owner table has no duplicates). -/
theorem TInvN.owned_nodup {p : Program} {Γ : Env} {s : St} {L : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} {w : Val} (hT : TInvN p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hb : s.env.lookup h = some b) (hv : b.val = some w) : w.handles.Nodup := by
  have h1 : (ownedOf Γ s.env ++ L).Nodup := hT.own.nodup_iff.mp hT.ownInv.nodup
  have h2 := (List.nodup_append.mp h1).1
  have h3 := (ownedOf_release hb hv hT.nd hl hr).nodup_iff.mp h2
  exact (List.nodup_append.mp h3).1

section simple2
variable {cx : Ctx} {n : Nat}

theorem stmt1_jump {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {stm : Stmt} {r : Option Env}
    (hj : stm = .exit ∨ stm = .next) (hs : TInvN cx.prog Γ s L) (hc : checkStmt fc Γ stm = .ok r) :
    TPost cx.prog fc Γ L [stm] r ((ExceptT.run (execStmt cx (n + 1) stm)).run s) := by
  have hd : fc.loopDepth ≠ 0 := by
    intro h0
    rcases hj with rfl | rfl <;> simp [checkStmt, h0, fail, throw, throwThe, MonadExceptOf.throw] at hc
  -- an `exit` or a `next`: `Check` found what the loop's end, or its head, takes live live here
  -- (R-00-MUTABLE-20)
  have h0 : (fc.loopDepth == 0) = false := by simpa using hd
  rcases hj with rfl | rfl <;> rw [execStmt] <;>
    simp only [checkStmt, h0, Bool.false_eq_true, ↓reduceIte] at hc <;>
    exact ⟨hd, Γ, atJump_live hc, AtP.refl hs⟩

/-- A payload of the record type its `panic` names is that record (`payloadTyOk`, `payloadOk`). -/
theorem payloadOk_of_wt {p : Program} {pr : Option String} {t : Ty} {v : Val}
    (hne : pr ≠ some endedNm) (ht : payloadTyOk pr t = true) (hw : WT p t v) : payloadOk pr v = true := by
  cases pr with
  | none => rfl
  | some R => cases hw <;> simp_all [payloadTyOk, payloadOk]

/-- A `panic` `Check` accepts names only its payload's static record type. -/
theorem panic_check_ty {fc : FnCx} {Γ : Env} {e : Expr} {pr : Option String} {site : Option PanicSite} {r : Option Env}
    (hc : checkStmt fc Γ (.panic e pr site) = .ok r) :
    ∃ t, infer fc Γ false e = .ok t ∧ payloadTyOk pr t = true := by
  simp only [checkStmt] at hc
  cases hi : infer fc Γ false e with
  | error _ => simp [hi, bind, Except.bind] at hc
  | ok t =>
    refine ⟨t, rfl, ?_⟩
    cases hq : payloadTyOk pr t
    · exfalso
      simp only [hi, hq, noHandle, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
        Bool.not_false, ↓reduceIte] at hc
      repeat' split at hc
      all_goals simp_all [pure, Except.pure]
    · rfl

theorem stmt1_panic {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {e : Expr} {pr : Option String} {site : Option PanicSite}
    {r : Option Env}
    (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L)
    (hc : checkStmt fc Γ (.panic e pr site) = .ok r) :
    TPost cx.prog fc Γ L [.panic e pr site] r ((ExceptT.run (execStmt cx (n + 1) (.panic e pr site))).run s) := by
  obtain ⟨t, hinf, hpt⟩ := panic_check_ty hc
  rw [execStmt]
  unfold payloadAt
  have hE := ihE fc Γ s e t false hP hs.einv (.inl hinf)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · rw [h1] at hE
    have hs1 := step_expr (p := cx.prog) (Γ := Γ) h1 hs.einv hE.2.2.2
    by_cases hend : pr = some endedNm
    · have hok : payloadSig pr v = .panic (.runtime .allocationFailure) := by simp [payloadSig, hend]
      simp only [hok]
      exact ⟨Γ, AtP.refl (hs.step (env_expr h1) hE.2.2.2 hs1.own)⟩
    · have hok : payloadSig pr v = .panic (.user v) := by
        simp [payloadSig, hend, payloadOk_of_wt hend hpt hE.1]
      simp only [hok]
      exact ⟨Γ, AtP.refl (hs.step (env_expr h1) hE.2.2.2 hs1.own)⟩
  · rw [h1] at hE; exact tpost_expr_err hs h1 hE

/-- `raise g` evaluates to the catalogue panic, a panic the checker's `none` accounts for as a
`panic`'s. -/
theorem stmt1_raise {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {g : Catalogue} {r : Option Env}
    (hs : TInvN cx.prog Γ s L) (hc : checkStmt fc Γ (.raise g) = .ok r) :
    TPost cx.prog fc Γ L [.raise g] r ((ExceptT.run (execStmt cx (n + 1) (.raise g))).run s) := by
  rw [execStmt]; unfold raise
  exact ⟨Γ, AtP.refl hs⟩

theorem stmt1_ret {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {e : Expr} {r : Option Env}
    (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hc : checkStmt fc Γ (.ret e) = .ok r) :
    TPost cx.prog fc Γ L [.ret e] r ((ExceptT.run (execStmt cx (n + 1) (.ret e))).run s) := by
  simp only [checkStmt] at hc
  split at hc
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at hc
  rename_i t hrt
  simp only [except_bind_eq_ok, except_pure_eq_ok] at hc
  obtain ⟨u1, hnh, u2, hce, u3, hml, rfl⟩ := hc
  have hnh := noHandle_ok hnh
  rw [execStmt]
  have hE := ihE fc Γ s e t false hP hs.einv (.inr hce)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · rw [h1] at hE
    obtain ⟨hw, hvt, _, hl1⟩ := hE
    have hs1 := step_expr (p := cx.prog) (Γ := Γ) h1 hs.einv hl1
    have he1 := env_expr h1
    refine ⟨t, Γ, [], s1.env, hrt, hw, rfl, by simp, fun y hy => by simp at hy, ?_, he1 ▸ hvt,
      mutablesLive_ok hml, .inr hnh, (hs.step he1 hl1 hs1.own).outer, (hs.step he1 hl1 hs1.own).borrow⟩
    rw [handleOf_none_of hnh hw, List.nil_append]
    exact AtP.refl (hs.step he1 hl1 hs1.own)
  · rw [h1] at hE; exact tpost_expr_err hs h1 hE

end simple2

/-! ## Expressions inside statements -/

/-- An expression, as a Hoare triple: its post, the frame unchanged, the owner table consistent. -/
theorem expr_hoare {cx : Ctx} {n : Nat} {fc : FnCx} {Γ : Env} {s : St} {e : Expr} {T : Ty} {ap : Bool}
    (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s) (hty : TypedAt fc Γ ap e T) :
    Hoare (· = s) (evalExpr cx n e)
      (fun v s' => EPost1 cx.prog s T (.ok v, s') ∧ s'.env = s.env ∧ OwnInv s' ∧
        (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s'))
      (fun err s' => EPost1 cx.prog s T (.error err, s') ∧ s'.env = s.env ∧ OwnInv s') := by
  intro s0 h0
  subst h0
  have hE := ihE fc Γ s0 e T ap hP hinv hty
  have he := (eval_env cx n).1 e s0
  have ho := (ownAt cx n).expr e s0 hinv.own
  revert hE he ho
  generalize (ExceptT.run (evalExpr cx n e)).run s0 = q
  obtain ⟨r, s'⟩ := q
  cases r
  · exact fun hE he ho => ⟨hE, he, ho⟩
  · exact fun hE he ho => ⟨hE, he, ho, rfl⟩

/-- `Check`'s view after a statement with the same names: no owner was pushed. -/
theorem NoOwnerPushed.of_names {Γ Γ' : Env} (h : Γ'.map Prod.fst = Γ.map Prod.fst) : NoOwnerPushed Γ Γ' :=
  fun x _ hx hΓ => by
    have := isSome_iff_mem.mpr (h ▸ mem_names_of_lookup hx)
    rw [hΓ] at this; cases this

theorem names_killPositions (Γ : Env) (L : List String) : (killPositions Γ L).map Prod.fst = Γ.map Prod.fst :=
  (same_markDead Γ _).same_names

/-- An expression inside a statement: on a value, the statement goes on in a frame where the
invariant holds; an abrupt completion is a quiet one. -/
theorem stmt_expr_bind {cx : Ctx} {n : Nat} {fc fc' : FnCx} {Γ Γ0 : Env} {s : St} {L : List HandleId} {e : Expr}
    {T : Ty} {ap : Bool} {b : List Stmt} {r : Option Env} {k : Val → M Unit}
    (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hty : TypedAt fc Γ ap e T)
    (hq : ∀ q s', TInvN cx.prog Γ s' L → TPost cx.prog fc' Γ0 L b r (.error (.panic q), s'))
    (hk : ∀ v s2, WT cx.prog T v → ValTy s.env T v → (∀ i ∈ v.handles, i ∈ s.live) →
      TInvN cx.prog Γ s2 L → s2.env = s.env → (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s2) →
      Hoare (· = s2) (k v) (fun a s' => TPost cx.prog fc' Γ0 L b r (.ok a, s'))
        (fun er s' => TPost cx.prog fc' Γ0 L b r (.error er, s'))) :
    Hoare (· = s) (evalExpr cx n e >>= k) (fun a s' => TPost cx.prog fc' Γ0 L b r (.ok a, s'))
      (fun er s' => TPost cx.prog fc' Γ0 L b r (.error er, s')) := by
  refine Hoare.bind' (Hoare.conseq (expr_hoare ihE hP hs.einv hty) (fun _ h => h) (fun _ _ h => h)
    (fun er s' ⟨hE, he, ho⟩ => ?_)) fun v => Hoare.intro fun s2 ⟨hE, he, ho, hrun⟩ => ?_
  · cases er with
    | panic q => exact hq _ _ (hs.step he (hE.2 q rfl) ho)
    | fatal => trivial
    | fuel => trivial
    | _ => exact hE.1.elim
  · exact hk v s2 hE.1 hE.2.1 hE.2.2.1 (hs.step he hE.2.2.2 ho) he hrun

theorem positionsOf_mem {Γ : Env} {x y : String} (hnd : NDE Γ) (h : y ∈ positionsOf Γ x) :
    ∃ vi, Γ.lookup y = some vi ∧ vi.ty.positionList? = some x := by
  unfold positionsOf at h
  obtain ⟨⟨z, vz⟩, hz, he⟩ := List.mem_filterMap.mp h
  by_cases hp : (vz.ty.positionList? == some x) = true
  · simp only [hp, ↓reduceIte, Option.some.injEq] at he
    subst he
    exact ⟨vz, lookup_of_mem_nd hnd hz, by simpa using hp⟩
  · simp [hp] at he

theorem mem_positionsOf {Γ : Env} {x y : String} {vi : VarInfo} (hl : Γ.lookup y = some vi)
    (hp : vi.ty.positionList? = some x) : y ∈ positionsOf Γ x := by
  unfold positionsOf
  exact List.mem_filterMap.mpr ⟨(y, vi), List.lookup_mem' hl, by simp [hp]⟩

theorem lookup_kill1 (Γ : Env) (x y : String) : (killPositions Γ [x]).lookup y =
    (Γ.lookup y).map fun vi => if (positionsOf Γ x).contains y then { vi with dead := true } else vi := by
  unfold killPositions
  rw [lookup_markDead]
  simp

section assign
variable {cx : Ctx} {n : Nat}

/-- A live binding revived is unchanged. -/
theorem modify_revive_live {Γ : Env} {x : String} {vi : VarInfo} (hnd : NDE Γ) (hl : Γ.lookup x = some vi)
    (hd : vi.dead = false) : Γ.modify x (fun vi => { vi with dead := false }) = Γ := by
  unfold Env.modify
  conv => rhs; rw [← List.map_id Γ]
  apply List.map_congr_left
  intro ⟨y, w⟩ hm
  by_cases hy : y = x
  · subst hy
    have := lookup_of_mem_nd hnd hm
    rw [hl] at this; cases this
    obtain ⟨t, r, d⟩ := vi
    simp only at hd; subst hd
    simp
  · simp [hy]

/-- **Advancing a borrower iterator** (`assignBorrow`, `it = iterAdvance(y)`): the new iterator
holds only handles of `y`'s, a borrower of the same source, so keeps `BorrowOK` (`TInvN.updateB`). -/
theorem stmt1_assignB {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {x : String} {e : Expr} {vi : VarInfo}
    (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hl : Γ.lookup x = some vi)
    (hab : assignBorrow Γ vi e = true) (hce : check fc Γ true e vi.ty = .ok ())
    (hext : Ext (Kof [.assign x e]) Γ (if keepsLength x e = true then Γ.modify x (fun vi => { vi with dead := false })
        else killPositions (Γ.modify x (fun vi => { vi with dead := false })) [x])) :
    TPost cx.prog fc Γ L [.assign x e] (some (if keepsLength x e = true then Γ.modify x (fun vi => { vi with dead := false })
        else killPositions (Γ.modify x (fun vi => { vi with dead := false })) [x]))
      ((ExceptT.run (execStmt cx (n + 1) (.assign x e))).run s) := by
  obtain ⟨src, et, y, vy, hr, hty, hd, rfl, hly, hdy, hry⟩ := assignBorrow_true hab
  have hΓf : (if keepsLength x (.prim .iterAdvance [.var y]) = true then Γ.modify x (fun vi => { vi with dead := false })
      else killPositions (Γ.modify x (fun vi => { vi with dead := false })) [x]) = killPositions Γ [x] := by
    rw [modify_revive_live hs.nd hl hd]; rfl
  rw [hΓf] at hext ⊢
  obtain ⟨b, hb⟩ := hs.inEnv hl
  have hB := hs.bind x vi b hl hb
  have hbt : b.ty = some vi.ty := hB.typed (by simp [VarInfo.typedB, hr, hty, Ty.isIter, Role.typedRole])
  have hok : vi.ty.positionOk = true := (hs.wf x vi hl).posok
  rw [execStmt]
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  rw [h1, e1]
  simp only [hbt]
  have hnh : ∀ i, b.val ≠ some (.handle i) := fun i hv => by
    have := hB.wt (.inl hd) _ hv; rw [hty] at this; cases this
  split
  · rename_i i hv; exact absurd hv (hnh i)
  refine stmt_expr_bind ihE hP hs (.inr hce) (fun q s' hT => ⟨Γ, AtP.refl hT⟩) fun v s2 hw hvt _ hT2 he2 hrun => ?_
  obtain ⟨by', wy, hby, hwy, hsub⟩ := eval_iterVar_handles (Or.inr (Or.inr rfl)) hrun
  refine Hoare.bind' (Hoare.conseq (Hoare.and (conform_ok s2 hw) (conform_handles s2 hw)) (fun _ h => h)
    (fun _ _ h => h) (fun er s' ⟨⟨e', her⟩, _⟩ => by subst e'; subst her; exact ⟨Γ, AtP.refl hT2⟩))
    fun w => Hoare.intro fun s3 ⟨⟨e3, hcw⟩, ⟨_, hwh⟩⟩ => ?_
  subst e3
  have hvw : ValTy s3.env vi.ty w := valTy_conf hok hcw (he2 ▸ hvt)
  refine Hoare.bind' (checkPos_ok hvw).anyE fun _ => Hoare.intro fun s4 e4 => ?_
  subst e4
  refine Hoare.post setVal_eq.anyE fun _ s5 e5 => ?_
  subst e5
  have hpos0 : ∀ xs, vi.ty.positionList? = some xs → False := fun xs h => by rw [hty] at h; cases h
  refine ⟨_, rfl, (hT2.updateB (o := some w) (s' := { s4 with env := updateEnv x (fun b => { b with val := some w }) s4.env }) hl hr (by rw [he2]; exact hb) rfl rfl hT2.ownInv
    ⟨(fun _ v hv => by cases hv; exact hcw.1), (fun _ => rfl),
      (fun _ v hv => by cases hv; exact ValTy.relist hok (fun xs h => (hpos0 xs h).elim) hvw),
      (fun _ => hbt), (fun h => by rcases h with h | h <;> rw [hr] at h <;> cases h),
      (fun h => by rw [hr] at h; cases h), (fun h => by rw [hr] at h; cases h)⟩
    (fun z vi0 _ hz _ hp => by
      obtain ⟨vl, el, hvl, hel⟩ := (hs.wf z vi0 hz).posList x hp
      rw [hl] at hvl; cases hvl; rw [hty] at hel; cases hel)
    (fun _ v' hv => by
      cases hv
      rcases hT2.borrow y vy src by' wy hly hry hdy (by rw [he2]; exact hby) hwy with hL |
          ⟨_, vs, bs, w', hls, hrs, hbs, hws, hsub'⟩
      · exact .inl fun i hi => hL i (hsub i (hwh ▸ hi))
      · have hsx : src ≠ x := by intro h; subst h; rw [hl] at hls; cases hls; rw [hr] at hrs; cases hrs
        exact .inr ⟨hT2.deep x vi src hl hr hd, vs, bs, w', hls, hrs,
          by rw [lookup_update_ne hsx]; exact hbs, hws, fun i hi => hsub' i (hsub i (hwh ▸ hi))⟩)).killPositions [x],
    hext, NoOwnerPushed.of_names (same_markDead _ _).same_names⟩

theorem stmt1_assign {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {x : String} {e : Expr}
    {r : Option Env} (ihE : ExprOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L)
    (hc : checkStmt fc Γ (.assign x e) = .ok r) :
    TPost cx.prog fc Γ L [.assign x e] r ((ExceptT.run (execStmt cx (n + 1) (.assign x e))).run s) := by
  have hc0 := hc
  obtain ⟨vi, hl, _, hcs, rfl⟩ := check_assign_inv hc
  obtain ⟨hext, hndΓ'⟩ := check_ext (KSub.self _) hs.nd hc0
  rcases hcs with ⟨hpl, hce⟩ | ⟨hab, hce⟩
  rotate_left
  · exact stmt1_assignB ihE hP hs hl hab hce hext
  obtain ⟨b, hb⟩ := hs.inEnv hl
  have hB := hs.bind x vi b hl hb
  have hbt : b.ty = some vi.ty := hB.typed (VarInfo.typedB_of_role (by rw [hpl]; decide))
  have hnoh : vi.ty.hasHandle = false := (hs.wf x vi hl).plain hpl
  have hok : vi.ty.positionOk = true := (hs.wf x vi hl).posok
  rw [execStmt]
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  rw [h1, e1]
  simp only [hbt]
  have hnh : ∀ i, b.val ≠ some (.handle i) := fun i hv => WT.not_handle hnoh (hB.wt (.inr (by rw [hpl]; decide)) _ hv) i rfl
  split
  · rename_i i hv; exact absurd hv (hnh i)
  refine stmt_expr_bind ihE hP hs (.inr hce) (fun q s' hT => ⟨Γ, AtP.refl hT⟩) fun v s2 hw hvt _ hT2 he2 hrun => ?_
  refine Hoare.bind' (Hoare.conseq (conform_ok s2 hw) (fun _ h => h) (fun _ _ h => h)
    (fun er s' ⟨e', her⟩ => by subst e'; subst her; exact ⟨Γ, AtP.refl hT2⟩)) fun w => Hoare.intro fun s3 ⟨e3, hcw⟩ => ?_
  subst e3
  have hvw : ValTy s3.env vi.ty w := valTy_conf hok hcw (he2 ▸ hvt)
  refine Hoare.bind' (checkPos_ok hvw).anyE fun _ => Hoare.intro fun s4 e4 => ?_
  subst e4
  refine Hoare.post setVal_eq.anyE fun _ s5 e5 => ?_
  subst e5
  have hrev : ∀ vi : VarInfo, ({ vi with dead := false } : VarInfo).ty = vi.ty ∧
      ({ vi with dead := false } : VarInfo).role = vi.role := fun _ => ⟨rfl, rfl⟩
  have hsm := same_modify Γ x hrev
  have hndm : NDE (Γ.modify x fun vi => { vi with dead := false }) := hs.nd.of_names hsm.same_names
  -- `Check`'s view after the assignment, binding by binding
  have key : ∀ y vi', (if keepsLength x e = true then Γ.modify x (fun vi => { vi with dead := false })
        else killPositions (Γ.modify x fun vi => { vi with dead := false }) [x]).lookup y = some vi' →
      ∀ vi0, Γ.lookup y = some vi0 → y ≠ x →
        (vi'.dead = vi0.dead ∨ (vi'.dead = true ∧ vi0.ty.positionList? = some x)) ∧
        (vi0.ty.positionList? = some x → keepsLength x e = false → vi'.dead = true) := by
    intro y vi' hy vi0 h0 hyx
    have hm : (Γ.modify x fun vi => { vi with dead := false }).lookup y = some vi0 := by
      rw [lookup_modify, if_neg hyx, h0]
    split at hy
    · rename_i hk
      rw [hm] at hy; cases hy
      exact ⟨.inl rfl, fun _ h => by rw [hk] at h; cases h⟩
    · rename_i hk
      rw [lookup_kill1, hm] at hy
      simp only [Option.map_some, Option.some.injEq] at hy
      subst hy
      split
      · rename_i hc
        obtain ⟨vi1, hl1, hp1⟩ := positionsOf_mem hndm (by simpa using hc)
        rw [hm] at hl1; cases hl1
        exact ⟨.inr ⟨rfl, hp1⟩, fun _ _ => rfl⟩
      · rename_i hc
        exact ⟨.inl rfl, fun hp _ => absurd (List.contains_iff_mem.mpr (mem_positionsOf hm hp)) hc⟩
  refine ⟨_, rfl, TInvN.update hT2 hl hpl (by rw [he2]; exact hb) rfl rfl hT2.ownInv
    (fun v h => by cases h; exact hcw.1) ?_ ?_, hext, ?_⟩
  · split
    · exact hsm
    · exact hsm.same_trans (same_markDead _ _)
  · intro y vi' vi0 hy h0
    refine ⟨fun hr => ?_, fun hyx hd => ?_, fun hyx hd hp => ?_, fun hyx hd => ?_⟩
    · have hyx : y ≠ x := by intro e; subst e; rw [hl] at h0; cases h0; rw [hpl] at hr; cases hr
      rcases (key y vi' hy vi0 h0 hyx).1 with h | ⟨_, hp⟩
      · exact h
      · rw [positionList_none ((hs.wf y vi0 h0).owner hr).2] at hp; cases hp
    · rcases (key y vi' hy vi0 h0 hyx).1 with h | ⟨h, _⟩
      · rw [← h]; exact hd
      · rw [h] at hd; cases hd
    · cases hk : keepsLength x e
      · have := (key y vi' hy vi0 h0 hyx).2 hp hk; rw [this] at hd; cases hd
      · obtain ⟨i, w', rfl⟩ := keepsLength_inv hk
        obtain ⟨b0, vs, vs', hb0, hbv0, hv, hlen⟩ := eval_update_length hrun
        rw [hb] at hb0; cases hb0
        obtain ⟨ws, hws, hlw⟩ := hcw.2.1 vs' hv
        exact ⟨vs, ws, hbv0, by rw [hws], by rw [hlw, hlen]⟩
    · subst hyx
      refine ⟨w, rfl, ValTy.relist hok (fun z hz c vs hc hcv => ?_) hvw⟩
      have hzx : z ≠ y := by
        intro e; subst e
        obtain ⟨vl, el, hvl, hel⟩ := (hs.wf z vi hl).posList z hz
        rw [hl] at hvl; cases hvl
        rw [hel] at hz; simp [Ty.positionList?] at hz
      exact ⟨c, vs, by rw [lookup_update_ne hzx]; exact hc, hcv, rfl⟩
  · refine NoOwnerPushed.of_names ?_
    split
    · exact hsm.same_names
    · exact (hsm.same_trans (same_markDead _ _)).same_names

end assign

/-! ## Sequencing -/

theorem AtP.mono {p : Program} {b b' : List Stmt} {Γ Γ' : Env} {L : List HandleId} {s : St} (hK : KSub b (Kof b'))
    (h : AtP p b Γ L Γ' s) : AtP p b' Γ L Γ' s := ⟨h.1, Ext.mono hK h.2.1, h.2.2⟩

theorem AtP.trans {p : Program} {b b1 b2 : List Stmt} {Γ Γ1 Γ' : Env} {L : List HandleId} {s1 s' : St}
    (h1 : AtP p b1 Γ L Γ1 s1) (h2 : AtP p b2 Γ1 L Γ' s') (k1 : KSub b1 (Kof b)) (k2 : KSub b2 (Kof b)) :
    AtP p b Γ L Γ' s' :=
  ⟨h2.1, (Ext.mono k1 h1.2.1).trans (Ext.mono k2 h2.2.1), h1.2.2.trans h2.2.2 h2.2.1 h2.1.nd⟩

theorem AtPP.mono {p : Program} {b b' : List Stmt} {Γ Γ' : Env} {L : List HandleId} {s : St} (hK : KSub b (Kof b'))
    (h : AtPP p b Γ L Γ' s) : AtPP p b' Γ L Γ' s := ⟨h.1, Ext.monoP hK h.2.1, h.2.2⟩

theorem AtP.transP {p : Program} {b b1 b2 : List Stmt} {Γ Γ1 Γ' : Env} {L : List HandleId} {s1 s' : St}
    (h1 : AtP p b1 Γ L Γ1 s1) (h2 : AtPP p b2 Γ1 L Γ' s') (k1 : KSub b1 (Kof b)) (k2 : KSub b2 (Kof b)) :
    AtPP p b Γ L Γ' s' :=
  ⟨h2.1, (Ext.mono k1 h1.2.1).toPan.trans (Ext.monoP k2 h2.2.1), h1.2.2.trans h2.2.2 h2.2.1 h2.1.nd⟩

/-- `AtP` for a list of handles `L'`, given at `L`: only the invariant's `L` differs. -/
theorem RetP.mono {p : Program} {fc : FnCx} {b b' : List Stmt} {Γ : Env} {L : List HandleId} {v : Val} {s : St}
    (hK : KSub b (Kof b')) (h : RetP p fc Γ L b v s) : RetP p fc Γ L b' v s := by
  obtain ⟨t, Γ', pre, envA, h1, h2, h3, h4, h5, ha, h6, h7⟩ := h
  exact ⟨t, Γ', pre, envA, h1, h2, h3, h4, h5, ha.mono hK, h6, h7⟩

theorem RetP.trans {p : Program} {fc : FnCx} {b b1 b2 : List Stmt} {Γ Γ1 : Env} {L : List HandleId} {v : Val}
    {s1 s' : St} (h1 : AtP p b1 Γ L Γ1 s1) (h2 : RetP p fc Γ1 L b2 v s') (k1 : KSub b1 (Kof b))
    (k2 : KSub b2 (Kof b)) : RetP p fc Γ L b v s' := by
  obtain ⟨t, Γ', pre, envA, e1, e2, e3, e4, e5, ha, e6, e7⟩ := h2
  exact ⟨t, Γ', pre, envA, e1, e2, e3, e4, e5,
    ⟨ha.1, (Ext.mono k1 h1.2.1).trans (Ext.mono k2 ha.2.1), h1.2.2.trans ha.2.2 ha.2.1 ha.1.nd⟩, e6, e7⟩

/-- An abrupt completion of a block's first statement is one of the block. -/
theorem tpost_head {p : Program} {fc : FnCx} {Γ : Env} {L : List HandleId} {stm : Stmt} {ss : List Stmt}
    {r1 r : Option Env} {e : Signal} {s' : St} (h : TPost p fc Γ L [stm] r1 (.error e, s')) :
    TPost p fc Γ L (stm :: ss) r (.error e, s') := by
  have hk := ksub_head stm ss
  cases e with
  | next => obtain ⟨hd, Γ', hbl, ha⟩ := h; exact ⟨hd, Γ', hbl, ha.mono hk⟩
  | exit => obtain ⟨hd, Γ', hbl, ha⟩ := h; exact ⟨hd, Γ', hbl, ha.mono hk⟩
  | panic q => exact ⟨_, AtPP.mono hk h.choose_spec⟩
  | ret v => exact h.mono hk
  | fatal => trivial
  | fuel => trivial
  | stuck m => exact h.elim

/-- A completion of the rest of a block, after its first statement fell through. -/
theorem tpost_tail {p : Program} {fc : FnCx} {Γ Γ1 : Env} {L : List HandleId} {stm : Stmt} {ss : List Stmt}
    {r : Option Env} {s1 : St} {q : Except Signal Unit × St} (h1 : AtP p [stm] Γ L Γ1 s1)
    (h : TPost p fc Γ1 L ss r q) : TPost p fc Γ L (stm :: ss) r q := by
  have k1 := ksub_head stm ss
  have k2 := ksub_tail stm ss
  obtain ⟨q, s'⟩ := q
  cases q with
  | ok u => obtain ⟨Γ', hr, ha⟩ := h; exact ⟨Γ', hr, h1.trans ha k1 k2⟩
  | error e =>
      cases e with
      | next => obtain ⟨hd, Γ', hbl, ha⟩ := h; exact ⟨hd, Γ', hbl, h1.trans ha k1 k2⟩
      | exit => obtain ⟨hd, Γ', hbl, ha⟩ := h; exact ⟨hd, Γ', hbl, h1.trans ha k1 k2⟩
      | panic q => exact ⟨_, h1.transP h.choose_spec k1 k2⟩
      | ret v => exact RetP.trans h1 h k1 k2
      | fatal => trivial
      | fuel => trivial
      | stuck m => exact h.elim

section blocks
variable {cx : Ctx} {n : Nat}

theorem block1_nil {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {r : Option Env}
    (hs : TInvN cx.prog Γ s L) (hc : checkBlock fc Γ [] = .ok r) :
    TPost cx.prog fc Γ L [] r ((ExceptT.run (execBlock cx (n + 1) [])).run s) := by
  simp only [checkBlock, except_pure_eq_ok] at hc
  subst hc
  rw [execBlock]
  · exact ⟨Γ, rfl, AtP.refl hs⟩
  · exact Nat.succ_ne_zero _

/-- A block `s :: ss` that is not `move; return`. -/
theorem block1_cons {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {stm : Stmt} {ss : List Stmt}
    {r : Option Env} (ihS : StmtOK1 cx n) (ihB : BlockOK1 cx n) (hP : fc.prog = cx.prog)
    (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ)
    (hnm : ∀ dst src r rest, stm = .move dst src → ss = .ret (.var r) :: rest → False)
    (hc : checkBlock fc Γ (stm :: ss) = .ok r) :
    TPost cx.prog fc Γ L (stm :: ss) r ((ExceptT.run (execBlock cx (n + 1) (stm :: ss))).run s) := by
  rw [checkBlock] at hc
  rotate_left
  · exact hnm
  simp only [except_bind_eq_ok] at hc
  obtain ⟨r1, hr1, hrest⟩ := hc
  rw [execBlock]
  have hS := ihS fc Γ s L stm r1 hP hs hres hr1
  refine run_bind_cases (fun u s1 h1 => ?_) (fun e s1 h1 => ?_)
  · rw [h1] at hS
    obtain ⟨Γ1, rfl, ha⟩ := hS
    simp only at hrest
    have hB := ihB fc Γ1 s1 L ss r hP ha.1 (hres.ext ha.2.1 ha.1.nd) hrest
    exact tpost_tail ha hB
  · rw [h1] at hS
    exact tpost_head hS

end blocks

/-! ## Joins -/

theorem join_zip_wrel {K : Kills} : ∀ {Γ a b j : Env}, All2 (RV K) Γ a → All2 (RV K) Γ b →
    (a.zip b).mapM (fun ((x, va), (_, vb)) => match va.role with
      | .withOwner | .moveOwner =>
          if va.dead == vb.dead then pure (x, va)
          else fail s!"{x} is released or moved on one path only"
      | _ => pure (x, { va with dead := va.dead || vb.dead })) = .ok j →
    All2 WRel a j ∧ All2 WRel b j
  | _, _, _, j, .nil, .nil, h => by
      simp only [List.zip_nil_left, List.mapM_nil, except_pure_eq_ok] at h; subst h; exact ⟨.nil, .nil⟩
  | _, _, _, j, .cons (a := g) (b := pa) ra rsa, .cons (b := pb) rb rsb, h => by
      obtain ⟨x, va⟩ := pa
      obtain ⟨y, vb⟩ := pb
      simp only [List.zip_cons_cons, List.mapM_cons, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨q, hq, js, hjs, rfl⟩ := h
      obtain ⟨r1, r2⟩ := join_zip_wrel rsa rsb hjs
      obtain ⟨na, ta, roa, _⟩ := ra
      obtain ⟨nb, tb, rob, _⟩ := rb
      simp only at na ta roa nb tb rob
      have hxy : y = x := nb.trans na.symm
      subst hxy
      have hrr : vb.role = va.role := rob.trans roa.symm
      split at hq
      rotate_left 2
      · rename_i h1 h2
        simp only [except_pure_eq_ok] at hq
        subst hq
        refine ⟨.cons ⟨rfl, rfl, rfl, fun h => ?_, fun h => absurd h h1⟩ r1,
          .cons ⟨rfl, ta.trans tb.symm, hrr.symm, fun h => ?_, fun h => absurd (hrr ▸ h) h1⟩ r2⟩
        · simp only [Bool.or_eq_false_iff] at h; exact h.1
        · simp only [Bool.or_eq_false_iff] at h; exact h.2
      all_goals
        split at hq
        · rename_i hd
          simp only [except_pure_eq_ok] at hq
          subst hq
          have := beq_iff_eq.mp hd
          refine ⟨.cons ⟨rfl, rfl, rfl, fun h => h, fun _ => rfl⟩ r1,
            .cons ⟨rfl, ta.trans tb.symm, hrr.symm, fun h => by rw [← this]; exact h, fun _ => this⟩ r2⟩
        · simp at hq

theorem join_left_wrel {K K' : Kills} {Γ A : Env} {B r : Option Env} (h : join (some A) B = .ok r)
    (hA : All2 (RV K) Γ A) (hB : ∀ g, B = some g → All2 (RV K') Γ g) : ∃ Γj, r = some Γj ∧ All2 WRel A Γj := by
  cases B with
  | none => simp only [join, except_pure_eq_ok] at h; subst h; exact ⟨A, rfl, All2.refl'' WRel.refl A⟩
  | some B =>
      simp only [join, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨j, hj, rfl⟩ := h
      have hB' := hB B rfl
      obtain ⟨h1, _⟩ := join_zip_wrel (K := ⟨K.lc ++ K'.lc, K.lent ++ K'.lent, K.owners ++ K'.owners, K.plent ++ K'.plent⟩)
        (All2.imp' (fun r => RV.mono' r (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
          (fun _ h => List.mem_append_left _ h)) hA)
        (All2.imp' (fun r => RV.mono' r (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h)
          (fun _ h => List.mem_append_right _ h)) hB') hj
      exact ⟨j, rfl, h1⟩

theorem join_right_wrel {K K' : Kills} {Γ B : Env} {A r : Option Env} (h : join A (some B) = .ok r)
    (hA : ∀ g, A = some g → All2 (RV K) Γ g) (hB : All2 (RV K') Γ B) : ∃ Γj, r = some Γj ∧ All2 WRel B Γj := by
  cases A with
  | none => simp only [join, except_pure_eq_ok] at h; subst h; exact ⟨B, rfl, All2.refl'' WRel.refl B⟩
  | some A =>
      simp only [join, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨j, hj, rfl⟩ := h
      have hA' := hA A rfl
      obtain ⟨_, h2⟩ := join_zip_wrel (K := ⟨K.lc ++ K'.lc, K.lent ++ K'.lent, K.owners ++ K'.owners, K.plent ++ K'.plent⟩)
        (All2.imp' (fun r => RV.mono' r (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
          (fun _ h => List.mem_append_left _ h)) hA')
        (All2.imp' (fun r => RV.mono' r (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h)
          (fun _ h => List.mem_append_right _ h)) hB) hj
      exact ⟨j, rfl, h2⟩

/-- An abrupt completion does not depend on what `Check` said about falling through. -/
theorem tpost_err_any {p : Program} {fc : FnCx} {Γ : Env} {L : List HandleId} {b : List Stmt}
    {r r' : Option Env} {e : Signal} {s' : St} (h : TPost p fc Γ L b r (.error e, s')) :
    TPost p fc Γ L b r' (.error e, s') := by
  cases e <;> exact h

/-- A fall-through point whose `Check` view is a weakening of one already reached. -/
theorem atP_weaken {p : Program} {b : List Stmt} {Γ Γ' Γj : Env} {L : List HandleId} {s : St}
    (h : AtP p b Γ L Γ' s) (hw : All2 WRel Γ' Γj) (hext : Ext (Kof b) Γ Γj) : AtP p b Γ L Γj s := by
  refine ⟨h.1.weaken hw, hext, fun x vi hx hΓ => ?_⟩
  obtain ⟨vi0, hl0, w⟩ := hw.wrel_lookup hx
  obtain ⟨_, _, hro, _, _⟩ := w
  simp only at hro
  rw [hro]; exact h.2.2 x vi0 hl0 hΓ

end Core
