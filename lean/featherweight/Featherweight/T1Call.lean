/-
Featherweight Brava — T1 and T2 for calls: a call of a checked function, from its caller's frame.

`callFn` binds the parameters in a fresh frame, checks `require`, runs the body, checks the result
and `ensure`, reads the final values of the `mutable` parameters and restores the caller's frame.
Each phase keeps the statement invariant `TInvN` (or, for `require`/`ensure`, the expression
invariant `EInv1`), so the call is never stuck, and the owner table comes back as the caller left
it, grown by the returned handle only.
-/
import Featherweight.T1Cases4
import Featherweight.T1Loan

namespace Core

open Core.Proof

/-! ## Small facts -/

theorem old_ne_result (x : String) : x ++ "'old" ≠ "result" := by
  intro h
  have := congrArg (fun s => s.toList.getLast?) h
  simp at this

theorem CPost1_env {p : Program} {fn : Fn} {vs : List Val} {s0 : St} {r : Except Signal (Option Val × List Val)}
    {s' : St} (e : List (String × Binding)) (h : CPost1N p fn vs s0 (r, s')) :
    CPost1N p fn vs s0 (r, { s' with env := e }) := by
  cases r with
  | ok rf => obtain ⟨res, finals⟩ := rf; exact h
  | error e => exact h

theorem CPost1_frame {p : Program} {fn : Fn} {vs : List Val} {s0 : St} {r : Except Signal (Option Val × List Val)}
    {s' : St} (e : List (String × Binding)) (k : Nat) (h : CPost1N p fn vs s0 (r, s')) :
    CPost1N p fn vs s0 (r, { s' with env := e, stack := k }) := by
  cases r with
  | ok rf => obtain ⟨res, finals⟩ := rf; exact h
  | error e => exact h

/-- **The panic path of `unwindMut`** (#811 step 1d): from a panicking state whose lent units are
fit for their release step, the unwind releases exactly their handles (`RelPost`) and re-raises a
panic; a fatal step or exhausted fuel is the only other end. -/
theorem lentUnwind_ok1 {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {α : Type}
    (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx call)) (ps : List (Param × Val))
    (p : Panic) (s0 : St) (hU : ∀ u ∈ lentUnitsOf cx.prog s0.env ps, UnitOK cx.prog u)
    (hnd : ((lentUnitsOf cx.prog s0.env ps).flatMap RelUnit.handles).Nodup)
    (hl : ∀ i ∈ (lentUnitsOf cx.prog s0.env ps).flatMap RelUnit.handles, i ∈ s0.live) (ho : OwnInv s0) :
    Hoare (· = s0) (do
        let us ← lentUnits cx.prog ps
        throw (.panic (← releaseUnwind (relStepOf cx call) p us)) : M α) (fun _ _ => False)
      (fun e s => (e = .fatal ∨ e = .fuel) ∨
        (∃ q, e = .panic q) ∧ RelPost ((lentUnitsOf cx.prog s0.env ps).flatMap RelUnit.handles) s0 s) := by
  unfold lentUnits
  rw [bind_assoc]
  refine Hoare.bind' Hoare.get' fun st => ?_
  rw [pure_bind]
  refine Hoare.intro fun s1 ⟨h1, h2⟩ => ?_
  subst h1; subst h2
  refine Hoare.bind' (Hoare.conseq (releaseUnwind_liveG ihR hU hnd hl ho) (fun _ h => h) (fun _ _ h => h)
    (fun _ _ h => .inl h)) fun q => Hoare.throw' fun s h => .inr ⟨⟨q, rfl⟩, h⟩

/-! ## `require` and `ensure` -/

section checks
variable {cx : Ctx} {m : Nat}

/-- A loop of Boolean checks (`require`, `ensure`) in a frame where the expression invariant holds:
the frame and the owner table unchanged, a failed check a catalogue panic. -/
theorem checks_ok1 (msg : String) (ihE : ExprOK1 cx m) {fc : FnCx} {Γd : Env} (hP : fc.prog = cx.prog) :
    ∀ (cs : List Expr) (s : St), EInv1 cx.prog Γd s → (∀ c ∈ cs, check fc Γd false c .boolean = .ok ()) →
      Post (fun _ s' => s'.env = s.env ∧ s'.live.Perm s.live ∧ OwnInv s')
        (fun e s' => ESig e ∧ (∀ q, e = .panic q → s'.live.Perm s.live) ∧ s'.env = s.env ∧ OwnInv s')
        ((ExceptT.run (forIn cs PUnit.unit fun c _ => do
            match ← evalExpr cx m c with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck msg; pure (ForInStep.yield PUnit.unit))).run s)
  | [], s, hs, _ => ⟨rfl, List.Perm.refl _, hs.own⟩
  | c :: rest, s, hs, hck => by
      rw [List.forIn_cons, bind_assoc]
      have hE := expr_hoare ihE hP hs (.inr (hck c (.head _))) s rfl
      refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
      rotate_left
      · rw [h1] at hE
        obtain ⟨hE, he, ho⟩ := hE
        exact ⟨hE.1, hE.2, he, ho⟩
      rw [h1] at hE
      obtain ⟨hE, he, ho, _⟩ := hE
      have hs1 := hs.step he hE.2.2.2 ho
      obtain ⟨bv, rfl⟩ := hE.1.bool_inv
      cases bv
      · exact ⟨trivial, fun _ _ => hE.2.2.2, he, ho⟩
      · dsimp only
        rw [pure_bind]
        have := checks_ok1 msg ihE hP rest s1 hs1 (fun i hi => hck i (.tail _ hi))
        exact post_mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.trans he, h2.trans hE.2.2.2, h3⟩)
          (fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, fun q hq => (h2 q hq).trans hE.2.2.2, h3.trans he, h4⟩) this

end checks

/-- The final values of the `mutable` parameters: each live, of its parameter's type. -/
theorem finals_ok1 {p : Program} (s : St) : ∀ (L : List Param),
    (∀ q ∈ L, ∃ b v, s.env.lookup q.name = some b ∧ b.val = some v ∧ (WT p q.ty v ∧ (q.lent = true → Conformed q.ty v))) →
    Hoare (· = s) (L.mapM (readVar ·.name)) (fun ws s' => s' = s ∧
      All2 (fun (q : Param) w => WT p q.ty w ∧ (q.lent = true → Conformed q.ty w)) L ws)
      (fun _ _ => False)
  | [], _ => Hoare.pure' fun _ h => ⟨h, .nil⟩
  | q :: L, h => by
      simp only [List.mapM_cons]
      obtain ⟨b, v, hb, hv, hw⟩ := h q (.head _)
      refine Hoare.bind' (readVar_live hb hv) fun w => Hoare.intro fun s1 ⟨e1, ew⟩ => ?_
      subst e1; subst ew
      refine Hoare.bind' (finals_ok1 s1 L fun q' hq' => h q' (.tail _ hq')) fun ws => ?_
      exact Hoare.pure' fun s2 ⟨e2, hall⟩ => ⟨e2, .cons hw hall⟩

/-! ## Binding the parameters -/

/-- `conform` keeps a handle as it is. -/
theorem conf_handle {p : Program} {t : Ty} {v : Val} (s0 : St) (hw : WT p t v) :
    Hoare (· = s0) (conform t v) (fun w s => s = s0 ∧ ConfPost p t v w ∧ ∀ i, w = .handle i → w = v)
      (fun e s => s = s0 ∧ e = .panic (.runtime .rangeOverflow)) := by
  by_cases ht : ∃ nm, t = .handle nm
  · obtain ⟨nm, rfl⟩ := ht
    cases hw with
    | handle => rw [conform]; exact Hoare.pure' fun _ h => ⟨h, ⟨.handle, SameLen.refl _, fun _ => rfl⟩, fun _ _ => rfl⟩
  · exact Hoare.post (conform_ok s0 hw) fun w s ⟨e, hc⟩ => ⟨e, hc, fun i hi => by
      subst hi; cases hc.1; exact absurd ⟨_, rfl⟩ ht⟩

theorem posOk_free {t : Ty} (h : t.positionOk = true) (hl : t.positionList? = none) : t.hasPosition = false := by
  unfold Ty.positionOk at h
  split at h
  · simp [Ty.positionList?] at hl
  · simp [Ty.positionList?] at hl
  · simpa using h

theorem posIn_valTy {env : List (String × Binding)} {t : Ty} {l : String} {v : Val} {ls ws : List Val}
    {b : Binding} (hl : t.positionList? = some l) (hp : PosIn t v ls) (hb : env.lookup l = some b)
    (hbv : b.val = some (.list ws)) (hlen : ws.length = ls.length) : ValTy env t v := by
  rcases positionList_cases hl with rfl | rfl
  · obtain ⟨m, rfl, h1, h2⟩ := hp
    exact .pos hb hbv h1 (by rw [hlen]; exact h2)
  · rcases hp with rfl | ⟨m, rfl, h1, h2⟩
    · exact .none _
    · exact .some (.pos hb hbv h1 (by rw [hlen]; exact h2))

/-- The arguments of a call, by parameter name. -/
def argMap (ps : List Param) (vs : List Val) : List (String × Val) := (ps.zip vs).map fun qv => (qv.1.name, qv.2)

/-- What the bound parameters say of the lists they were given. -/
def ListsKept (A : List (String × Val)) (Γ : Env) (env : List (String × Binding)) : Prop :=
  ∀ l ls, A.lookup l = some (.list ls) → (Γ.lookup l).isSome →
    ∃ b ws, env.lookup l = some b ∧ b.val = some (.list ws) ∧ ws.length = ls.length

theorem roleOfL_ne_borrower (q : Param) : ∀ src, roleOfL q ≠ .borrower src := by
  intro src h; unfold roleOfL at h; split at h
  · cases h
  · exact roleOf_ne_borrower q src h

theorem roleOfL_plain {q : Param} (h : roleOfL q = .plain) : q.ty.hasHandle = false := by
  unfold roleOfL roleOf at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hh; simpa using hh

/-- The outer handles of a parameter view: a parameter that is not lent, and its entry value, hold
handles of `L`; a lent one is an owner, its entry value dead. -/
theorem pushQL_out {Γ0 : Env} {env : List (String × Binding)} {L : List HandleId} {q : Param} {w : Val}
    (hne : q.name ++ "'old" ≠ q.name)
    (hout0 : ∀ y wv c v, Γ0.lookup y = some wv → wv.role ≠ .withOwner → (∀ src, wv.role ≠ .borrower src) →
      (wv.dead = false ∨ wv.role ≠ .readOnly) → env.lookup y = some c → c.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hw : q.lent = false → ∀ i ∈ w.handles, i ∈ L) :
    ∀ y wv c v, (pushQL Γ0 q).lookup y = some wv → wv.role ≠ .withOwner → (∀ src, wv.role ≠ .borrower src) →
      (wv.dead = false ∨ wv.role ≠ .readOnly) →
      ((q.name ++ "'old", (⟨none, some w⟩ : Binding)) :: (q.name, (⟨some q.ty, some w⟩ : Binding)) :: env).lookup y
        = some c → c.val = some v → ∀ i ∈ v.handles, i ∈ L := by
  intro y wv c v hl hr hb hd hc hv
  unfold pushQL at hl
  by_cases h1 : y = q.name ++ "'old"
  · subst h1
    simp only [List.lookup_cons_self, Option.some.injEq] at hl hc
    subst hl; subst hc
    simp only [Option.some.injEq] at hv; subst hv
    cases hlq : q.lent
    · exact hw hlq
    · simp [hlq] at hd
  by_cases h2 : y = q.name
  · subst h2
    rw [lookup_cons_ne h1, List.lookup_cons_self, Option.some.injEq] at hl
    rw [lookup_cons_ne h1, List.lookup_cons_self, Option.some.injEq] at hc
    subst hl; subst hc
    simp only [Option.some.injEq] at hv; subst hv
    cases hlq : q.lent
    · exact hw hlq
    · exact absurd (by simp [roleOfL, hlq]) hr
  · rw [lookup_cons_ne h1, lookup_cons_ne h2] at hl hc
    exact hout0 y wv c v hl hr hb hd hc hv

/-- **The lent units of an unbound frame release `lentH`** (#811 step 1e): a panic while binding
the first parameter releases exactly the lent arguments. -/
theorem lentUnitsOf_unbound (p : Program) (env : List (String × Binding)) :
    ∀ ps : List (Param × Val), (∀ x ∈ ps, env.lookup x.1.name = none) →
      (lentUnitsOf p env ps).flatMap RelUnit.handles = lentH (ps.map Prod.fst) (ps.map Prod.snd)
  | [], _ => by simp [lentUnitsOf, lentH]
  | (q, v) :: qs, h => by
      have ih := lentUnitsOf_unbound p env qs fun x hx => h x (.tail _ hx)
      have hq : env.lookup q.name = none := h (q, v) (.head _)
      unfold lentUnitsOf
      rw [List.flatMap_append, ih]
      simp only [List.map_cons, lentH]
      congr 1
      unfold Param.lent
      cases (q.isMutable && q.ty.hasHandle)
      · simp
      · simp only [if_true, hq]; exact relUnits_handles p v

/-- A pair of a zip of related lists is related. -/
theorem all2_of_mem_zip {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, All2 R as bs → ∀ a b, (a, b) ∈ as.zip bs → R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h1 h2, a, b, h => by
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact h1
      · exact all2_of_mem_zip h2 a b h

/-- The unwind units of a frame's lent parameters are well formed (#811): a lent parameter's type
has its records released by their own `release` (`checkFnAny`), and its current value (or, not bound
yet, its argument) is of that type and conformed. -/
theorem lentUnitsOf_ok {p : Program} (env : List (String × Binding)) :
    ∀ (ps : List (Param × Val)),
    (∀ qv ∈ ps, qv.1.isMutable = true → qv.1.ty.hasHandle = true → relTyOk p qv.1.ty = true) →
    (∀ qv ∈ ps, qv.1.lent = true → WT p qv.1.ty qv.2 ∧ Conformed qv.1.ty qv.2) →
    (∀ qv ∈ ps, qv.1.lent = true → ∀ b w, env.lookup qv.1.name = some b → b.val = some w →
      WT p qv.1.ty w ∧ Conformed qv.1.ty w) →
    ∀ u ∈ lentUnitsOf p env ps, UnitOK p u
  | [], _, _, _, u, hu => by simp [lentUnitsOf] at hu
  | (q, v) :: qs, hR, hA, hE, u, hu => by
      simp only [lentUnitsOf, List.mem_append] at hu
      rcases hu with hu | hu
      · split at hu
        · rename_i hl
          have hl' : q.lent = true := hl
          have hm : q.isMutable = true := by unfold Param.lent at hl'; simp at hl'; exact hl'.1
          have hh : q.ty.hasHandle = true := by unfold Param.lent at hl'; simp at hl'; exact hl'.2
          have hr := hR (q, v) (List.mem_cons_self ..) hm hh
          split at hu
          · rename_i b w hb
            obtain ⟨hw, hc⟩ := hE (q, v) (List.mem_cons_self ..) hl' _ w hb rfl
            exact relUnits_ok w hr hw (fun _ => hc) u hu
          · simp at hu
          · obtain ⟨hw, hc⟩ := hA (q, v) (List.mem_cons_self ..) hl'
            exact relUnits_ok v hr hw (fun _ => hc) u hu
        · simp at hu
      · exact lentUnitsOf_ok env qs (fun qv h => hR qv (List.mem_cons_of_mem _ h))
          (fun qv h => hA qv (List.mem_cons_of_mem _ h)) (fun qv h => hE qv (List.mem_cons_of_mem _ h)) u hu

/-- **Binding the parameters keeps the invariant**: each argument is range-checked and its
positions checked against its list; a `RangeOverflow` is the only failure. A lent parameter owns
the lent handles for the call (`TInvB.pushLent`), so the frame's outside set shrinks from
`lentH ps vs ++ L` to `L`. -/
theorem bp1 {p : Program} {L : List HandleId} (A : List (String × Val)) :
    ∀ (ps : List Param) (vs : List Val) (Γ0 ΓF : Env) (s0 : St),
    ps.length = vs.length → All2 (fun (q : Param) v => WT p q.ty v) ps vs →
    TInvN p Γ0 s0 (lentH ps vs ++ L) → (pnames ps ++ Γ0.map Prod.fst).Nodup → ParamsΓL ps Γ0 ΓF →
    (∀ y vl, Γ0.lookup y = some vl → ∀ src, vl.role ≠ .borrower src) →
    (∀ y w c v, Γ0.lookup y = some w → w.role ≠ .withOwner → (∀ src, w.role ≠ .borrower src) →
      (w.dead = false ∨ w.role ≠ .readOnly) → s0.env.lookup y = some c → c.val = some v →
      ∀ i ∈ v.handles, i ∈ L) →
    (∀ q ∈ ps, q.name ≠ "result") →
    (∀ q v, (q, v) ∈ ps.zip vs → q.lent = false → ∀ i ∈ v.handles, i ∈ L) →
    (∀ q v, (q, v) ∈ ps.zip vs → A.lookup q.name = some v) →
    (∀ q ∈ ps, A.lookup (q.name ++ "'old") = none) →
    (∀ q v l, (q, v) ∈ ps.zip vs → q.ty.positionList? = some l →
      ∃ ls, A.lookup l = some (.list ls) ∧ PosIn q.ty v ls) →
    ListsKept A Γ0 s0.env →
    (∀ q ∈ ps, q.isMutable = true → q.ty.hasHandle = true → relTyOk p q.ty = true) →
    (∀ q v, (q, v) ∈ ps.zip vs → q.lent = true → Conformed q.ty v) →
    Hoare (· = s0) (forIn (ps.zip vs) PUnit.unit bpBody)
      (fun _ s => TInvN p ΓF s L ∧ s.live = s0.live ∧ ListsKept A ΓF s.env)
      (fun e s => e = .panic (.runtime .rangeOverflow) ∧ s.live = s0.live ∧
        (lentUnitsOf p s.env (ps.zip vs)).flatMap RelUnit.handles = lentH ps vs ∧
        (∀ y, y ∉ pnames ps → s.env.lookup y = s0.env.lookup y) ∧
        (∀ u ∈ lentUnitsOf p s.env (ps.zip vs), UnitOK p u) ∧ OwnInv s)
  | [], vs, Γ0, ΓF, s0, hl, _, hT, _, hP, _, _, _, _, _, _, _, hK, _, _ => by
      cases vs with
      | cons _ _ => simp at hl
      | nil =>
          simp only [ParamsΓL] at hP
          subst hP
          simp only [List.zip_nil_left, List.forIn_nil]
          simp only [lentH, List.nil_append] at hT
          exact Hoare.pure' fun s h => by subst h; exact ⟨hT, rfl, hK⟩
  | q :: qs, vs, Γ0, ΓF, s0, hl, hwt, hT, hnd, hP, hnb, hout0, hres, hlv, hcur, hold, hpos, hK, hRq, hcA => by
      cases vs with
      | nil => simp at hl
      | cons v vs =>
      have hwtA := hwt
      obtain _ | ⟨hwq, hwt'⟩ := hwt
      -- a panic while binding `q`: nothing of `q :: qs` is bound, the unwind releases `lentH` (#811)
      have hU0 : (lentUnitsOf p s0.env ((q :: qs).zip (v :: vs))).flatMap RelUnit.handles =
          lentH (q :: qs) (v :: vs) := by
        have hdis := (List.nodup_append.mp hnd).2.2
        rw [lentUnitsOf_unbound p s0.env _ fun x hx => hT.envNone (lookup_none_of_nodup fun hm =>
            hdis x.1.name (by
              simp only [pnames, List.mem_flatMap]
              exact ⟨x.1, (List.of_mem_zip hx).1, by simp⟩) x.1.name hm rfl),
          List.map_fst_zip (Nat.le_of_eq hl), List.map_snd_zip (Nat.le_of_eq hl.symm)]
      have hUU0 : ∀ u ∈ lentUnitsOf p s0.env ((q :: qs).zip (v :: vs)), UnitOK p u := by
        have hdis := (List.nodup_append.mp hnd).2.2
        refine lentUnitsOf_ok s0.env _ (fun qv hqv => hRq qv.1 (List.of_mem_zip hqv).1)
          (fun qv hqv hlq => ⟨all2_of_mem_zip hwtA qv.1 qv.2 hqv, hcA qv.1 qv.2 hqv hlq⟩)
          (fun qv hqv _ b w hb _ => ?_)
        rw [hT.envNone (lookup_none_of_nodup fun hm => hdis qv.1.name (by
            simp only [pnames, List.mem_flatMap]
            exact ⟨qv.1, (List.of_mem_zip hqv).1, by simp⟩) qv.1.name hm rfl)] at hb
        cases hb
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨⟨hok, hpl⟩, hmut, hP'⟩ := hP
      -- freshness
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
      obtain ⟨⟨hne, hq1, hqΓ⟩, ⟨hqo1, hqoΓ⟩, hnd'⟩ := hnd
      have hq : Γ0.lookup q.name = none := lookup_none_of_nodup hqΓ
      have hqo : Γ0.lookup (q.name ++ "'old") = none := lookup_none_of_nodup hqoΓ
      have hnd2 : (pnames qs ++ (pushQL Γ0 q).map Prod.fst).Nodup := by
        simp only [pnames, pushQL, List.map_cons]
        rw [List.perm_middle.nodup_iff, List.nodup_cons, List.perm_middle.nodup_iff, List.nodup_cons]
        refine ⟨?_, ?_, hnd'⟩
        · simp only [List.mem_cons, List.mem_append, not_or]
          exact ⟨hqo1, fun h => hne h.symm, hqoΓ⟩
        · simp only [List.mem_append, not_or]; exact ⟨hq1, hqΓ⟩
      have hqe := hT.envNone hq
      have hqoe := hT.envNone hqo
      have hzv : (q, v) ∈ (q :: qs).zip (v :: vs) := by simp
      -- the incoming value, valid for its positions
      have hvt : ValTy s0.env q.ty v := by
        cases hlq : q.ty.positionList? with
        | none => exact .free (posOk_free hok hlq)
        | some l =>
            obtain ⟨ls, hAl, hpin⟩ := hpos q v l hzv hlq
            obtain ⟨vl, el, hvl, _⟩ := hpl l hlq
            obtain ⟨b, ws, hb, hbv, hlen⟩ := hK l ls hAl (by rw [hvl]; rfl)
            exact posIn_valTy hlq hpin hb hbv hlen
      rw [List.zip_cons_cons, List.forIn_cons]
      refine Hoare.bind' (R := fun r s1 => r = .yield PUnit.unit ∧ TInvN p (pushQL Γ0 q) s1 (lentH qs vs ++ L) ∧
        s1.live = s0.live ∧ ListsKept A (pushQL Γ0 q) s1.env ∧
        (∀ y w c v, (pushQL Γ0 q).lookup y = some w → w.role ≠ .withOwner → (∀ src, w.role ≠ .borrower src) →
          (w.dead = false ∨ w.role ≠ .readOnly) → s1.env.lookup y = some c → c.val = some v →
          ∀ i ∈ v.handles, i ∈ L) ∧
        ∃ w : Val, s1.env = (q.name ++ "'old", ⟨none, some w⟩) :: (q.name, ⟨some q.ty, some w⟩) :: s0.env ∧
          w.handles = v.handles ∧ WT p q.ty w ∧ Conformed q.ty w) ?_ fun r => ?_
      · simp only [bpBody]
        refine Hoare.bind' (Hoare.conseq
          (Q' := fun w s => s = s0 ∧ ConfPost p q.ty v w ∧ w.handles = v.handles ∧ Conformed q.ty w)
          (Hoare.and (Hoare.and (conform_ok s0 hwq) (conform_handles s0 hwq)) (conform_idem s0 hwq))
          (fun _ h => h)
          (fun _ _ ⟨⟨⟨e, hc⟩, ⟨_, hh⟩⟩, ⟨_, hcf⟩⟩ => ⟨e, hc, hh, hcf⟩)
          (fun _ _ ⟨⟨⟨e, h⟩, _⟩, _⟩ => ⟨h, by rw [e], by rw [e]; exact hU0, fun _ _ => by rw [e],
            by rw [e]; exact hUU0, by rw [e]; exact hT.ownInv⟩)) fun w => Hoare.intro fun s1 ⟨e1, hcw, hhw, hcfw⟩ => ?_
        subst e1
        have hvw : ValTy s1.env q.ty w := valTy_conf hok hcw hvt
        refine Hoare.bind' (checkPos_ok hvw).anyE fun _ => Hoare.intro fun s2 e2 => ?_
        subst e2
        refine Hoare.bind' (declare_fresh hqe).anyE fun _ => Hoare.intro fun s3 e3 => ?_
        subst e3
        refine Hoare.bind' (declare_fresh (by
            show ((q.name, _) :: s2.env).lookup (q.name ++ "'old") = none
            rw [lookup_cons_ne (fun h => hne h.symm)]; exact hqoe)).anyE fun _ => Hoare.intro fun s4 e4 => ?_
        subst e4
        refine Hoare.pure' fun s5 e5 => ?_
        subst e5
        have hmv : ∀ (e : List (String × Binding)) (x : String) (c : Binding), e.lookup x = none →
            ValTy e q.ty w → ValTy ((x, c) :: e) q.ty w := fun e x c hx hv =>
          ValTy.move hok (fun xs _ c' hc => by
            have : xs ≠ x := fun h => by subst h; rw [hx] at hc; cases hc
            rw [lookup_cons_ne this]; exact hc) hv
        have hwL : q.lent = false → ∀ i ∈ w.handles, i ∈ L := fun hlq i hi =>
          hlv q v hzv hlq i (by rw [← hhw]; exact hi)
        have hposOwn : ∀ (vi : VarInfo) (Γ1 : Env), (∀ xs, Γ0.lookup xs ≠ none → Γ1.lookup xs = Γ0.lookup xs) →
            ∀ xs vl, q.ty.positionList? = some xs → Γ1.lookup xs = some vl → vl.role ≠ .withOwner := by
          intro vi Γ1 hΓ1 xs vl hxs hxl
          obtain ⟨vl0, el, hvl, _, hro⟩ := hpl xs hxs
          rw [hΓ1 xs (by rw [hvl]; simp), hvl] at hxl
          cases hxl; exact hro
        have hshift1 : ∀ (vi : VarInfo) xs, Γ0.lookup xs ≠ none → ((q.name, vi) :: Γ0).lookup xs = Γ0.lookup xs :=
          fun vi xs hx => lookup_cons_ne (fun h => by subst h; exact hx hq)
        have hshift2 : ∀ (vi vo : VarInfo) xs, Γ0.lookup xs ≠ none →
            ((q.name ++ "'old", vo) :: (q.name, vi) :: Γ0).lookup xs = Γ0.lookup xs :=
          fun vi vo xs hx => by
            rw [lookup_cons_ne (fun h => by subst h; exact hx hqo)]; exact hshift1 vi xs hx
        have hposL : ∀ (Γ1 : Env), (∀ xs, Γ0.lookup xs ≠ none → Γ1.lookup xs = Γ0.lookup xs) →
            ∀ xs, q.ty.positionList? = some xs → ∃ vl el, Γ1.lookup xs = some vl ∧ vl.ty = .list el := by
          intro Γ1 hΓ1 xs hxs
          obtain ⟨vl, el, hvl, hel, _⟩ := hpl xs hxs
          exact ⟨vl, el, by rw [hΓ1 xs (by rw [hvl]; simp)]; exact hvl, hel⟩
        have hout' := pushQL_out (env := s2.env) (L := L) (q := q) (w := w) (fun h => hne h.symm) hout0 hwL
        have hK' : ListsKept A (pushQL Γ0 q)
            ((q.name ++ "'old", ⟨none, some w⟩) :: (q.name, ⟨some q.ty, some w⟩) :: s2.env) := by
          intro l ls hAl hΓl
          by_cases h1 : l = q.name ++ "'old"
          · subst h1; rw [hold q (.head _)] at hAl; cases hAl
          by_cases h2 : l = q.name
          · subst h2
            rw [hcur q v hzv] at hAl
            cases hAl
            obtain ⟨ws, hws, hlw⟩ := hcw.2.1 ls rfl
            refine ⟨⟨some q.ty, some w⟩, ws, ?_, by simp [hws], hlw⟩
            rw [lookup_cons_ne h1]; simp
          · have hΓl' : (Γ0.lookup l).isSome := by
              simp only [pushQL] at hΓl; rw [lookup_cons_ne h1, lookup_cons_ne h2] at hΓl; exact hΓl
            obtain ⟨b, ws, hb, hbv, hlen⟩ := hK l ls hAl hΓl'
            exact ⟨b, ws, by rw [lookup_cons_ne h1, lookup_cons_ne h2]; exact hb, hbv, hlen⟩
        cases hlq : q.lent
        · -- an ordinary parameter: the outside set is unchanged
          have hT0 : TInvN p Γ0 s2 (lentH qs vs ++ L) := by
            simpa only [lentH, hlq, Bool.false_eq_true, ↓reduceIte, List.nil_append] using hT
          have hro : roleOfL q = roleOf q := by simp [roleOfL, hlq]
          have hno1 : roleOf q ≠ .withOwner := fun h => by
            rw [← hro] at h; rw [roleOfL_owner h] at hlq; cases hlq
          have hT1 : TInvN p ((q.name, ⟨q.ty, roleOf q, false⟩) :: Γ0)
              { s2 with env := (q.name, ⟨some q.ty, some w⟩) :: s2.env } (lentH qs vs ++ L) := by
            refine hT0.push hq (hres q (.head _)) rfl
              ⟨fun _ v' h => by cases h; exact hcw.1, fun _ => rfl, fun _ v' h => by cases h; exact hmv _ _ _ hqe hvw,
                fun _ => rfl, fun _ => rfl, (fun h => absurd h hno1),
                fun h => absurd h hno1⟩
              ⟨hok, hposL _ (hshift1 _), (fun h => roleOfL_plain (by rw [hro]; exact h)), (fun h => absurd h hno1),
                hposOwn ⟨q.ty, roleOf q, false⟩ _ (hshift1 _)⟩
              ?_ (fun _ _ v' hv' i hi => ?_) hT0.ownInv (roleOf_ne_borrower q)
            · rw [ownedOf_push hq]
              simp only [ownerItem, hno1, ↓reduceIte, List.nil_append]
              exact hT0.own
            · simp only [Option.some.injEq] at hv'; subst hv'
              exact List.mem_append_right _ (hwL hlq i hi)
          have hT2 := hT1.push (x := q.name ++ "'old") (vi := ⟨q.ty, .readOnly, false⟩) (b := ⟨none, some w⟩)
            (s' := { s2 with env := (q.name ++ "'old", ⟨none, some w⟩) :: (q.name, ⟨some q.ty, some w⟩) :: s2.env })
            (by rw [lookup_cons_ne (fun h => hne h.symm)]; exact hqo) (old_ne_result _) rfl
            ⟨fun _ v' h => by cases h; exact hcw.1, fun _ => rfl, fun _ v' h => by
                cases h; exact hmv _ _ _ (by
                    show ((q.name, _) :: s2.env).lookup (q.name ++ "'old") = none
                    rw [lookup_cons_ne (fun h => hne h.symm)]; exact hqoe)
                  (hmv _ _ _ hqe hvw), (fun h => by cases h), fun _ => rfl, (fun h => by cases h), fun h => by cases h⟩
            ⟨hok, hposL _ (hshift2 _ _), (fun h => by cases h), (fun h => by cases h),
              hposOwn ⟨q.ty, .readOnly, false⟩ _ (hshift2 _ _)⟩
            (by
              rw [ownedOf_push (by rw [lookup_cons_ne (fun h => hne h.symm)]; exact hqo)]
              simp only [ownerItem, reduceCtorEq, ↓reduceIte, List.nil_append]
              exact hT1.own)
            (fun _ _ v' hv' i hi => by
              simp only [Option.some.injEq] at hv'; subst hv'
              exact List.mem_append_right _ (hwL hlq i hi))
            hT1.ownInv
          have hpe : pushQL Γ0 q = (q.name ++ "'old", ⟨q.ty, .readOnly, false⟩) ::
              (q.name, ⟨q.ty, roleOf q, false⟩) :: Γ0 := by simp [pushQL, hro, hlq]
          refine ⟨rfl, by rw [hpe]; exact hT2, rfl, hK', hout', w, rfl, hhw, hcw.1, hcfw⟩
        · -- a lent parameter: it owns the lent handles, which leave the outside set
          have hlq' := hlq
          simp only [Param.lent, Bool.and_eq_true] at hlq'
          obtain ⟨hmq, hhq⟩ := hlq'
          have hro : roleOfL q = .withOwner := by simp [roleOfL, hlq]
          have hpe : pushQL Γ0 q = (q.name ++ "'old", ⟨q.ty, .readOnly, true⟩) ::
              (q.name, ⟨q.ty, .withOwner, false⟩) :: Γ0 := by simp [pushQL, hro, hlq]
          have hTB := hT.toTInvB.pushLent (s' := { s2 with env := (q.name ++ "'old", ⟨none, some w⟩) ::
              (q.name, ⟨some q.ty, some w⟩) :: s2.env }) (L := lentH qs vs ++ L)
            hq hqo (fun h => hne h.symm) (hres q (.head _)) (old_ne_result _) rfl rfl
            (by simp only [lentH, hlq, ↓reduceIte, hhw, List.append_assoc]; exact List.Perm.refl _)
            hcw.1 (hmv _ _ _ hqe hvw) hcfw
            ⟨hok, hposL _ (hshift1 _), (fun h => by cases h), (fun _ => ⟨hhq, hmut hmq⟩),
              hposOwn ⟨q.ty, .withOwner, false⟩ _ (hshift1 _)⟩
            ⟨hok, hposL _ (hshift2 _ _), (fun h => by cases h), (fun h => by cases h),
              hposOwn ⟨q.ty, .readOnly, true⟩ _ (hshift2 _ _)⟩
            rfl
            (fun y wv c v' hy hr hb hd hc hv' i hi => List.mem_append_right _ (hout0 y wv c v' hy hr hb hd hc hv' i hi))
            (fun y wv src _ _ hy hr => absurd hr (hnb y wv hy src))
            hT.ownInv
          exact ⟨rfl, by rw [hpe]; exact ⟨hTB⟩, rfl, hK', hout', w, rfl, hhw, hcw.1, hcfw⟩
      · refine Hoare.intro fun s1 ⟨hr, hT1, hl1, hK1, hout1, w, hs1, hhw, hww, hcfw⟩ => ?_
        subst hr
        dsimp only
        have hnb1 : ∀ y vl, (pushQL Γ0 q).lookup y = some vl → ∀ src, vl.role ≠ .borrower src := by
          intro y vl hy src
          unfold pushQL at hy
          simp only [List.lookup_cons] at hy
          split at hy
          · cases hy; simp
          · split at hy
            · cases hy; exact roleOfL_ne_borrower q src
            · exact hnb y vl hy src
        have ih := bp1 A qs vs (pushQL Γ0 q) ΓF s1 hl hwt' hT1 hnd2 hP' hnb1 hout1
          (fun q' hq' => hres q' (.tail _ hq'))
          (fun q' v' h => hlv q' v' (by simp [h])) (fun q' v' h => hcur q' v' (by simp [h]))
          (fun q' hq' => hold q' (.tail _ hq')) (fun q' v' l h => hpos q' v' l (by simp [h])) hK1
          (fun q' hq' => hRq q' (.tail _ hq')) (fun q' v' h => hcA q' v' (by simp [h]))
        refine Hoare.conseq ih (fun _ h => h) (fun _ _ ⟨a, b, c⟩ => ⟨a, b.trans hl1, c⟩)
          (fun _ s ⟨a, b, hU, hE, hUU, hos⟩ => ⟨a, b.trans hl1, ?_, ?_, ?_, hos⟩)
        · -- the bound `q` releases its current value, which carries the lent handles (#811)
          have hq' : s.env.lookup q.name = some ⟨some q.ty, some w⟩ := by
            rw [hE q.name hq1, hs1, lookup_cons_ne hne]; simp
          simp only [lentUnitsOf, List.flatMap_append, hU, lentH, Param.lent, hq']
          congr 1
          by_cases hc : (q.isMutable && q.ty.hasHandle) = true <;> simp only [hc] <;> simp [relUnits_handles, hhw]
        · intro y hy
          have hy' : y ∉ pnames qs := fun h => hy (by
            simp only [pnames, List.flatMap_cons]; exact List.mem_append_right _ h)
          have h1 : y ≠ q.name := fun h => hy (by simp [pnames, h])
          have h2 : y ≠ q.name ++ "'old" := fun h => hy (by simp [pnames, h])
          rw [hE y hy', hs1, lookup_cons_ne h2, lookup_cons_ne h1]
        · -- the bound `q` releases its current value, of its type and conformed (#811)
          have hq' : s.env.lookup q.name = some ⟨some q.ty, some w⟩ := by
            rw [hE q.name hq1, hs1, lookup_cons_ne hne]; simp
          intro u hu
          simp only [lentUnitsOf, List.mem_append, hq'] at hu
          rcases hu with hu | hu
          · split at hu
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              exact relUnits_ok w (hRq q (.head _) hc.1 hc.2) hww (fun _ => hcfw) u hu
            · simp at hu
          · exact hUU u hu

/-- **The loan-aware inner postcondition** (#811): the inside of a call whose frame started at
`L`, the caller's live set less the lent handles (`lentH ++ L ~ s.live`, `bp1`). On a normal end the
owner table is `L` grown by the returned handle and the handles of the final values; a panic's
release of the lent handles is `callFn`'s unwind (`lentUnwind_ok1`), so its error case states the
owner table as the unwind finds it: the lent units of the panic environment and `L`. -/
def CPost1I (p : Program) (fn : Fn) (vs : List Val) (L : List HandleId) :
    Except Signal (Option Val × List Val) × St → Prop
  | (.ok (res, finals), s') =>
      (match fn.result, res with
        | some t, some v => WT p t v
        | none, none => True
        | _, _ => False) ∧
      (∀ v, res = some v → fn.params.any (·.isMutable) = false → ResPos fn vs v) ∧
      All2 (fun (q : Param) w => WT p q.ty w ∧ (q.lent = true → Conformed q.ty w)) (fn.params.filter (·.isMutable)) finals ∧
      (∀ t v, fn.result = some t → res = some v → Conformed t v) ∧
      s'.live.Perm (handleOf res ++ finals.flatMap Val.handles ++ L)
  | (.error e, s') => ESig e ∧ (∀ q, e = .panic q →
      s'.live.Perm ((lentUnitsOf p s'.env (fn.params.zip vs)).flatMap RelUnit.handles ++ L))

/-- `CPost1I` gives `CPost1`'s owner table on a normal end. -/
theorem CPost1I.live_ok {p : Program} {fn : Fn} {vs : List Val} {L : List HandleId} {s0 s' : St}
    {res : Option Val} {finals : List Val}
    (hL : (lentH fn.params vs ++ L).Perm s0.live) (h : CPost1I p fn vs L (.ok (res, finals), s')) :
    (lentH fn.params vs ++ s'.live).Perm (handleOf res ++ finals.flatMap Val.handles ++ s0.live) := by
  refine ((h.2.2.2.2.append_left _).trans ?_)
  refine (List.perm_append_comm_assoc _ _ _).trans ?_
  simpa only [List.append_assoc] using List.Perm.append_left (handleOf res ++ finals.flatMap Val.handles) hL

/-- The handles a state holds in the lent parameters `ps` (#811). -/
def lentOwned (env : List (String × Binding)) (ps : List Param) : List HandleId :=
  ps.flatMap fun q => if q.lent then
    (match env.lookup q.name with
      | some ⟨_, some v⟩ => v.handles
      | _ => [])
  else []

/-- No lent parameter, no lent handles. -/
theorem lentOwned_nil_of {env : List (String × Binding)} {ps : List Param} (h : ∀ q ∈ ps, q.lent = false) :
    lentOwned env ps = [] := by
  unfold lentOwned
  exact List.flatMap_eq_nil_iff.mpr fun q hq => by simp [h q hq]

/-- The lent parameters are `mutable`: keeping the `mutable` ones keeps `lentOwned`. -/
theorem lentOwned_filter (env : List (String × Binding)) :
    ∀ ps : List Param, lentOwned env (ps.filter (·.isMutable)) = lentOwned env ps
  | [] => rfl
  | q :: qs => by
      have ih := lentOwned_filter env qs
      cases hm : q.isMutable
      · have hl : q.lent = false := by unfold Param.lent; simp [hm]
        rw [List.filter_cons_of_neg (by simp [hm]), ih]
        unfold lentOwned
        rw [List.flatMap_cons]
        simp [hl]
      · rw [List.filter_cons_of_pos (by simp [hm])]
        unfold lentOwned at ih ⊢
        rw [List.flatMap_cons, List.flatMap_cons, ih]

/-- A binding pushed under another name keeps `lentOwned`. -/
theorem lentOwned_cons_ne {x : String} {b : Binding} {env : List (String × Binding)} :
    ∀ {ps : List Param}, (∀ q ∈ ps, q.name ≠ x) → lentOwned ((x, b) :: env) ps = lentOwned env ps
  | [], _ => rfl
  | q :: qs, h => by
      have ih := lentOwned_cons_ne (b := b) (env := env) fun q' hq' => h q' (.tail _ hq')
      unfold lentOwned at ih ⊢
      rw [List.flatMap_cons, List.flatMap_cons, ih, lookup_cons_ne (h q (.head _))]

/-- Bindings pushed in front under other names keep `lentOwned`. -/
theorem lentOwned_append_of {pre env : List (String × Binding)} :
    ∀ {ps : List Param}, (∀ q ∈ ps, q.name ∉ pre.map Prod.fst) → lentOwned (pre ++ env) ps = lentOwned env ps
  | [], _ => rfl
  | q :: qs, h => by
      have ih := lentOwned_append_of (pre := pre) (env := env) fun q' hq' => h q' (.tail _ hq')
      unfold lentOwned at ih ⊢
      rw [List.flatMap_cons, List.flatMap_cons, ih, lookup_append_of_not_mem (h q (.head _))]

/-- **The lent units of a frame whose `mutable` parameters are bound release `lentOwned`** (#811
step 1e): the handles of `lentUnitsOf` are those the lent parameters hold (`relUnits_handles`). -/
theorem lentUnitsOf_boundM (p : Program) (env : List (String × Binding)) :
    ∀ ps : List (Param × Val), (∀ x ∈ ps, x.1.isMutable = true → (env.lookup x.1.name).isSome) →
      (lentUnitsOf p env ps).flatMap RelUnit.handles = lentOwned env (ps.map Prod.fst)
  | [], _ => by simp [lentUnitsOf, lentOwned]
  | (q, v) :: qs, h => by
      have ih := lentUnitsOf_boundM p env qs fun x hx => h x (.tail _ hx)
      unfold lentUnitsOf
      rw [List.flatMap_append, ih]
      unfold lentOwned
      simp only [List.map_cons, List.flatMap_cons]
      congr 1
      unfold Param.lent
      cases hl : (q.isMutable && q.ty.hasHandle)
      · simp
      · have hq := h (q, v) (.head _) ((Bool.and_eq_true _ _).mp hl).1
        simp only [if_true]
        match he : env.lookup q.name with
        | some ⟨_, some w⟩ => exact relUnits_handles p w
        | some ⟨_, none⟩ => rfl
        | none => simp [he] at hq

/-- The final values read are the handles the lent parameters hold. -/
theorem finals_lent {p : Program} (s : St) : ∀ (L : List Param),
    (∀ q ∈ L, q.isMutable = true ∧ ∃ b v, s.env.lookup q.name = some b ∧ b.val = some v ∧ WT p q.ty v) →
    Hoare (· = s) (L.mapM (readVar ·.name)) (fun ws s' => s' = s ∧ ws.flatMap Val.handles = lentOwned s.env L)
      (fun _ _ => False)
  | [], _ => Hoare.pure' fun _ h => ⟨h, by simp [lentOwned]⟩
  | q :: L, h => by
      simp only [List.mapM_cons]
      obtain ⟨hm, b, v, hb, hv, hw⟩ := h q (.head _)
      refine Hoare.bind' (readVar_live hb hv) fun w => Hoare.intro fun s1 ⟨e1, ew⟩ => ?_
      subst e1; subst ew
      refine Hoare.bind' (finals_lent s1 L fun q' hq' => h q' (.tail _ hq')) fun ws => ?_
      refine Hoare.pure' fun s2 ⟨e2, hws⟩ => ⟨e2, ?_⟩
      rw [List.flatMap_cons, hws]
      unfold lentOwned
      rw [List.flatMap_cons]
      congr 1
      obtain ⟨bt, bv⟩ := b
      simp only at hv
      subst hv
      rw [hb]
      unfold Param.lent
      rw [hm, Bool.true_and]
      cases hh : q.ty.hasHandle
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact WT.handles_nil hw hh
      · simp

/-- A frame without lent parameters has no lent units. -/
theorem lentUnitsOf_nil (p : Program) (env : List (String × Binding)) :
    ∀ ps : List (Param × Val), (∀ x ∈ ps, x.1.isMutable = true → x.1.ty.hasHandle = false) →
      lentUnitsOf p env ps = []
  | [], _ => rfl
  | (q, v) :: qs, h => by
      have ih := lentUnitsOf_nil p env qs fun x hx => h x (.tail _ hx)
      unfold lentUnitsOf
      rw [ih]
      cases hm : q.isMutable
      · simp
      · simp [h (q, v) (.head _) hm]

/-- **The loan-aware inner postcondition, with the unwind's premises** (#811 step 3b): `CPost1I`, and
on a panic the lent units of the panic state fit for their release step in a consistent owner
table, what `callFn_wrap1` asks of the inside of a call for `unwindMut`. -/
abbrev CPost1IL (p : Program) (fn : Fn) (vs : List Val) (L : List HandleId)
    (r : Except Signal (Option Val × List Val) × St) : Prop :=
  CPost1I p fn vs L r ∧ ∀ q, r.1 = .error (.panic q) →
    (∀ u ∈ lentUnitsOf p r.2.env (fn.params.zip vs), UnitOK p u) ∧ OwnInv r.2

/-- A binding pushed under a name no parameter has keeps `lentUnitsOf`. -/
theorem lentUnitsOf_cons_ne (p : Program) {x : String} {b : Binding} {env : List (String × Binding)} :
    ∀ ps : List (Param × Val), (∀ qv ∈ ps, qv.1.name ≠ x) →
      lentUnitsOf p ((x, b) :: env) ps = lentUnitsOf p env ps
  | [], _ => rfl
  | (q, v) :: qs, h => by
      have ih := lentUnitsOf_cons_ne p (b := b) (env := env) qs fun qv hqv => h qv (.tail _ hqv)
      unfold lentUnitsOf
      rw [ih, lookup_cons_ne (h (q, v) (.head _))]

/-! ## The end of a call -/

section endp
variable {cx : Ctx} {n : Nat}

/-- **`endPhase` is never stuck**: `result` declared, `ensure` checked in its view, the final values
of the `mutable` parameters read, the owner table as the body left it. -/
theorem endPhase_ok1 (ihE : ExprOK1 cx n) {fn : Fn} {vs : List Val} {res : Option Val} {s3 : St} {Γe : Env}
    {L : List HandleId}
    (hrs : match fn.result, res with
      | some t, some v => WT cx.prog t v
      | none, none => True
      | _, _ => False)
    (hrp : ∀ v, res = some v → fn.params.any (·.isMutable) = false → ResPos fn vs v)
    (hfr : ∀ v, res = some v → s3.env.lookup "result" = none)
    (hE : EInv1 cx.prog Γe (match res with
      | some v => { s3 with env := ("result", ⟨none, some v⟩) :: s3.env }
      | none => s3))
    (hck : ∀ c ∈ fn.ensure, check { prog := cx.prog, fn := fn } Γe false c .boolean = .ok ())
    (hfin : ∀ q ∈ fn.params.filter (·.isMutable), ∃ b v, s3.env.lookup q.name = some b ∧ b.val = some v ∧
      (WT cx.prog q.ty v ∧ (q.lent = true → Conformed q.ty v)))
    (hnr : ∀ q ∈ fn.params, q.name ≠ "result")
    (hnoh : handleOf res = [] ∨ fn.ensure = [])
    (hcf : ∀ t v, fn.result = some t → res = some v → Conformed t v)
    (hlive : s3.live.Perm (handleOf res ++ lentOwned s3.env fn.params ++ L))
    (hlen : fn.params.length = vs.length)
    (hU3 : ∀ u ∈ lentUnitsOf cx.prog s3.env (fn.params.zip vs), UnitOK cx.prog u) :
    CPost1IL cx.prog fn vs L ((ExceptT.run (endPhase cx n fn res)).run s3) := by
  -- the ensures and the finals, from the state the ensures start in
  have tail : ∀ (s4 : St), EInv1 cx.prog Γe s4 → s4.live = s3.live →
      lentOwned s4.env fn.params = lentOwned s3.env fn.params →
      (∀ q ∈ fn.params.filter (·.isMutable), ∃ b v, s4.env.lookup q.name = some b ∧ b.val = some v ∧
        (WT cx.prog q.ty v ∧ (q.lent = true → Conformed q.ty v))) →
      (∀ u ∈ lentUnitsOf cx.prog s4.env (fn.params.zip vs), UnitOK cx.prog u) →
      CPost1IL cx.prog fn vs L ((ExceptT.run (do
        for c in fn.ensure do
          match ← evalExpr cx n c with
          | .bool true => pure ()
          | .bool false => raise .assertError
          | _ => stuck "ensure is not Boolean"
        let finals ← (fn.params.filter (·.isMutable)).mapM (readVar ·.name)
        pure (res, finals) : M (Option Val × List Val))).run s4) := by
    intro s4 hE4 hl4 hlo4 hfin4 hU4
    have hC := checks_ok1 "ensure is not Boolean" ihE (fc := { prog := cx.prog, fn := fn }) rfl fn.ensure s4 hE4 hck
    refine run_bind_cases (fun u s5 h5 => ?_) (fun e5 s5 h5 => ?_)
    rotate_left
    · erw [h5] at hC
      refine ⟨?_, fun q _ => ⟨by rw [hC.2.2.1]; exact hU4, hC.2.2.2⟩⟩
      rcases hnoh with h | h
      · refine ⟨hC.1, fun q hq => (hC.2.1 q hq).trans ?_⟩
        rw [hl4, hC.2.2.1, lentUnitsOf_boundM cx.prog s4.env _ (fun x hx hm => ?_), List.map_fst_zip (by omega),
          hlo4]
        · simpa [h] using hlive
        · obtain ⟨b, w, hb, _⟩ := hfin4 x.1 (List.mem_filter.mpr ⟨(List.of_mem_zip hx).1, by simpa using hm⟩)
          rw [hb]; rfl
      · exfalso
        revert h5
        rw [h]
        simp only [List.forIn_nil]
        intro h5
        cases h5
    erw [h5] at hC
    obtain ⟨he5, hl5, _⟩ := hC
    have hF := finals_ok1 (p := cx.prog) s5 (fn.params.filter (·.isMutable))
      (fun q hq => by rw [he5]; exact hfin4 q hq)
    refine run_bind_cases (fun ws s6 h6 => ?_) (fun e6 s6 h6 => ?_)
    rotate_left
    · have := hF s5 rfl; rw [h6] at this; exact this.elim
    have hF2 := finals_lent (p := cx.prog) s5 (fn.params.filter (·.isMutable))
      (fun q hq => ⟨by simpa using (List.mem_filter.mp hq).2, by
        rw [he5]; obtain ⟨b, v, h1, h2, h3, _⟩ := hfin4 q hq; exact ⟨b, v, h1, h2, h3⟩⟩) s5 rfl
    rw [h6] at hF2
    have := hF s5 rfl
    rw [h6] at this
    obtain ⟨rfl, hall⟩ := this
    refine ⟨⟨hrs, fun v hv hm => hrp v hv hm, hall, hcf, ?_⟩, fun q hq => by simp at hq⟩
    rw [hF2.2, lentOwned_filter, he5, hlo4]
    rw [← hl4] at hlive
    simpa only [List.append_assoc] using hl5.trans hlive
  unfold endPhase
  cases res with
  | none => exact tail s3 hE rfl rfl hfin hU3
  | some v =>
      dsimp only
      refine run_bind_cases (fun u s4 h4 => ?_) (fun e4 s4 h4 => ?_)
      · have hd := declare_fresh (x := "result") (ty := none) (v := v) (hfr v rfl) s3 rfl
        rw [h4] at hd
        subst hd
        exact tail _ hE rfl (lentOwned_cons_ne hnr) (fun q hq => by
          obtain ⟨b, w, hb, hw, hwt⟩ := hfin q hq
          exact ⟨b, w, by rw [lookup_cons_ne (hnr q (List.mem_filter.mp hq).1)]; exact hb, hw, hwt⟩)
          (by rw [lentUnitsOf_cons_ne _ _ fun qv hqv => hnr qv.1 (List.of_mem_zip hqv).1]; exact hU3)
      · have hd := declare_fresh (x := "result") (ty := none) (v := v) (hfr v rfl) s3 rfl
        rw [h4] at hd
        exact hd.elim

end endp

/-! ## The expression invariant, moved -/

/-- The same view over an environment that agrees on its names (and its positions' lists). -/
theorem EInv1.envExt {p : Program} {Γ : Env} {s : St} {E' : List (String × Binding)} (h : EInv1 p Γ s)
    (hl : ∀ y vi, Γ.lookup y = some vi → E'.lookup y = s.env.lookup y)
    (hpos : ∀ y vi, Γ.lookup y = some vi → vi.dead = false → vi.ty.positionOk = true ∧
      ∀ xs, vi.ty.positionList? = some xs → ∀ c, s.env.lookup xs = some c → E'.lookup xs = some c) :
    EInv1 p Γ { s with env := E' } where
  live x vi hx hd := by
    obtain ⟨b, v, hb, hv⟩ := h.live x vi hx hd
    exact ⟨b, v, by show E'.lookup x = _; rw [hl x vi hx]; exact hb, hv⟩
  wt x vi b v hx hd hb hv := h.wt x vi b v hx hd (by rw [← hl x vi hx]; exact hb) hv
  valty x vi b v hx hd hb hv := ValTy.move (hpos x vi hx hd).1 (hpos x vi hx hd).2
    (h.valty x vi b v hx hd (by rw [← hl x vi hx]; exact hb) hv)
  hlive x vi b v hx hd hb hv := h.hlive x vi b v hx hd (by rw [← hl x vi hx]; exact hb) hv
  own := h.own

/-- A view whose live bindings are live, of the same type, in a view the invariant holds for. -/
theorem EInv1.transfer {p : Program} {Γ Γv : Env} {s : St} (h : EInv1 p Γ s)
    (ht : ∀ y vi, Γv.lookup y = some vi → vi.dead = false →
      ∃ vi', Γ.lookup y = some vi' ∧ vi'.dead = false ∧ vi'.ty = vi.ty) : EInv1 p Γv s where
  live x vi hx hd := by obtain ⟨vi', h1, h2, _⟩ := ht x vi hx hd; exact h.live x vi' h1 h2
  wt x vi b v hx hd hb hv := by
    obtain ⟨vi', h1, h2, h3⟩ := ht x vi hx hd; rw [← h3]; exact h.wt x vi' b v h1 h2 hb hv
  valty x vi b v hx hd hb hv := by
    obtain ⟨vi', h1, h2, h3⟩ := ht x vi hx hd; rw [← h3]; exact h.valty x vi' b v h1 h2 hb hv
  hlive x vi b v hx hd hb hv := by
    obtain ⟨vi', h1, h2, _⟩ := ht x vi hx hd; exact h.hlive x vi' b v h1 h2 hb hv
  own := h.own

/-- One more binding of the view, already in the environment. -/
theorem EInv1.consΓ {p : Program} {Γ : Env} {s : St} {x : String} {vi : VarInfo} {b : Binding}
    (h : EInv1 p Γ s) (hb : s.env.lookup x = some b)
    (hv : vi.dead = false → ∃ v, b.val = some v ∧ WT p vi.ty v ∧ ValTy s.env vi.ty v ∧
      ∀ i ∈ v.handles, i ∈ s.live) :
    EInv1 p ((x, vi) :: Γ) s where
  live y w hy hd := by
    by_cases e : y = x
    · subst e; simp at hy; subst hy
      obtain ⟨v, h1, _⟩ := hv hd
      exact ⟨b, v, hb, h1⟩
    · rw [lookup_cons_ne e] at hy; exact h.live y w hy hd
  wt y w c v hy hd hc hcv := by
    by_cases e : y = x
    · subst e; simp at hy; subst hy
      obtain ⟨v', h1, h2, _⟩ := hv hd
      rw [hb] at hc; cases hc; rw [h1] at hcv; cases hcv; exact h2
    · rw [lookup_cons_ne e] at hy; exact h.wt y w c v hy hd hc hcv
  valty y w c v hy hd hc hcv := by
    by_cases e : y = x
    · subst e; simp at hy; subst hy
      obtain ⟨v', h1, _, h3, _⟩ := hv hd
      rw [hb] at hc; cases hc; rw [h1] at hcv; cases hcv; exact h3
    · rw [lookup_cons_ne e] at hy; exact h.valty y w c v hy hd hc hcv
  hlive y w c u hy hd hc hcv := by
    by_cases e : y = x
    · subst e; simp at hy; subst hy
      obtain ⟨v', h1, _, _, h4⟩ := hv hd
      rw [hb] at hc; cases hc; rw [h1] at hcv; cases hcv; exact h4
    · rw [lookup_cons_ne e] at hy; exact h.hlive y w c u hy hd hc hcv
  own := h.own

/-- The statement invariant, as the expression invariant over an environment with more bindings in
front whose names the view does not have. -/
theorem TInvN.einv_pre {p : Program} {Γ : Env} {s : St} {L : List HandleId} {pre : List (String × Binding)}
    (h : TInvN p Γ s L) (hpre : ∀ y ∈ pre.map Prod.fst, Γ.lookup y = none) :
    EInv1 p Γ { s with env := pre ++ s.env } := by
  have hnot : ∀ y vi, Γ.lookup y = some vi → y ∉ pre.map Prod.fst := fun y vi hy hm => by
    rw [hpre y hm] at hy; cases hy
  refine h.einv.envExt (fun y vi hy => lookup_append_of_not_mem (hnot y vi hy)) fun y vi hy hd => ?_
  refine ⟨(h.wf y vi hy).posok, fun xs hxs c hc => ?_⟩
  obtain ⟨vl, _, hvl, _⟩ := (h.wf y vi hy).posList xs hxs
  rw [lookup_append_of_not_mem (hnot xs vl hvl)]; exact hc

/-! ## The callee's frame -/

theorem TInvN.empty {p : Program} {s : St} (ho : OwnInv s) : TInvN p [] { s with env := [] } s.live where
  nd := List.nodup_nil
  names := rfl
  nores := rfl
  bind x vi b hx _ := by simp at hx
  wf x vi hx := by simp at hx
  own := by simp [ownedOf]
  outer x vi b v hx := by simp at hx
  borrow x vi src b v hx := by simp at hx
  deep x vi src hx := by simp at hx
  ownInv := ho

theorem mem_pnames {ps : List Param} {q : Param} (hq : q ∈ ps) :
    q.name ∈ pnames ps ∧ q.name ++ "'old" ∈ pnames ps := by
  simp only [pnames, List.mem_flatMap]
  exact ⟨⟨q, hq, by simp⟩, ⟨q, hq, by simp⟩⟩

theorem name_ne_old : ∀ {ps : List Param}, (pnames ps).Nodup → ∀ q ∈ ps, ∀ q' ∈ ps, q'.name ≠ q.name ++ "'old"
  | [], _, q, hq, _, _ => by cases hq
  | a :: ps, hnd, q, hq, q', hq' => by
      have hnd0 := hnd
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at hnd0
      obtain ⟨⟨hne, h1⟩, h2, hnd'⟩ := hnd0
      rcases List.mem_cons.mp hq with e1 | hq1 <;> rcases List.mem_cons.mp hq' with e2 | hq2
      · subst e1; subst e2; exact hne
      · subst e1; intro h; exact h2 (h ▸ (mem_pnames hq2).1)
      · subst e2; intro h; exact h1 (h ▸ (mem_pnames hq1).2)
      · exact name_ne_old hnd' q hq1 q' hq2

theorem pnames_names {ps : List Param} (h : (pnames ps).Nodup) : (ps.map (·.name)).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons a ps ih =>
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at h
      obtain ⟨⟨_, h1⟩, _, hnd'⟩ := h
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by
        obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
        exact h1 (e ▸ (mem_pnames hq).1), ih hnd'⟩

theorem argMap_names {ps : List Param} {vs : List Val} (hl : ps.length = vs.length) :
    (argMap ps vs).map Prod.fst = ps.map (·.name) := by
  unfold argMap
  rw [List.map_map]
  have : (ps.zip vs).map ((fun qv : String × Val => qv.1) ∘ fun qv : Param × Val => (qv.1.name, qv.2)) =
      ((ps.zip vs).map Prod.fst).map (·.name) := by rw [List.map_map]; rfl
  rw [this, List.map_fst_zip (by omega)]

theorem argMap_lookup {ps : List Param} {vs : List Val} (hl : ps.length = vs.length) (hnd : (ps.map (·.name)).Nodup)
    {q : Param} {v : Val} (h : (q, v) ∈ ps.zip vs) : (argMap ps vs).lookup q.name = some v :=
  lookup_of_mem_nd (by rw [argMap_names hl]; exact hnd) (List.mem_map.mpr ⟨(q, v), h, rfl⟩)

theorem argMap_none {ps : List Param} {vs : List Val} (hl : ps.length = vs.length) {x : String}
    (h : ∀ q ∈ ps, q.name ≠ x) : (argMap ps vs).lookup x = none :=
  lookup_none_of_nodup (by
    rw [argMap_names hl]; intro hm; obtain ⟨q, hq, e⟩ := List.mem_map.mp hm; exact h q hq e)

theorem paramsΓ_mut : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓ ps Γ0 Γ → ∀ q ∈ ps, q.isMutable = true →
    roleOf q = .plain ∧ q.ty.hasPosition = false
  | [], _, _, _, q, hq, _ => by cases hq
  | a :: ps, Γ0, Γ, ⟨_, hm, h⟩, q, hq, hmu => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨(hm hmu).2, (hm hmu).1⟩
      · exact paramsΓ_mut h q hq hmu

/-- A binding of the parameter frame is a parameter or its entry value. -/
theorem paramsΓ_cls {ps : List Param} {Γ : Env} (h : ParamsΓ ps [] Γ) {y : String} {vi : VarInfo}
    (hy : Γ.lookup y = some vi) : ∃ q ∈ ps,
      (y = q.name ∧ vi = ⟨q.ty, roleOf q, false⟩) ∨ (y = q.name ++ "'old" ∧ vi = ⟨q.ty, .readOnly, false⟩) := by
  rcases paramsΓ_lookup h hy with h0 | h1
  · simp at h0
  · exact h1

theorem noOwner_of_ext {K : Kills} {Γp Γ' : Env} (hext : Ext K Γp Γ') (hno : NoOwnerPushed Γp Γ') (hnd' : NDE Γ')
    (hp : ∀ y vi, Γp.lookup y = some vi → vi.role ≠ .withOwner) :
    ∀ y vi, Γ'.lookup y = some vi → vi.role ≠ .withOwner := by
  intro y vi hy
  cases h0 : Γp.lookup y with
  | none => exact hno y vi hy h0
  | some vi0 =>
      obtain ⟨vi', hl', _, _, hro, _⟩ := hext.lookup hnd' h0
      rw [hy] at hl'; cases hl'
      simp only at hro; rw [hro]; exact hp y vi0 h0

theorem ownedOf_none {Γ : Env} {env : List (String × Binding)} (hnd : NDE Γ)
    (h : ∀ y vi, Γ.lookup y = some vi → vi.role ≠ .withOwner) : ownedOf Γ env = [] :=
  ownedOf_nil_of fun x vi _ hm hr _ => absurd hr (h x vi (lookup_of_mem_nd hnd hm))

/-- Related bindings own the same handles: `ownerItem` reads only a binding's name and role. -/
theorem ownedOf_rv {K : Kills} {env : List (String × Binding)} :
    ∀ {Γ m : Env}, All2 (RV K) Γ m → ownedOf m env = ownedOf Γ env
  | _, _, .nil => rfl
  | (x, a) :: _, (y, b) :: _, .cons r rs => by
      obtain ⟨h1, _, h3, _⟩ := r
      simp only at h1 h3; subst h1
      have hi : ownerItem env (y, b) = ownerItem env (y, a) := by unfold ownerItem; simp only [h3]
      have ih := ownedOf_rv (env := env) rs
      unfold ownedOf at ih ⊢
      simp only [List.flatMap_cons, hi, ih]

/-- **The owners at the end of a body are the frame's own** (#811): the bindings pushed by the
body are no owners (`NoOwnerPushed`), and every binding of the frame keeps its name and role
(`Ext`), so the handles owned at the end are those the frame's owners (a lent `mutable`
parameter, `TInvB.pushLent`) hold in the end state. -/
theorem ownedOf_ext {K : Kills} {Γp Γ' : Env} {env : List (String × Binding)} (hext : Ext K Γp Γ')
    (hno : NoOwnerPushed Γp Γ') (hnd' : NDE Γ') : ownedOf Γ' env = ownedOf Γp env := by
  obtain ⟨f, m, rfl, a⟩ := hext
  rw [ownedOf_append, ownedOf_rv a]
  suffices hf : ownedOf f env = [] by rw [hf, List.nil_append]
  unfold ownedOf
  refine List.flatMap_eq_nil_iff.mpr fun q hq => ?_
  obtain ⟨x, vi⟩ := q
  have hnd2 := hnd'
  unfold NDE at hnd2
  rw [List.map_append] at hnd2
  have hxf : x ∈ f.map Prod.fst := List.mem_map.mpr ⟨_, hq, rfl⟩
  have hxm : x ∉ m.map Prod.fst := fun h => (List.nodup_append.mp hnd2).2.2 x hxf x h rfl
  have hl : (f ++ m).lookup x = some vi := lookup_of_mem_nd hnd' (List.mem_append_left _ hq)
  have hp : Γp.lookup x = none := lookup_none_of_nodup (by rw [← a.rv_names]; exact hxm)
  have hr := hno x vi hl hp
  unfold ownerItem; simp only [hr, if_false]

/-- **The owners of the parameter frame are its lent parameters** (#811): a lent parameter is the
owner (`roleOfL`), its entry copy and every other parameter are not. -/
theorem ownedOf_paramsL {env : List (String × Binding)} :
    ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓL ps Γ0 Γ →
      (ownedOf Γ env).Perm (lentOwned env ps ++ ownedOf Γ0 env)
  | [], _, _, h => by simp only [ParamsΓL] at h; subst h; simp [lentOwned]
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩ => by
      refine (ownedOf_paramsL h).trans ?_
      have hp : ownedOf (pushQL Γ0 q) env = (if q.lent then
          (match env.lookup q.name with
            | some ⟨_, some v⟩ => v.handles
            | _ => []) else []) ++ ownedOf Γ0 env := by
        unfold pushQL ownedOf
        simp only [List.flatMap_cons]
        have h1 : ownerItem env (q.name ++ "'old", (⟨q.ty, .readOnly, q.lent⟩ : VarInfo)) = [] := by
          unfold ownerItem; simp
        have h2 : ownerItem env (q.name, (⟨q.ty, roleOfL q, false⟩ : VarInfo)) = if q.lent then
            (match env.lookup q.name with
              | some ⟨_, some v⟩ => v.handles
              | _ => []) else [] := by
          unfold ownerItem roleOfL
          cases q.lent
          · simp [roleOf_ne_withOwner]
          · simp only [if_true]; rfl
        rw [h1, h2, List.nil_append]
      rw [hp]
      unfold lentOwned
      rw [List.flatMap_cons]
      simp only [← List.append_assoc]
      exact List.perm_append_comm.append_right _

/-- **The handles owned at the end of a body** (#811 step 1b): exactly those the lent parameters
hold then. Whatever the body did to a lent parameter (map steps on its entries, R-15-WITH-16), the
owner table reads its current value, so the handles that go back to the lender are the final
value's (`TInvN.loanBack`). -/
theorem ownedOf_end {K : Kills} {ps : List Param} {Γp Γ' : Env} {env : List (String × Binding)}
    (hP : ParamsΓL ps [] Γp) (hext : Ext K Γp Γ') (hno : NoOwnerPushed Γp Γ') (hnd' : NDE Γ') :
    (ownedOf Γ' env).Perm (lentOwned env ps) := by
  rw [ownedOf_ext hext hno hnd']
  have := ownedOf_paramsL (env := env) hP
  simpa [ownedOf] using this

/-- **`ensure`'s view, from the end of the body**: a binding live there is live at the end of the
body, of the same type (a lent `mutable` parameter is live again: finding #412). -/
theorem ensure_transfer {fn : Fn} {Γp Γ' : Env} {body : List Stmt} (hP : ParamsΓ fn.params [] Γp)
    (hext : Ext (Kof body) Γp Γ') (hnd' : NDE Γ') (hml : MutLive fn Γ')
    (hlp : ∀ y ∈ loanedIn body, ∀ vi, Γp.lookup y = some vi → vi.role = .plain) :
    ∀ y vi, (killPositions Γp (lengthChangedIn body)).lookup y = some vi → vi.dead = false →
      ∃ vi', Γ'.lookup y = some vi' ∧ vi'.dead = false ∧ vi'.ty = vi.ty := by
  intro y vi hy hd
  unfold killPositions at hy
  obtain ⟨hn, hl0⟩ := markDead_live hy hd
  obtain ⟨vi', hl', _, ht, hro, hdk⟩ := hext.lookup hnd' hl0
  simp only at ht hro hdk
  refine ⟨vi', hl', ?_, ht⟩
  cases hq : vi'.dead
  · rfl
  · exfalso
    rcases hdk hq hd with ⟨xs, hxs, hm⟩ | hm | ⟨_, hr⟩
    · exact hn (List.mem_flatMap.mpr ⟨xs, hm, mem_positionsOf hl0 hxs⟩)
    · have hpl := hlp y (tryLoaned_loaned hm) vi hl0
      obtain ⟨q, hq', hc⟩ := paramsΓ_cls hP hl0
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨w, hw, hwd⟩ := hml q hq' (roleOf_plain hpl)
        rw [hl'] at hw; cases hw; rw [hq] at hwd; cases hwd
      · cases hpl
    · obtain ⟨q, _, hc⟩ := paramsΓ_cls hP hl0
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact roleOf_ne_owner q hr
      · cases hr
/-- A position result, valid for the list it names, lies within that list's argument when the
list kept its length. -/
theorem resPos_of {fn : Fn} {vs : List Val} {t : Ty} {w : Val} {env : List (String × Binding)}
    (hrt : fn.result = some t) (hvt : ValTy env t w)
    (hkeep : ∀ q, t.positionList? = some q → (∃ p ∈ fn.params, p.name = q) → ∀ b ws, env.lookup q = some b →
      b.val = some (.list ws) →
      ∃ (i : Nat) (p : Param) (ls : List Val), fn.params[i]? = some p ∧ p.name = q ∧ vs[i]? = some (.list ls) ∧
        ws.length = ls.length) : ResPos fn vs w := by
  intro q hq hp
  rw [hrt] at hq
  rcases hq with hq | hq <;> simp only [Option.some.injEq] at hq <;> subst hq
  · obtain ⟨m, rfl, b, ws, hb, hbv, h1, h2⟩ := hvt.position_inv
    obtain ⟨i, p, ls, hpi, hpn, hvi, hlen⟩ := hkeep q rfl hp b ws hb hbv
    exact .inr ⟨i, p, ls, m, hpi, hpn, hvi, .inl rfl, h1, by rw [← hlen]; exact h2⟩
  · cases w with
    | none => exact .inl ⟨rfl, hrt⟩
    | some w' =>
        obtain ⟨m, rfl, b, ws, hb, hbv, h1, h2⟩ := hvt.opt_inv.position_inv
        obtain ⟨i, p, ls, hpi, hpn, hvi, hlen⟩ := hkeep q rfl hp b ws hb hbv
        exact .inr ⟨i, p, ls, m, hpi, hpn, hvi, .inr rfl, h1, by rw [← hlen]; exact h2⟩
    | _ => cases hvt with | free h => simp [Ty.hasPosition] at h

theorem checkFn_head {p : Program} {fn : Fn} (h : checkFn p fn = .ok ()) : ∃ u, checkFnHead fn = .ok u := by
  unfold checkFn at h
  dsimp only at h
  rw [except_bind_eq_ok] at h
  obtain ⟨u0, hhead, _⟩ := h
  exact ⟨u0, hhead⟩

/-! ## The call -/

/-- `ensure_transfer` over the lent parameter view (#811): a lent parameter is `mutable`, so it is
live wherever the body falls through (`MutLive`). -/
theorem ensure_transferL {fn : Fn} {Γp Γ' : Env} {body : List Stmt} (hP : ParamsΓL fn.params [] Γp)
    (hext : Ext (Kof body) Γp Γ') (hnd' : NDE Γ') (hml : MutLive fn Γ')
    (hlp : ∀ y ∈ loanedIn body, ∀ vi, Γp.lookup y = some vi → vi.role = .plain ∨ vi.role = .withOwner) :
    ∀ y vi, (killPositions Γp (lengthChangedIn body)).lookup y = some vi → vi.dead = false →
      ∃ vi', Γ'.lookup y = some vi' ∧ vi'.dead = false ∧ vi'.ty = vi.ty := by
  intro y vi hy hd
  unfold killPositions at hy
  obtain ⟨hn, hl0⟩ := markDead_live hy hd
  obtain ⟨vi', hl', _, ht, hro, hdk⟩ := hext.lookup hnd' hl0
  simp only at ht hro hdk
  refine ⟨vi', hl', ?_, ht⟩
  cases hq : vi'.dead
  · rfl
  · exfalso
    have live : ∀ q ∈ fn.params, y = q.name → q.isMutable = true → False := fun q hq' hy hm => by
      subst hy
      obtain ⟨w, hw, hwd⟩ := hml q hq' hm
      rw [hl'] at hw; cases hw; rw [hq] at hwd; cases hwd
    rcases hdk hq hd with ⟨xs, hxs, hm⟩ | hm | ⟨_, hr⟩
    · exact hn (List.mem_flatMap.mpr ⟨xs, hm, mem_positionsOf hl0 hxs⟩)
    · have hpl := hlp y (tryLoaned_loaned hm) vi hl0
      obtain ⟨q, hq', hc⟩ := paramsΓL_cls hP hl0
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact live q hq' rfl (roleOfL_mut hpl)
      · rcases hpl with h | h <;> cases h
    · obtain ⟨q, hq', hc⟩ := paramsΓL_cls hP hl0
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact live q hq' rfl (roleOfL_mut (.inr hr))
      · cases hr

section call
variable {cx : Ctx} {n : Nat}

/-- A name of the old frame is found, later, among its kept bindings. -/
theorem lookup_kept_of {env0 env : List (String × Binding)} {q : String} (hnd : ND env)
    (hq : q ∈ (kept env0 env).map Prod.fst) : env.lookup q = (kept env0 env).lookup q := by
  have hsplit := pushed_kept env0 env
  have hnd' := hnd
  unfold ND at hnd'
  rw [← hsplit, List.map_append] at hnd'
  have hnp : q ∉ (pushed env0 env).map Prod.fst := fun hp => (List.nodup_append.mp hnd').2.2 q hp q hq rfl
  conv => lhs; rw [← hsplit]
  exact lookup_append_of_not_mem hnp

/-- **The inside of a call is never stuck**, in the form without loans: `Check`'s parameter view
lends no handle (`ParamsΓ.lent_false`), so the frame starts at `L = s.live`. -/
theorem callInner_okN (G : GlobalOK1 cx) (ihE : ExprOK1 cx n) (ihB : BlockOK1 cx n) {fn : Fn} {vs : List Val}
    {s : St} (hfind : cx.prog.fns.find? (·.name == fn.name) = some fn) (hrel : fn.releases = none)
    (hlen : fn.params.length = vs.length)
    (hwt : All2 (fun (q : Param) v => WT cx.prog q.ty v) fn.params vs) (hpa : PosArgs fn vs)
    (hlv : ∀ v ∈ vs, ∀ i ∈ v.handles, i ∈ s.live) (ho : OwnInv s) (hnl : ∀ q ∈ fn.params, q.lent = false) :
    CPost1I cx.prog fn vs s.live
      ((ExceptT.run (callInner cx n fn vs)).run { s with env := [], stack := s.stack - 1 }) := by
  have hcf := G.fnChecked fn (List.mem_of_find?_eq_some hfind) hrel
  -- the lent units of a frame whose parameters are bound are what its lent parameters hold
  have hUo : ∀ env : List (String × Binding), (∀ q ∈ fn.params, (env.lookup q.name).isSome) →
      (lentUnitsOf cx.prog env (fn.params.zip vs)).flatMap RelUnit.handles = lentOwned env fn.params := by
    intro env hb
    rw [lentUnitsOf_boundM cx.prog env _ fun x hx _ => hb x.1 (List.of_mem_zip hx).1,
      List.map_fst_zip (by omega)]
  obtain ⟨Γp, hchk⟩ := checkFn_spec hcf hnl
  obtain ⟨u0, hhead⟩ := checkFn_head hcf
  obtain ⟨_, hnres, hens, _⟩ := checkFnHead_ok hhead
  have hP := hchk.params
  have hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false := fun q hq hm => by
    have := hnl q hq; unfold Param.lent at this; simpa [hm] using this
  have hz : ∀ s' : St, (lentUnitsOf cx.prog s'.env (fn.params.zip vs)).flatMap RelUnit.handles = [] := fun s' => by
    rw [lentUnitsOf_nil cx.prog s'.env _ fun x hx => hmh x.1 (List.of_mem_zip hx).1]; rfl
  have hnodup : (pnames fn.params).Nodup := hchk.names
  have hndΓ : NDE Γp := paramsΓ_nde hP (by simpa using hnodup)
  obtain ⟨rb, hcb, hrbs⟩ := hchk.body
  have hnr : ∀ q ∈ fn.params, q.name ≠ "result" := fun q hq e => by
    have := List.any_eq_false.mp hnres q hq; simp [e] at this
  have hnames := pnames_names hnodup
  have hpΓ : ∀ (K : Kills) (Γ' : Env), Ext K Γp Γ' → NDE Γ' → ∀ q ∈ fn.params, (Γ'.lookup q.name).isSome :=
    fun K Γ' hext hnd q hq => isSome_ext hext hnd (by rw [(paramsΓ_lookup' hP hnodup q hq).1]; rfl)
  have hUT : ∀ (K : Kills) (Γ' : Env) (sT : St) (L' : List HandleId), TInvN cx.prog Γ' sT L' → Ext K Γp Γ' →
      (lentUnitsOf cx.prog sT.env (fn.params.zip vs)).flatMap RelUnit.handles = lentOwned sT.env fn.params :=
    fun K Γ' sT L' hT hext => hUo sT.env fun q hq => by
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hpΓ K Γ' hext hT.nd q hq)
      obtain ⟨b, hb⟩ := hT.inEnv hvi
      rw [hb]; rfl
  have hpno : ∀ y vi, Γp.lookup y = some vi → vi.role ≠ .withOwner := fun y vi hy => by
    obtain ⟨q, _, hc⟩ := paramsΓ_cls hP hy
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact roleOf_ne_owner q
    · intro h; cases h
  have hlp : ∀ y ∈ loanedIn fn.body, ∀ vi, Γp.lookup y = some vi → vi.role = .plain :=
    fun y hy vi hl => checkBlock_loaned_plain hcb hndΓ hy hl (fun _ => hpno y vi hl)
  -- positions of the arguments, by name
  have hposA : ∀ q v l, (q, v) ∈ fn.params.zip vs → q.ty.positionList? = some l →
      ∃ ls, (argMap fn.params vs).lookup l = some (.list ls) ∧ PosIn q.ty v ls := by
    intro q v l hm hl
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_zip_eq_some] at hi
    obtain ⟨j, q', ls, hqj, hqn, hvj, hpin⟩ := hpa i q l v hi.1 hl hi.2
    refine ⟨ls, ?_, hpin⟩
    rw [← hqn]
    exact argMap_lookup hlen hnames (List.mem_of_getElem? (zip_getElem? hqj hvj))
  unfold callInner
  dsimp only
  rw [bindParams_eq, bind_assoc]
  -- the parameters
  have hPL : ParamsΓL fn.params [] Γp := hP.toL fun _ _ h => by simp at h
  have hbp := bp1 (p := cx.prog) (L := s.live) (argMap fn.params vs) fn.params vs [] Γp
    { s with env := [], stack := s.stack - 1 }
    hlen hwt (by
      rw [lentH_nil_of hnl, List.nil_append]; exact TInvN.empty (s := { s with stack := s.stack - 1 }) ho)
    (by simpa using hnodup) hPL
    (fun _ _ h => by simp at h) (fun _ _ _ _ h => by simp at h) hnr
    (fun q v h _ => hlv v (List.of_mem_zip h).2)
    (fun q v h => argMap_lookup hlen hnames h)
    (fun q hq => argMap_none hlen (fun q' hq' => name_ne_old hnodup q hq q' hq'))
    hposA (fun l ls _ h => by simp at h)
    (fun q hq hm hh => G.relLent fn (List.mem_of_find?_eq_some hfind) q hq hm hh)
    (fun q _ hm hl => by rw [hnl q (List.of_mem_zip hm).1] at hl; cases hl)
  refine run_bind_cases (fun _ s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · have := hbp _ rfl
    rw [h1] at this
    obtain ⟨rfl, hl, hU, -⟩ := this
    exact ⟨trivial, fun q _ => by rw [hU, lentH_nil_of hnl, List.nil_append, hl]⟩
  have := hbp _ rfl
  rw [h1] at this
  obtain ⟨hT1, hl1, hK1⟩ := this
  rw [pure_bind]
  -- `require`
  have hR := checks_ok1 "require is not Boolean" ihE (fc := { prog := cx.prog, fn := fn }) rfl fn.require s1
    hT1.einv hchk.require
  refine run_bind_cases (fun _ s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · erw [h2] at hR
    exact ⟨hR.1, fun q hq => (hR.2.1 q hq).trans (by rw [hz, List.nil_append, hl1])⟩
  erw [h2] at hR
  obtain ⟨he2, hl2, ho2⟩ := hR
  have hT2 : TInvN cx.prog Γp s2 s.live := hT1.step he2 hl2 ho2
  have hl2s : s2.live.Perm s.live := by rw [← hl1]; exact hl2
  -- the body
  have hres' : ResIn { prog := cx.prog, fn := fn } Γp :=
    ⟨fun t ht => ⟨(hchk.result t ht).1, fun xs hxs => by
        obtain ⟨vl, el, h, _⟩ := (hchk.result t ht).2 xs hxs; rw [h]; rfl⟩,
      fun q hq => by rw [(paramsΓ_lookup' hP hnodup q hq).1]; rfl,
      fun q hq hm vi hl => by
        rw [(paramsΓ_lookup' hP hnodup q hq).1] at hl; cases hl; exact .inl (paramsΓ_mut hP q hq hm).1,
      fun t ht => G.relRes fn (List.mem_of_find?_eq_some hfind) t ht⟩
  have hB := ihB { prog := cx.prog, fn := fn } Γp s2 s.live fn.body rb rfl hT2 hres' hcb
  have hFr := (frameAt cx n).block (assignedIn fn.body) fn.body (fun _ h => h) s2.env s2 (Frame.refl _ hT2.ndEnv)
  refine run_bind_cases (fun q s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · rw [attempt_run] at h3; cases h3
  rw [attempt_run] at h3
  revert hB hFr h3
  generalize (ExceptT.run (execBlock cx n fn.body)).run s2 = pr
  obtain ⟨qb, sb⟩ := pr
  intro hB hFr h3
  have hq : q = qb := by have := congrArg Prod.fst h3; simp only at this; cases this; rfl
  have hs3 : s3 = sb := (congrArg Prod.snd h3).symm
  subst hq; subst hs3
  have hFr' : Frame (assignedIn fn.body) s2.env s3.env := by cases q <;> exact hFr
  -- the finals, from a point of the body where every `mutable` parameter is live
  have finOf : ∀ (Γ' : Env) (sT : St) (L' : List HandleId), TInvN cx.prog Γ' sT L' →
      Ext (Kof fn.body) Γp Γ' → MutLive fn Γ' →
      ∀ q ∈ fn.params.filter (·.isMutable), ∃ b v, sT.env.lookup q.name = some b ∧ b.val = some v ∧
        (WT cx.prog q.ty v ∧ (q.lent = true → Conformed q.ty v)) := by
    intro Γ' sT L' hT hext hml q hq
    obtain ⟨hqm, hmu⟩ := List.mem_filter.mp hq
    obtain ⟨vi, hvi, hvd⟩ := hml q hqm (by simpa using hmu)
    obtain ⟨vi', hl', _, ht, _, _⟩ := hext.lookup hT.nd (paramsΓ_lookup' hP hnodup q hqm).1
    rw [hvi] at hl'; cases hl'
    simp only at ht
    obtain ⟨b, hb⟩ := hT.inEnv hvi
    have hB := hT.bind q.name vi b hvi hb
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB.live hvd)
    exact ⟨b, v, hb, hv, by rw [← ht]; exact hB.wt (.inl hvd) v hv, fun hl => by rw [noLent_of hmh q hqm] at hl; cases hl⟩
  cases q with
  | ok u =>
      obtain ⟨Γ', hrb, ha⟩ := hB
      have hres0 : fn.result = none := hrbs (by rw [hrb]; rfl)
      have hml : MutLive fn Γ' := mutablesLive_ok (hchk.fall Γ' (hrb ▸ hcb))
      have hown := ha.1.own.trans ((ownedOf_end hPL ha.2.1 ha.2.2 ha.1.nd).append_right _)
      cases u
      dsimp only
      split
      · rw [pure_bind]
        refine (endPhase_ok1 (res := none) (Γe := ensureEnv fn Γp) ihE (by simp [hres0]) (fun _ h => by cases h)
          (fun _ h => by cases h) ?_ hchk.ensure (finOf Γ' s3 s.live ha.1 ha.2.1 hml) hnr (.inl rfl)
          (fun _ _ _ h => by cases h) (by simp only [handleOf, List.nil_append]; exact hown) hlen
          (fun u hu => by rw [lentUnitsOf_nil _ _ _ fun x hx => hmh x.1 (List.of_mem_zip hx).1] at hu; cases hu)).1
        show EInv1 cx.prog (ensureEnv fn Γp) s3
        unfold ensureEnv; rw [hres0]
        exact ha.1.einv.transfer (ensure_transfer hP ha.2.1 ha.1.nd hml hlp)
      · rename_i t' ht'; rw [hres0] at ht'; cases ht'
  | error e =>
      cases e with
      | ret v =>
          obtain ⟨t, Γ', pre, envA, hrt, hw, henv, _, hpre, ha, hvt, hml, hcfr⟩ := hB
          have hok := (hchk.result t hrt).1
          have hown := ha.1.own.trans ((ownedOf_end hPL ha.2.1 ha.2.2 ha.1.nd).append_right _)
          -- names of the parameter frame are not those of the move destination
          have hpreΓ : ∀ y ∈ pre.map Prod.fst, Γ'.lookup y = none := fun y hy => (hpre y hy).1
          have hqpre : ∀ q ∈ fn.params, q.name ∉ pre.map Prod.fst := fun q hq hm => by
            have := hpΓ _ Γ' ha.2.1 ha.1.nd q hq
            rw [hpreΓ _ hm] at this; cases this
          have hLA : lentOwned s3.env fn.params = lentOwned envA fn.params := by
            rw [henv]; exact lentOwned_append_of hqpre
          have hU3 : (lentUnitsOf cx.prog s3.env (fn.params.zip vs)).flatMap RelUnit.handles =
              lentOwned s3.env fn.params := hUo s3.env fun q hq => by
            have h1 := hUT _ Γ' _ _ ha.1 ha.2.1
            obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hpΓ _ Γ' ha.2.1 ha.1.nd q hq)
            obtain ⟨b, hb⟩ := ha.1.inEnv hvi
            rw [henv, lookup_append_of_not_mem (hqpre q hq)]
            simp only at hb; rw [hb]; rfl
          have hlistE : ∀ xs, t.positionList? = some xs → ∀ c, envA.lookup xs = some c →
              (pre ++ envA).lookup xs = some c := by
            intro xs hxs c hc
            obtain ⟨vl, el, hvl, _⟩ := (hchk.result t hrt).2 xs hxs
            obtain ⟨vl', hvl', _⟩ := ha.2.1.lookup ha.1.nd hvl
            have : xs ∉ pre.map Prod.fst := fun hm => by rw [hpreΓ xs hm] at hvl'; cases hvl'
            rw [lookup_append_of_not_mem this]; exact hc
          dsimp only
          split
          · rename_i t'' ht''
            rw [hrt] at ht''; cases ht''
            refine run_bind_cases (fun w s4 h4 => ?_) (fun e4 s4 h4 => ?_)
            rotate_left
            · -- a value that can fail its range check holds no handle (an owner's was bound by `with`)
              have hc := conform_ok (p := cx.prog) s3 hw s3 rfl
              rw [h4] at hc
              obtain ⟨rfl, rfl⟩ := hc
              refine ⟨trivial, fun q _ => ?_⟩
              rw [hU3, hLA]
              rcases hcfr with hcf | hnv
              · rw [hcf s4] at h4; cases h4
              · rw [handleOf_nil (WT.handles_nil hw hnv), List.nil_append] at hown
                exact hown
            have hc := Hoare.and (Hoare.and (conform_ok (p := cx.prog) s3 hw) (conform_handles (p := cx.prog) s3 hw))
              (conform_idem (p := cx.prog) s3 hw) s3 rfl
            rw [h4] at hc
            obtain ⟨⟨⟨e4, hcw⟩, ⟨_, hhw⟩⟩, ⟨_, hiw⟩⟩ := hc
            subst s4
            have hvw : ValTy s3.env t w := by
              rw [henv]; exact ValTy.move hok hlistE (valTy_conf hok hcw hvt)
            refine run_bind_cases (fun _ s5 h5 => ?_) (fun e5 s5 h5 => ?_)
            rotate_left
            · have := checkPos_ok hvw s3 rfl; rw [h5] at this; exact this.elim
            have := checkPos_ok hvw s3 rfl
            rw [h5] at this
            subst s5
            rw [pure_bind]
            have hhv : handleOf (some w) = handleOf (some v) := hhw
            have hrnA : envA.lookup "result" = none := by
              have := ha.1.envNone ha.1.nores; exact this
            have hrn : s3.env.lookup "result" = none := by
              rw [henv, lookup_append_of_not_mem (fun hm => (hpre _ hm).2 rfl)]; exact hrnA
            refine (endPhase_ok1 (res := some w) (Γe := ensureEnv fn Γp) ihE (by rw [hrt]; exact hcw.1) (fun w' hw' hnm => ?_)
              (fun _ _ => hrn) ?_ hchk.ensure (fun q hq => ?_) hnr ?_
              (fun t' w' ht' hw' => by rw [hrt] at ht'; cases ht'; cases hw'; exact hiw)
              (by rw [hhv, hLA]
                  simpa only [List.append_assoc] using hown.trans (List.perm_append_comm_assoc _ _ _)) hlen
              (fun u hu => by rw [lentUnitsOf_nil _ _ _ fun x hx => hmh x.1 (List.of_mem_zip hx).1] at hu; cases hu)).1
            · -- a position result lies within its list's argument
              cases hw'
              refine resPos_of hrt hvw fun q hposq ⟨p0, hp0, hpn⟩ b ws hb hbv => ?_
              obtain ⟨vl, el, hvl, hel⟩ := (hchk.result t hrt).2 q hposq
              have hp0l := (paramsΓ_lookup' hP hnodup p0 hp0).1
              rw [hpn, hvl] at hp0l; cases hp0l
              obtain ⟨i, hpi⟩ := List.mem_iff_getElem?.mp hp0
              have hlt : i < vs.length := by have := (List.getElem?_eq_some_iff.mp hpi).1; omega
              obtain ⟨vi, hvi⟩ : ∃ vi, vs[i]? = some vi := ⟨_, List.getElem?_eq_getElem hlt⟩
              have hwi := All2.getElem? (R := fun (q : Param) v => WT cx.prog q.ty v) hwt hpi hvi
              simp only at hel hwi
              rw [hel] at hwi
              obtain ⟨ls, rfl, _⟩ := hwi.list_inv
              have hA : (argMap fn.params vs).lookup q = some (.list ls) := by
                rw [← hpn]; exact argMap_lookup hlen hnames (List.mem_of_getElem? (zip_getElem? hpi hvi))
              obtain ⟨b0, ws0, hb0, hbv0, hlen0⟩ := hK1 q ls hA (by rw [hvl]; rfl)
              have hb0' : s2.env.lookup q = some b0 := by rw [he2]; exact hb0
              have hrelK : All2 (VRel (assignedIn fn.body)) s2.env (kept s2.env s3.env) := Frame.drop hFr'
              have hmem : q ∈ (kept s2.env s3.env).map Prod.fst := by
                rw [hrelK.vrel_names]; exact mem_names_of_lookup hb0'
              have hbk : (kept s2.env s3.env).lookup q = some b := by
                rw [← lookup_kept_of hFr'.2 hmem]; exact hb
              obtain ⟨b', hb', _, _, hv⟩ := All2.lookup_vrel hrelK hbk
              rw [hb0'] at hb'; cases hb'
              refine ⟨i, p0, ls, hpi, hpn, hvi, ?_⟩
              rcases hv with hv | hv | hv
              · rw [hbv, hbv0] at hv; cases hv; exact hlen0
              · rw [hbv] at hv; cases hv
              · exfalso
                have hpl := checkBlock_assigned_role hcb hndΓ hv hvl
                obtain ⟨q', hq', hc⟩ := paramsΓ_cls hP hvl
                rcases hc with ⟨_, he⟩ | ⟨_, he⟩
                · rcases hpl with hpl | ⟨_, hpl⟩ | ⟨hpl, _⟩
                  · have hm' := roleOf_plain ((congrArg VarInfo.role he).symm.trans hpl)
                    have := List.any_eq_false.mp hnm q' hq'; simp [hm'] at this
                  · exact roleOf_ne_borrower q' _ ((congrArg VarInfo.role he).symm.trans hpl)
                  · exact roleOf_ne_withOwner q' ((congrArg VarInfo.role he).symm.trans hpl)
                · rcases hpl with hpl | ⟨_, hpl⟩ | ⟨hpl, _⟩ <;>
                    (have := (congrArg VarInfo.role he).symm.trans hpl; cases this)
            · -- `ensure`'s view, with `result`
              have hEe : ensureEnv fn Γp = ("result", ⟨t, .readOnly, false⟩) :: killPositions Γp (lengthChangedIn fn.body) := by
                unfold ensureEnv; rw [hrt]
              show EInv1 cx.prog (ensureEnv fn Γp) { s3 with env := ("result", ⟨none, some w⟩) :: s3.env }
              rw [hEe]
              have hrΓ' : Γ'.lookup "result" = none := ha.1.nores
              have E0 := ha.1.einv_pre (pre := ("result", ⟨none, some w⟩) :: pre) (fun y hy => by
                simp only [List.map_cons, List.mem_cons] at hy
                rcases hy with rfl | hy
                · exact hrΓ'
                · exact hpreΓ y hy)
              have E1 := E0.transfer (ensure_transfer hP ha.2.1 ha.1.nd hml hlp)
              have hst : ({ s3 with env := ("result", ⟨none, some w⟩) :: s3.env } : St) =
                  { { s3 with env := envA } with env := (("result", ⟨none, some w⟩) :: pre) ++ envA } := by
                rw [henv]; rfl
              rw [hst]
              refine E1.consΓ (b := ⟨none, some w⟩) (by simp) fun _ => ⟨w, rfl, hcw.1, ?_, fun i hi => ?_⟩
              · rw [← hst]
                refine ValTy.move hok (fun xs hxs c hc => ?_) hvw
                obtain ⟨vl, el, hvl, _⟩ := (hchk.result t hrt).2 xs hxs
                obtain ⟨vl', hvl', _⟩ := ha.2.1.lookup ha.1.nd hvl
                have : xs ≠ "result" := fun e => by subst e; rw [hrΓ'] at hvl'; cases hvl'
                rw [lookup_cons_ne this]; exact hc
              · show i ∈ s3.live
                refine hown.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ ?_))
                show i ∈ v.handles
                rw [← hhw]; exact hi
            · -- the finals
              obtain ⟨b, v', hb, hv', hwv⟩ := finOf Γ' { s3 with env := envA } _ ha.1 ha.2.1 hml q hq
              refine ⟨b, v', ?_, hv', hwv⟩
              obtain ⟨hqm, hmu⟩ := List.mem_filter.mp hq
              obtain ⟨vi, hvi, _⟩ := hml q hqm (by simpa using hmu)
              have : q.name ∉ pre.map Prod.fst := fun hm => by rw [hpreΓ _ hm] at hvi; cases hvi
              rw [henv, lookup_append_of_not_mem this]; exact hb
            · -- a returned handle has no `ensure` after it (finding #413)
              by_cases hth : t.hasHandle = true
              · right
                have := hens
                rw [hrt] at this
                simpa [hth] using this
              · exact .inl (handleOf_nil (WT.handles_nil hcw.1 (by simpa using hth)))
          · rename_i ht''; rw [hrt] at ht''; cases ht''
      | exit => exact (hB.1 rfl).elim
      | next => exact (hB.1 rfl).elim
      | panic p =>
          obtain ⟨Γ', ha⟩ := hB
          have hown := ha.1.own.trans ((ownedOf_end hPL ha.2.1 ha.2.2 ha.1.nd).append_right _)
          exact ⟨trivial, fun q _ => by rw [hUT _ Γ' _ _ ha.1 ha.2.1]; exact hown⟩
      | fatal => exact ⟨trivial, fun q h => by cases h⟩
      | fuel => exact ⟨trivial, fun q h => by cases h⟩
      | stuck m => exact hB.elim


/-- `CPost1N` is `CPost1I` at the caller's live set when no parameter is lent. -/
theorem CPost1I.ofN {p : Program} {fn : Fn} {vs : List Val} {s0 : St}
    {r : Except Signal (Option Val × List Val) × St}
    (hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false) (h : CPost1N p fn vs s0 r) :
    CPost1I p fn vs s0.live r := by
  obtain ⟨r, s'⟩ := r
  cases r with
  | ok rf =>
      obtain ⟨res, finals⟩ := rf
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine ⟨h1, h2, h3, h4, ?_⟩
      have hf := finals_handles_nil h3 fun q hq => hmh q (List.mem_filter.mp hq).1 (by simpa using (List.mem_filter.mp hq).2)
      rw [hf]; simpa using h5
  | error e =>
      refine ⟨h.1, fun q hq => ?_⟩
      rw [lentUnitsOf_nil p s'.env _ fun x hx => hmh x.1 (List.of_mem_zip hx).1]
      simpa using h.2 q hq

/-- `CPost1I` at the caller's live set is `CPost1N` when no parameter is lent. -/
theorem CPost1I.toN {p : Program} {fn : Fn} {vs : List Val} {s0 : St}
    {r : Except Signal (Option Val × List Val) × St}
    (hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false) (h : CPost1I p fn vs s0.live r) :
    CPost1N p fn vs s0 r := by
  obtain ⟨r, s'⟩ := r
  cases r with
  | ok rf =>
      obtain ⟨res, finals⟩ := rf
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine ⟨h1, h2, h3, h4, ?_⟩
      have hf := finals_handles_nil h3 fun q hq => hmh q (List.mem_filter.mp hq).1 (by simpa using (List.mem_filter.mp hq).2)
      rw [hf] at h5; simpa using h5
  | error e =>
      refine ⟨h.1, fun q hq => ?_⟩
      have := h.2 q hq
      rw [lentUnitsOf_nil p s'.env _ fun x hx => hmh x.1 (List.of_mem_zip hx).1] at this
      simpa using this

/-- **`StackExhausted` releases the lent arguments** (#811): with no stack headroom, `stackMut`
releases the units of the lent arguments (`lentUnitsOf` of an empty frame, whose handles are
`lentH`, `lentUnitsOf_unbound`) during the unwind (R-15-CAT-8, R-15-WITH-14), so the panic ends
with the live set `L`; otherwise it leaves the state, and with no headroom the function lends
nothing. -/
theorem stackMut_ok1 {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {fn : Fn} {vs : List Val}
    (s : St) {L : List HandleId} (hlen : fn.params.length = vs.length)
    (hL : (lentH fn.params vs ++ L).Perm s.live)
    (ihR : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true →
      StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx call))
    (hse : s.stack = 0 → fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true →
      (∀ u ∈ lentUnitsOf cx.prog [] (fn.params.zip vs), UnitOK cx.prog u) ∧ OwnInv s) :
    Hoare (· = s) (stackMut cx call fn vs)
      (fun _ t => t = s ∧ (s.stack = 0 → fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false))
      (fun e t => ESig e ∧ ∀ q, e = .panic q → t.live.Perm L) := by
  unfold stackMut
  split
  · rename_i hany
    refine Hoare.bind' Hoare.get' fun st => ?_
    refine Hoare.intro fun s1 ⟨h1, h2⟩ => ?_
    subst h1; subst h2
    split
    · rename_i hz
      obtain ⟨hU, ho⟩ := hse hz hany
      have hH : (lentUnitsOf cx.prog [] (fn.params.zip vs)).flatMap RelUnit.handles = lentH fn.params vs := by
        rw [lentUnitsOf_unbound _ _ _ (fun _ _ => rfl), List.map_fst_zip (Nat.le_of_eq hlen),
          List.map_snd_zip (Nat.le_of_eq hlen.symm)]
      have hnd : ((lentUnitsOf cx.prog [] (fn.params.zip vs)).flatMap RelUnit.handles).Nodup := by
        rw [hH]; exact (List.nodup_append.mp (hL.nodup_iff.mpr ho.nodup)).1
      have hl : ∀ i ∈ (lentUnitsOf cx.prog [] (fn.params.zip vs)).flatMap RelUnit.handles, i ∈ st.live :=
        fun i hi => hL.mem_iff.mp (List.mem_append_left _ (hH ▸ hi))
      refine Hoare.bind' (Hoare.conseq (releaseUnwind_liveG (ihR hany) hU hnd hl ho) (fun _ h => h)
        (fun _ _ h => h) (fun e _ h => (show ESig e ∧ _ from ?_))) fun q => Hoare.throw' fun t hR => ?_
      · rcases h with rfl | rfl
        · exact ⟨trivial, fun _ h => by cases h⟩
        · exact ⟨trivial, fun _ h => by cases h⟩
      · refine ⟨trivial, fun _ _ => ?_⟩
        rw [hH] at hR
        exact (List.perm_append_left_iff _).mp (hR.2.1.symm.trans hL.symm)
    · rename_i hz
      exact Hoare.pure' fun _ h => ⟨h, fun h' => absurd h' hz⟩
  · rename_i hany
    exact Hoare.pure' fun _ h => ⟨h, fun _ => by simpa using hany⟩

/-- **The caller's frame is restored, with the loan accounting** (#811 step 3e(2)). The inside of the
call meets `CPost1I` over the frame's start `L` (the caller's live set less the lent handles `hL`);
on a panic of a function with a lent parameter `unwindMut` releases the lent units of the panic
state (`lentUnwind_ok1`), fit for their release step (`ihR`, `UnitOK`) in a consistent owner table,
so the call ends in `CPost1`. A call with no stack headroom raises `StackExhausted` before any
parameter is bound (R-15-CAT-8) and `stackMut` releases the lent arguments (`stackMut_ok1`): `hse`
asks that their units are fit for their release step in a consistent owner table. -/
theorem callFn_wrap1 {cx : Ctx} {n : Nat} {fn : Fn} {vs : List Val} (s : St) (hlen : fn.params.length = vs.length)
    {L : List HandleId} (hL : (lentH fn.params vs ++ L).Perm s.live)
    (hse : s.stack = 0 → fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true →
      (∀ u ∈ lentUnitsOf cx.prog [] (fn.params.zip vs), UnitOK cx.prog u) ∧ OwnInv s)
    (ihR : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true →
      StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (hin : s.stack ≠ 0 →
      CPost1I cx.prog fn vs L ((ExceptT.run (callInner cx n fn vs)).run { s with env := [], stack := s.stack - 1 }) ∧
      (fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true → ∀ q,
        ((ExceptT.run (callInner cx n fn vs)).run { s with env := [], stack := s.stack - 1 }).1 = .error (.panic q) →
        (∀ u ∈ lentUnitsOf cx.prog ((ExceptT.run (callInner cx n fn vs)).run
            { s with env := [], stack := s.stack - 1 }).2.env (fn.params.zip vs), UnitOK cx.prog u) ∧
        OwnInv ((ExceptT.run (callInner cx n fn vs)).run { s with env := [], stack := s.stack - 1 }).2)) :
    CPost1 cx.prog fn vs s ((ExceptT.run (callFn cx (n + 1) fn vs)).run s) := by
  have H : Hoare (· = s) (callFn cx (n + 1) fn vs) (fun rf s' => CPost1 cx.prog fn vs s (.ok rf, s'))
      (fun e s' => CPost1 cx.prog fn vs s (.error e, s')) := by
    rw [callFn_eq]
    dsimp only
    split
    · rename_i hl; simp [hlen] at hl
    refine Hoare.bind' (Hoare.conseq (stackMut_ok1 s hlen hL ihR hse) (fun _ h => h) (fun _ _ h => h)
      (fun _ _ h => ⟨h.1, fun q hq => ((h.2 q hq).append_left _).trans hL⟩)) fun _ => ?_
    refine Hoare.frameCall' (fun s0 h0 hst => ?_) (fun _ h hz => by
      obtain ⟨rfl, hn⟩ := h
      have hl0 : lentH fn.params vs = [] := lentH_nil_of fun q hq => by
        have := (List.any_eq_false.mp (hn hz)) q hq
        simpa [Param.lent] using this
      exact ⟨by simp [ESig], fun _ _ => by rw [hl0]; exact .refl _⟩)
    obtain ⟨h0, -⟩ := h0
    subst h0
    have hx := hoare_of_tpost (P := fun r => CPost1I cx.prog fn vs L r ∧
      (fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true → ∀ q, r.1 = .error (.panic q) →
        (∀ u ∈ lentUnitsOf cx.prog r.2.env (fn.params.zip vs), UnitOK cx.prog u) ∧ OwnInv r.2)) (hin hst)
    refine Hoare.conseq (Q := fun a t => CPost1I cx.prog fn vs L (.ok a, t))
      (E := fun e t => ESig e ∧ ∀ q, e = .panic q → t.live.Perm L) ?_ (fun _ h => h)
      (fun a t h => by
        obtain ⟨res, finals⟩ := a
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, CPost1I.live_ok hL h⟩)
      (fun e t h => ⟨h.1, fun q hq => ((h.2 q hq).append_left _).trans hL⟩)
    unfold unwindMut
    split
    · rename_i hany
      refine Hoare.bind' (Hoare.attempt' (Q := fun r t => match r with
          | .ok a => CPost1I cx.prog fn vs L (.ok a, t)
          | .error e => CPost1I cx.prog fn vs L (.error e, t) ∧ ∀ q, e = .panic q →
              (∀ u ∈ lentUnitsOf cx.prog t.env (fn.params.zip vs), UnitOK cx.prog u) ∧ OwnInv t)
        (Hoare.conseq hx (fun _ h => h) (fun _ _ h => h.1) (fun e t h => ⟨h.1, fun q hq => h.2 hany q (by simp [hq])⟩)))
        fun r => ?_
      cases r with
      | ok a => exact Hoare.pure' fun _ h => h
      | error e =>
          cases e with
          | panic p =>
              refine Hoare.intro fun t ⟨hC, hF⟩ => ?_
              obtain ⟨hU, ho⟩ := hF p rfl
              have hP := hC.2 p rfl
              have hnd : ((lentUnitsOf cx.prog t.env (fn.params.zip vs)).flatMap RelUnit.handles).Nodup :=
                (List.nodup_append.mp (hP.nodup_iff.mp ho.nodup)).1
              have hlv : ∀ i ∈ (lentUnitsOf cx.prog t.env (fn.params.zip vs)).flatMap RelUnit.handles, i ∈ t.live :=
                fun i hi => hP.mem_iff.mpr (List.mem_append_left _ hi)
              refine Hoare.conseq (lentUnwind_ok1 (ihR hany) (fn.params.zip vs) p t hU hnd hlv ho)
                (fun _ h => h) (fun _ _ h => h.elim) (fun e t' h => ?_)
              rcases h with (rfl | rfl) | ⟨⟨q, rfl⟩, hR⟩
              · exact ⟨trivial, fun _ h => by cases h⟩
              · exact ⟨trivial, fun _ h => by cases h⟩
              · exact ⟨trivial, fun _ _ => (List.perm_append_left_iff _).mp (hR.2.1.symm.trans hP)⟩
          | _ => exact Hoare.throw' fun _ h => ⟨h.1.1, fun _ hq => by cases hq⟩
    · rename_i hany
      have hn : ∀ x ∈ fn.params.zip vs, x.1.isMutable = true → x.1.ty.hasHandle = false := fun x hx hm => by
        have := (List.any_eq_false.mp (Bool.of_not_eq_true hany)) x.1 (List.of_mem_zip hx).1
        simpa [hm] using this
      refine Hoare.conseq hx (fun _ h => h) (fun _ _ h => h.1) (fun e t h => ⟨h.1.1, fun q hq => ?_⟩)
      have := h.1.2 q hq
      rwa [lentUnitsOf_nil _ _ _ hn, List.flatMap_nil, List.nil_append] at this
  exact tpost_of_hoare' H
where
  tpost_of_hoare' {x : M (Option Val × List Val)} {P : Except Signal (Option Val × List Val) × St → Prop}
      (h : Hoare (· = s) x (fun a s' => P (.ok a, s')) (fun e s' => P (.error e, s'))) :
      P ((ExceptT.run x).run s) := run_hoare h (fun _ _ h => h) (fun _ _ h => h)

/-- **The inside of a call without a lent parameter is never stuck** (#811 step 3a), stated with
the loan-aware postcondition `CPost1I` over the frame's start `L = s.live`. -/
theorem callInner_ok1 (G : GlobalOK1 cx) (ihE : ExprOK1 cx n) (ihB : BlockOK1 cx n) {fn : Fn} {vs : List Val}
    {s : St} (hfind : cx.prog.fns.find? (·.name == fn.name) = some fn) (hrel : fn.releases = none)
    (hlen : fn.params.length = vs.length)
    (hwt : All2 (fun (q : Param) v => WT cx.prog q.ty v) fn.params vs) (hpa : PosArgs fn vs)
    (hlv : ∀ v ∈ vs, ∀ i ∈ v.handles, i ∈ s.live) (ho : OwnInv s) (hnl : ∀ q ∈ fn.params, q.lent = false) :
    CPost1I cx.prog fn vs s.live
      ((ExceptT.run (callInner cx n fn vs)).run { s with env := [], stack := s.stack - 1 }) :=
  callInner_okN G ihE ihB hfind hrel hlen hwt hpa hlv ho hnl

/-- **A lent parameter stays an owner of a conformed value of its type** (#811 step 3a): at any
point of the body (`TInvN` over an `Ext` of the parameter view, for any kills, so at the points of
`AtP` and the panic points of `AtPP`), the role of a lent parameter is still `withOwner` (`Ext`
keeps roles; `Check` never moves, releases or rebinds it, `FnCx.lentParam`), so its binding, while
it holds a value, holds one of the parameter's type that `with` bound (`BindOK.wt`, `BindOK.conf`).
The lent arguments are of their types and conformed, so the unwind units of the frame are fit for
their release step (`lentUnitsOf_ok`). The environment `E` may have names in front of the frame's
(a `move` destination) that are no parameter's. -/
theorem lentUnits_okAt {p : Program} {fn : Fn} {vs : List Val} {Γp Γ' : Env} {K : Kills} {sT : St}
    {L' : List HandleId} (E : List (String × Binding)) (hP : ParamsΓL fn.params [] Γp)
    (hnodup : (pnames fn.params).Nodup) (hT : TInvN p Γ' sT L') (hext : Ext K Γp Γ')
    (hE : ∀ q ∈ fn.params, E.lookup q.name = sT.env.lookup q.name)
    (hR : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = true → relTyOk p q.ty = true)
    (hA : ∀ q v, (q, v) ∈ fn.params.zip vs → q.lent = true → WT p q.ty v ∧ Conformed q.ty v) :
    ∀ u ∈ lentUnitsOf p E (fn.params.zip vs), UnitOK p u := by
  refine lentUnitsOf_ok E _ (fun qv hqv => hR qv.1 (List.of_mem_zip hqv).1)
    (fun qv hqv hl => hA qv.1 qv.2 hqv hl) (fun qv hqv hl b w hb hw => ?_)
  have hq := (List.of_mem_zip hqv).1
  have hl0 := (paramsΓL_lookup' hP hnodup qv.1 hq).1
  obtain ⟨vi', hl', _, ht, hro, _⟩ := hext.lookup hT.nd hl0
  simp only at ht hro
  have hrw : vi'.role = .withOwner := by rw [hro]; simp [roleOfL, hl]
  rw [hE _ hq] at hb
  have hB := hT.bind _ vi' b hl' hb
  rw [← ht]
  exact ⟨hB.wt (.inr (by rw [hrw]; exact fun h => Role.noConfusion h)) w hw, hB.conf hrw w hw⟩

/-- **The inside of a call with loans** (#811 step 2): over `checkFn_specL` (`ParamsΓL`), the frame
starts at `lentH ++ L ~ s.live` and the arguments not lent hold handles of `L`; a lent parameter is
the owner (`withOwner`) of its handles for the call, admitted only with `lendHandles` on. -/
theorem callInner_okLent (G : GlobalOK1 cx) (ihE : ExprOK1 cx n) (ihB : BlockOK1 cx n) {fn : Fn} {vs : List Val}
    {s : St} {L : List HandleId} (hfind : cx.prog.fns.find? (·.name == fn.name) = some fn) (hrel : fn.releases = none)
    (hlen : fn.params.length = vs.length)
    (hwt : All2 (fun (q : Param) v => WT cx.prog q.ty v) fn.params vs) (hpa : PosArgs fn vs)
    (hL : (lentH fn.params vs ++ L).Perm s.live)
    (hlvL : ∀ q v, (q, v) ∈ fn.params.zip vs → q.lent = false → ∀ i ∈ v.handles, i ∈ L) (ho : OwnInv s)
    (hcA : ∀ q v, (q, v) ∈ fn.params.zip vs → q.lent = true → Conformed q.ty v) :
    CPost1IL cx.prog fn vs L
      ((ExceptT.run (callInner cx n fn vs)).run { s with env := [], stack := s.stack - 1 }) := by
  have hcf := G.fnChecked fn (List.mem_of_find?_eq_some hfind) hrel
  -- the lent units of a frame whose parameters are bound are what its lent parameters hold
  have hUo : ∀ env : List (String × Binding), (∀ q ∈ fn.params, (env.lookup q.name).isSome) →
      (lentUnitsOf cx.prog env (fn.params.zip vs)).flatMap RelUnit.handles = lentOwned env fn.params := by
    intro env hb
    rw [lentUnitsOf_boundM cx.prog env _ fun x hx _ => hb x.1 (List.of_mem_zip hx).1,
      List.map_fst_zip (by omega)]
  obtain ⟨Γp, hchk⟩ := checkFn_specL hcf
  obtain ⟨u0, hhead⟩ := checkFn_head hcf
  obtain ⟨_, hnres, hens, _⟩ := checkFnHead_ok hhead
  have hP := hchk.params
  -- a lent parameter is admitted only with `lendHandles` on
  have hon : ∀ q ∈ fn.params, q.lent = true → lendHandles = true := fun _ _ _ => rfl
  have hnodup : (pnames fn.params).Nodup := hchk.names
  -- the unwind units of any point of the body are fit for their release step (`lentUnits_okAt`)
  have hUat : ∀ (K : Kills) (Γ' : Env) (sT : St) (L' : List HandleId) (E : List (String × Binding)),
      TInvN cx.prog Γ' sT L' → Ext K Γp Γ' → (∀ q ∈ fn.params, E.lookup q.name = sT.env.lookup q.name) →
      ∀ u ∈ lentUnitsOf cx.prog E (fn.params.zip vs), UnitOK cx.prog u :=
    fun K Γ' sT L' E hT hext hE => lentUnits_okAt E hP hnodup hT hext hE
      (fun q hq hm hh => G.relLent fn (List.mem_of_find?_eq_some hfind) q hq hm hh)
      (fun q v hm hl => ⟨all2_of_mem_zip hwt q v hm, hcA q v hm hl⟩)
  have hndΓ : NDE Γp := paramsΓL_nde hP (by simpa using hnodup)
  obtain ⟨rb, hcb, hrbs⟩ := hchk.body
  have hnr : ∀ q ∈ fn.params, q.name ≠ "result" := fun q hq e => by
    have := List.any_eq_false.mp hnres q hq; simp [e] at this
  have hnames := pnames_names hnodup
  have hpΓ : ∀ (K : Kills) (Γ' : Env), Ext K Γp Γ' → NDE Γ' → ∀ q ∈ fn.params, (Γ'.lookup q.name).isSome :=
    fun K Γ' hext hnd q hq => isSome_ext hext hnd (by rw [(paramsΓL_lookup' hP hnodup q hq).1]; rfl)
  have hUT : ∀ (K : Kills) (Γ' : Env) (sT : St) (L' : List HandleId), TInvN cx.prog Γ' sT L' → Ext K Γp Γ' →
      (lentUnitsOf cx.prog sT.env (fn.params.zip vs)).flatMap RelUnit.handles = lentOwned sT.env fn.params :=
    fun K Γ' sT L' hT hext => hUo sT.env fun q hq => by
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hpΓ K Γ' hext hT.nd q hq)
      obtain ⟨b, hb⟩ := hT.inEnv hvi
      rw [hb]; rfl
  have hlp : ∀ y ∈ loanedIn fn.body, ∀ vi, Γp.lookup y = some vi → vi.role = .plain ∨ vi.role = .withOwner :=
    fun y hy vi hl => (checkBlock_loaned_role hcb hndΓ hy hl).imp id And.left
  -- positions of the arguments, by name
  have hposA : ∀ q v l, (q, v) ∈ fn.params.zip vs → q.ty.positionList? = some l →
      ∃ ls, (argMap fn.params vs).lookup l = some (.list ls) ∧ PosIn q.ty v ls := by
    intro q v l hm hl
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_zip_eq_some] at hi
    obtain ⟨j, q', ls, hqj, hqn, hvj, hpin⟩ := hpa i q l v hi.1 hl hi.2
    refine ⟨ls, ?_, hpin⟩
    rw [← hqn]
    exact argMap_lookup hlen hnames (List.mem_of_getElem? (zip_getElem? hqj hvj))
  unfold callInner
  dsimp only
  rw [bindParams_eq, bind_assoc]
  -- the parameters
  have hPL : ParamsΓL fn.params [] Γp := hP
  have hbp := bp1 (p := cx.prog) (L := L) (argMap fn.params vs) fn.params vs [] Γp
    { s with env := [], stack := s.stack - 1 }
    hlen hwt ((TInvN.empty (s := { s with stack := s.stack - 1 }) ho).permL hL.symm)
    (by simpa using hnodup) hPL
    (fun _ _ h => by simp at h) (fun _ _ _ _ h => by simp at h) hnr
    hlvL
    (fun q v h => argMap_lookup hlen hnames h)
    (fun q hq => argMap_none hlen (fun q' hq' => name_ne_old hnodup q hq q' hq'))
    hposA (fun l ls _ h => by simp at h)
    (fun q hq hm hh => G.relLent fn (List.mem_of_find?_eq_some hfind) q hq hm hh)
    hcA
  refine run_bind_cases (fun _ s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · have := hbp _ rfl
    rw [h1] at this
    obtain ⟨rfl, hl, hU, -, hUU, hos⟩ := this
    exact ⟨⟨trivial, fun q _ => by rw [hU, hl]; exact hL.symm⟩, fun q _ => ⟨hUU, hos⟩⟩
  have := hbp _ rfl
  rw [h1] at this
  obtain ⟨hT1, hl1, hK1⟩ := this
  rw [pure_bind]
  -- `require`
  have hR := checks_ok1 "require is not Boolean" ihE (fc := { prog := cx.prog, fn := fn }) rfl fn.require s1
    hT1.einv hchk.require
  refine run_bind_cases (fun _ s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · erw [h2] at hR
    refine ⟨⟨hR.1, fun q hq => (hR.2.1 q hq).trans ?_⟩, fun q _ =>
      ⟨by rw [hR.2.2.1]; exact hUat (Kof fn.body) Γp s1 L s1.env hT1 (Ext.refl _ _) (fun _ _ => rfl), hR.2.2.2⟩⟩
    rw [hR.2.2.1, hUT (Kof fn.body) Γp s1 L hT1 (Ext.refl _ _)]
    exact hT1.own.trans ((ownedOf_end hPL (Ext.refl (Kof fn.body) Γp) (NoOwnerPushed.refl _) hT1.nd).append_right _)
  erw [h2] at hR
  obtain ⟨he2, hl2, ho2⟩ := hR
  have hT2 : TInvN cx.prog Γp s2 L := hT1.step he2 hl2 ho2
  -- the body
  have hres' : ResIn { prog := cx.prog, fn := fn } Γp :=
    ⟨fun t ht => ⟨(hchk.result t ht).1, fun xs hxs => by
        obtain ⟨vl, el, h, _⟩ := (hchk.result t ht).2 xs hxs; rw [h]; rfl⟩,
      fun q hq => by rw [(paramsΓL_lookup' hP hnodup q hq).1]; rfl,
      fun q hq hm vi hl => by
        rw [(paramsΓL_lookup' hP hnodup q hq).1] at hl; cases hl
        rcases (paramsΓL_mut hP q hq hm).1 with h | h
        · exact .inl h
        · refine .inr ⟨h, ?_⟩
          have hl := roleOfL_owner h
          unfold FnCx.lentParam; rw [hon q hq hl, Bool.true_and, List.any_eq_true]
          exact ⟨q, hq, by unfold Param.lent at hl; simpa using hl⟩,
      fun t ht => G.relRes fn (List.mem_of_find?_eq_some hfind) t ht⟩
  have hB := ihB { prog := cx.prog, fn := fn } Γp s2 L fn.body rb rfl hT2 hres' hcb
  have hFr := (frameAt cx n).block (assignedIn fn.body) fn.body (fun _ h => h) s2.env s2 (Frame.refl _ hT2.ndEnv)
  refine run_bind_cases (fun q s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · rw [attempt_run] at h3; cases h3
  rw [attempt_run] at h3
  revert hB hFr h3
  generalize (ExceptT.run (execBlock cx n fn.body)).run s2 = pr
  obtain ⟨qb, sb⟩ := pr
  intro hB hFr h3
  have hq : q = qb := by have := congrArg Prod.fst h3; simp only at this; cases this; rfl
  have hs3 : s3 = sb := (congrArg Prod.snd h3).symm
  subst hq; subst hs3
  have hFr' : Frame (assignedIn fn.body) s2.env s3.env := by cases q <;> exact hFr
  -- the finals, from a point of the body where every `mutable` parameter is live
  have finOf : ∀ (Γ' : Env) (sT : St) (L' : List HandleId), TInvN cx.prog Γ' sT L' →
      Ext (Kof fn.body) Γp Γ' → MutLive fn Γ' →
      ∀ q ∈ fn.params.filter (·.isMutable), ∃ b v, sT.env.lookup q.name = some b ∧ b.val = some v ∧
        (WT cx.prog q.ty v ∧ (q.lent = true → Conformed q.ty v)) := by
    intro Γ' sT L' hT hext hml q hq
    obtain ⟨hqm, hmu⟩ := List.mem_filter.mp hq
    obtain ⟨vi, hvi, hvd⟩ := hml q hqm (by simpa using hmu)
    obtain ⟨vi', hl', _, ht, hro, _⟩ := hext.lookup hT.nd (paramsΓL_lookup' hP hnodup q hqm).1
    rw [hvi] at hl'; cases hl'
    simp only at ht
    obtain ⟨b, hb⟩ := hT.inEnv hvi
    have hB := hT.bind q.name vi b hvi hb
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB.live hvd)
    refine ⟨b, v, hb, hv, by rw [← ht]; exact hB.wt (.inl hvd) v hv, fun hl => ?_⟩
    simp only at hro
    rw [← ht]; exact hB.conf (by rw [hro]; simp [roleOfL, hl]) v hv
  cases q with
  | ok u =>
      obtain ⟨Γ', hrb, ha⟩ := hB
      have hres0 : fn.result = none := hrbs (by rw [hrb]; rfl)
      have hml : MutLive fn Γ' := mutablesLive_ok (hchk.fall Γ' (hrb ▸ hcb))
      have hown := ha.1.own.trans ((ownedOf_end hPL ha.2.1 ha.2.2 ha.1.nd).append_right _)
      cases u
      dsimp only
      split
      · rw [pure_bind]
        refine endPhase_ok1 (res := none) (Γe := ensureEnv fn Γp) ihE (by simp [hres0]) (fun _ h => by cases h)
          (fun _ h => by cases h) ?_ hchk.ensure (finOf Γ' s3 L ha.1 ha.2.1 hml) hnr (.inl rfl)
          (fun _ _ _ h => by cases h) (by simp only [handleOf, List.nil_append]; exact hown) hlen
          (hUat _ Γ' s3 L s3.env ha.1 ha.2.1 (fun _ _ => rfl))
        show EInv1 cx.prog (ensureEnv fn Γp) s3
        unfold ensureEnv; rw [hres0]
        exact ha.1.einv.transfer (ensure_transferL hP ha.2.1 ha.1.nd hml hlp)
      · rename_i t' ht'; rw [hres0] at ht'; cases ht'
  | error e =>
      cases e with
      | ret v =>
          obtain ⟨t, Γ', pre, envA, hrt, hw, henv, _, hpre, ha, hvt, hml, hcfr⟩ := hB
          have hok := (hchk.result t hrt).1
          have hown := ha.1.own.trans ((ownedOf_end hPL ha.2.1 ha.2.2 ha.1.nd).append_right _)
          -- names of the parameter frame are not those of the move destination
          have hpreΓ : ∀ y ∈ pre.map Prod.fst, Γ'.lookup y = none := fun y hy => (hpre y hy).1
          have hqpre : ∀ q ∈ fn.params, q.name ∉ pre.map Prod.fst := fun q hq hm => by
            have := hpΓ _ Γ' ha.2.1 ha.1.nd q hq
            rw [hpreΓ _ hm] at this; cases this
          have hLA : lentOwned s3.env fn.params = lentOwned envA fn.params := by
            rw [henv]; exact lentOwned_append_of hqpre
          have hU3 : (lentUnitsOf cx.prog s3.env (fn.params.zip vs)).flatMap RelUnit.handles =
              lentOwned s3.env fn.params := hUo s3.env fun q hq => by
            have h1 := hUT _ Γ' _ _ ha.1 ha.2.1
            obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hpΓ _ Γ' ha.2.1 ha.1.nd q hq)
            obtain ⟨b, hb⟩ := ha.1.inEnv hvi
            rw [henv, lookup_append_of_not_mem (hqpre q hq)]
            simp only at hb; rw [hb]; rfl
          have hUr : ∀ u ∈ lentUnitsOf cx.prog s3.env (fn.params.zip vs), UnitOK cx.prog u :=
            hUat _ Γ' _ _ s3.env ha.1 ha.2.1 (fun q hq => by rw [henv, lookup_append_of_not_mem (hqpre q hq)])
          have hlistE : ∀ xs, t.positionList? = some xs → ∀ c, envA.lookup xs = some c →
              (pre ++ envA).lookup xs = some c := by
            intro xs hxs c hc
            obtain ⟨vl, el, hvl, _⟩ := (hchk.result t hrt).2 xs hxs
            obtain ⟨vl', hvl', _⟩ := ha.2.1.lookup ha.1.nd hvl
            have : xs ∉ pre.map Prod.fst := fun hm => by rw [hpreΓ xs hm] at hvl'; cases hvl'
            rw [lookup_append_of_not_mem this]; exact hc
          dsimp only
          split
          · rename_i t'' ht''
            rw [hrt] at ht''; cases ht''
            refine run_bind_cases (fun w s4 h4 => ?_) (fun e4 s4 h4 => ?_)
            rotate_left
            · -- a value that can fail its range check holds no handle (an owner's was bound by `with`)
              have hc := conform_ok (p := cx.prog) s3 hw s3 rfl
              rw [h4] at hc
              obtain ⟨rfl, rfl⟩ := hc
              refine ⟨⟨trivial, fun q _ => ?_⟩, fun q _ => ⟨hUr, ha.1.ownInv⟩⟩
              rw [hU3, hLA]
              rcases hcfr with hcf | hnv
              · rw [hcf s4] at h4; cases h4
              · rw [handleOf_nil (WT.handles_nil hw hnv), List.nil_append] at hown
                exact hown
            have hc := Hoare.and (Hoare.and (conform_ok (p := cx.prog) s3 hw) (conform_handles (p := cx.prog) s3 hw))
              (conform_idem (p := cx.prog) s3 hw) s3 rfl
            rw [h4] at hc
            obtain ⟨⟨⟨e4, hcw⟩, ⟨_, hhw⟩⟩, ⟨_, hiw⟩⟩ := hc
            subst s4
            have hvw : ValTy s3.env t w := by
              rw [henv]; exact ValTy.move hok hlistE (valTy_conf hok hcw hvt)
            refine run_bind_cases (fun _ s5 h5 => ?_) (fun e5 s5 h5 => ?_)
            rotate_left
            · have := checkPos_ok hvw s3 rfl; rw [h5] at this; exact this.elim
            have := checkPos_ok hvw s3 rfl
            rw [h5] at this
            subst s5
            rw [pure_bind]
            have hhv : handleOf (some w) = handleOf (some v) := hhw
            have hrnA : envA.lookup "result" = none := by
              have := ha.1.envNone ha.1.nores; exact this
            have hrn : s3.env.lookup "result" = none := by
              rw [henv, lookup_append_of_not_mem (fun hm => (hpre _ hm).2 rfl)]; exact hrnA
            refine endPhase_ok1 (res := some w) (Γe := ensureEnv fn Γp) ihE (by rw [hrt]; exact hcw.1) (fun w' hw' hnm => ?_)
              (fun _ _ => hrn) ?_ hchk.ensure (fun q hq => ?_) hnr ?_
              (fun t' w' ht' hw' => by rw [hrt] at ht'; cases ht'; cases hw'; exact hiw)
              (by rw [hhv, hLA]
                  simpa only [List.append_assoc] using hown.trans (List.perm_append_comm_assoc _ _ _)) hlen hUr
            · -- a position result lies within its list's argument
              cases hw'
              refine resPos_of hrt hvw fun q hposq ⟨p0, hp0, hpn⟩ b ws hb hbv => ?_
              obtain ⟨vl, el, hvl, hel⟩ := (hchk.result t hrt).2 q hposq
              have hp0l := (paramsΓL_lookup' hP hnodup p0 hp0).1
              rw [hpn, hvl] at hp0l; cases hp0l
              obtain ⟨i, hpi⟩ := List.mem_iff_getElem?.mp hp0
              have hlt : i < vs.length := by have := (List.getElem?_eq_some_iff.mp hpi).1; omega
              obtain ⟨vi, hvi⟩ : ∃ vi, vs[i]? = some vi := ⟨_, List.getElem?_eq_getElem hlt⟩
              have hwi := All2.getElem? (R := fun (q : Param) v => WT cx.prog q.ty v) hwt hpi hvi
              simp only at hel hwi
              rw [hel] at hwi
              obtain ⟨ls, rfl, _⟩ := hwi.list_inv
              have hA : (argMap fn.params vs).lookup q = some (.list ls) := by
                rw [← hpn]; exact argMap_lookup hlen hnames (List.mem_of_getElem? (zip_getElem? hpi hvi))
              obtain ⟨b0, ws0, hb0, hbv0, hlen0⟩ := hK1 q ls hA (by rw [hvl]; rfl)
              have hb0' : s2.env.lookup q = some b0 := by rw [he2]; exact hb0
              have hrelK : All2 (VRel (assignedIn fn.body)) s2.env (kept s2.env s3.env) := Frame.drop hFr'
              have hmem : q ∈ (kept s2.env s3.env).map Prod.fst := by
                rw [hrelK.vrel_names]; exact mem_names_of_lookup hb0'
              have hbk : (kept s2.env s3.env).lookup q = some b := by
                rw [← lookup_kept_of hFr'.2 hmem]; exact hb
              obtain ⟨b', hb', _, _, hv⟩ := All2.lookup_vrel hrelK hbk
              rw [hb0'] at hb'; cases hb'
              refine ⟨i, p0, ls, hpi, hpn, hvi, ?_⟩
              rcases hv with hv | hv | hv
              · rw [hbv, hbv0] at hv; cases hv; exact hlen0
              · rw [hbv] at hv; cases hv
              · exfalso
                have hpl := checkBlock_assigned_role hcb hndΓ hv hvl
                obtain ⟨q', hq', hc⟩ := paramsΓL_cls hP hvl
                rcases hc with ⟨_, he⟩ | ⟨_, he⟩
                · rcases hpl with hpl | ⟨_, hpl⟩ | ⟨hpl, _⟩
                  · have hm' := roleOfL_mut (.inl ((congrArg VarInfo.role he).symm.trans hpl))
                    have := List.any_eq_false.mp hnm q' hq'; simp [hm'] at this
                  · exact roleOfL_ne_borrower q' _ ((congrArg VarInfo.role he).symm.trans hpl)
                  · have hm' := roleOfL_mut (.inr ((congrArg VarInfo.role he).symm.trans hpl))
                    have := List.any_eq_false.mp hnm q' hq'; simp [hm'] at this
                · rcases hpl with hpl | ⟨_, hpl⟩ | ⟨hpl, _⟩ <;>
                    (have := (congrArg VarInfo.role he).symm.trans hpl; cases this)
            · -- `ensure`'s view, with `result`
              have hEe : ensureEnv fn Γp = ("result", ⟨t, .readOnly, false⟩) :: killPositions Γp (lengthChangedIn fn.body) := by
                unfold ensureEnv; rw [hrt]
              show EInv1 cx.prog (ensureEnv fn Γp) { s3 with env := ("result", ⟨none, some w⟩) :: s3.env }
              rw [hEe]
              have hrΓ' : Γ'.lookup "result" = none := ha.1.nores
              have E0 := ha.1.einv_pre (pre := ("result", ⟨none, some w⟩) :: pre) (fun y hy => by
                simp only [List.map_cons, List.mem_cons] at hy
                rcases hy with rfl | hy
                · exact hrΓ'
                · exact hpreΓ y hy)
              have E1 := E0.transfer (ensure_transferL hP ha.2.1 ha.1.nd hml hlp)
              have hst : ({ s3 with env := ("result", ⟨none, some w⟩) :: s3.env } : St) =
                  { { s3 with env := envA } with env := (("result", ⟨none, some w⟩) :: pre) ++ envA } := by
                rw [henv]; rfl
              rw [hst]
              refine E1.consΓ (b := ⟨none, some w⟩) (by simp) fun _ => ⟨w, rfl, hcw.1, ?_, fun i hi => ?_⟩
              · rw [← hst]
                refine ValTy.move hok (fun xs hxs c hc => ?_) hvw
                obtain ⟨vl, el, hvl, _⟩ := (hchk.result t hrt).2 xs hxs
                obtain ⟨vl', hvl', _⟩ := ha.2.1.lookup ha.1.nd hvl
                have : xs ≠ "result" := fun e => by subst e; rw [hrΓ'] at hvl'; cases hvl'
                rw [lookup_cons_ne this]; exact hc
              · show i ∈ s3.live
                refine hown.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ ?_))
                show i ∈ v.handles
                rw [← hhw]; exact hi
            · -- the finals
              obtain ⟨b, v', hb, hv', hwv⟩ := finOf Γ' { s3 with env := envA } _ ha.1 ha.2.1 hml q hq
              refine ⟨b, v', ?_, hv', hwv⟩
              obtain ⟨hqm, hmu⟩ := List.mem_filter.mp hq
              obtain ⟨vi, hvi, _⟩ := hml q hqm (by simpa using hmu)
              have : q.name ∉ pre.map Prod.fst := fun hm => by rw [hpreΓ _ hm] at hvi; cases hvi
              rw [henv, lookup_append_of_not_mem this]; exact hb
            · -- a returned handle has no `ensure` after it (finding #413)
              by_cases hth : t.hasHandle = true
              · right
                have := hens
                rw [hrt] at this
                simpa [hth] using this
              · exact .inl (handleOf_nil (WT.handles_nil hcw.1 (by simpa using hth)))
          · rename_i ht''; rw [hrt] at ht''; cases ht''
      | exit => exact (hB.1 rfl).elim
      | next => exact (hB.1 rfl).elim
      | panic p =>
          obtain ⟨Γ', ha⟩ := hB
          have hown := ha.1.own.trans ((ownedOf_end hPL ha.2.1 ha.2.2 ha.1.nd).append_right _)
          exact ⟨⟨trivial, fun q _ => by rw [hUT _ Γ' _ _ ha.1 ha.2.1]; exact hown⟩,
            fun q _ => ⟨hUat _ Γ' s3 _ s3.env ha.1 ha.2.1 (fun _ _ => rfl), ha.1.ownInv⟩⟩
      | fatal => exact ⟨⟨trivial, fun q h => by cases h⟩, fun q h => by
          have h' : (Except.error Signal.fatal : Except Signal (Option Val × List Val)) = .error (.panic q) := h
          cases h'⟩
      | fuel => exact ⟨⟨trivial, fun q h => by cases h⟩, fun q h => by
          have h' : (Except.error Signal.fuel : Except Signal (Option Val × List Val)) = .error (.panic q) := h
          cases h'⟩
      | stuck m => exact hB.elim

/-- **The lent units of a bound frame release `lentOwned`** (#811 step 1e): when every parameter
is bound, the handles of `lentUnitsOf` are those the lent parameters hold (`relUnits_handles`). -/
theorem lentUnitsOf_bound (p : Program) (env : List (String × Binding)) :
    ∀ ps : List (Param × Val), (∀ x ∈ ps, (env.lookup x.1.name).isSome) →
      (lentUnitsOf p env ps).flatMap RelUnit.handles = lentOwned env (ps.map Prod.fst)
  | [], _ => by simp [lentUnitsOf, lentOwned]
  | (q, v) :: qs, h => by
      have ih := lentUnitsOf_bound p env qs fun x hx => h x (.tail _ hx)
      have hq := h (q, v) (.head _)
      unfold lentUnitsOf
      rw [List.flatMap_append, ih]
      unfold lentOwned
      simp only [List.map_cons, List.flatMap_cons]
      congr 1
      unfold Param.lent
      cases hl : (q.isMutable && q.ty.hasHandle)
      · simp
      · simp only [if_true]
        match he : env.lookup q.name with
        | some ⟨_, some w⟩ => exact relUnits_handles p w
        | some ⟨_, none⟩ => rfl
        | none => simp [he] at hq

/-- `lentUnitsOf` distributes over a split of the parameter list. -/
theorem lentUnitsOf_append (p : Program) (env : List (String × Binding)) :
    ∀ a b : List (Param × Val), lentUnitsOf p env (a ++ b) = lentUnitsOf p env a ++ lentUnitsOf p env b
  | [], _ => by simp [lentUnitsOf]
  | (q, v) :: qs, b => by
      simp only [List.cons_append, lentUnitsOf, lentUnitsOf_append p env qs b, List.append_assoc]

/-- **The lent units of a partly bound frame** (#811 step 1e, a panic inside `bp1`): the bound
prefix releases what its lent parameters hold (`lentOwned`), the unbound rest its lent arguments
(`lentH`). -/
theorem lentUnitsOf_mixed (p : Program) (env : List (String × Binding)) (pre post : List (Param × Val))
    (hb : ∀ x ∈ pre, (env.lookup x.1.name).isSome) (hu : ∀ x ∈ post, env.lookup x.1.name = none) :
    (lentUnitsOf p env (pre ++ post)).flatMap RelUnit.handles =
      lentOwned env (pre.map Prod.fst) ++ lentH (post.map Prod.fst) (post.map Prod.snd) := by
  rw [lentUnitsOf_append, List.flatMap_append, lentUnitsOf_bound p env pre hb,
    lentUnitsOf_unbound p env post hu]

end call

end Core
