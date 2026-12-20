/-
Featherweight Brava — the owner accounting of a loan of a handle-carrying value (#811 stage 2;
R-00-MUTABLE-9, R-00-MUTABLE-20, R-15-WITH-16, R-15-WITH-17, R-15-WITH-24).

A `with mutable` owner `x` of a `Releasable` value lent to a `mutable` parameter stays the owner
across the call: the callee may put, remove or release entries of the lent value, and on return
the final value comes back to `x` (copy-back). The handles the callee released or created are
accounted by the change of the live set: `v.handles ++ live' ~ v'.handles ++ live`, where `v` is
the lent value and `v'` the returned one. Nobody borrows from `x` during the call
(`Env.lentFrom Γ x = false`, R-15-WITH-17), so no surviving borrower aliases a released entry.

Proven here: `ownedOf_swap` (replacing an owner's value swaps its handles in `ownedOf`),
`TInvB.loanBack` and `TInvN.loanBack` (the copy-back keeps the invariant at the same `L`: the
lender keeps ownership, and the callee's mutations and releases of entries are accounted).
The callee-side frame (its `mutable` parameter as an owner of the lent handles) and `Check`'s
acceptance of such loans are stages 3–4 of #811 (rationale 27 §8).
-/
import Featherweight.T1Map

namespace Core

open Core.Proof

/-- **Replacing an owner's value swaps its handles in `ownedOf`.** -/
theorem ownedOf_swap {env : List (String × Binding)} {m : String} {v v' : Val} {b : Binding}
    (hb : env.lookup m = some b) (hv : b.val = some v) :
    ∀ {Γ : Env}, NDE Γ → ∀ {vi : VarInfo}, Γ.lookup m = some vi → vi.role = .withOwner →
      (v'.handles ++ ownedOf Γ env).Perm
        (v.handles ++ ownedOf Γ (updateEnv m (fun b => { b with val := some v' }) env))
  | [], _, _, hl, _ => by simp at hl
  | (y, a) :: Γ, hnd, vi, hl, hr => by
      rw [ownerItem_toList, ownerItem_toList]
      have hnd' : NDE Γ := (List.nodup_cons.mp hnd).2
      by_cases hy : m = y
      · subst hy
        simp at hl; subst hl
        have hnot : m ∉ Γ.map Prod.fst := (List.nodup_cons.mp hnd).1
        have hc : ownedOf Γ (updateEnv m (fun b => { b with val := some v' }) env) = ownedOf Γ env :=
          ownedOf_congr fun z hz => lookup_update_ne (fun e => hnot (e ▸ hz))
        rw [hc]
        obtain ⟨bt, bv⟩ := b
        simp only at hv; subst hv
        simp only [ownerItem, hr, ↓reduceIte, hb, lookup_update_self hb]
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      · rw [lookup_cons_ne hy] at hl
        have ih := ownedOf_swap (v' := v') hb hv hnd' hl hr
        have hi : ownerItem (updateEnv m (fun b => { b with val := some v' }) env) (y, a) =
            ownerItem env (y, a) := by
          unfold ownerItem; simp only [lookup_update_ne (Ne.symm hy)]
        rw [hi]
        have e1 : (v'.handles ++ (ownerItem env (y, a) ++ ownedOf Γ env)).Perm
            (ownerItem env (y, a) ++ (v'.handles ++ ownedOf Γ env)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        refine e1.trans ((ih.append_left _).trans ?_)
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _

/-- The owner invariant without its `OwnInv` field: what the copy-back of several loans keeps at
the intermediate states of its accounting, whose live sets are not those of a run (#811). -/
structure TInvR (p : Program) (Γ : Env) (s : St) (L : List HandleId) : Prop where
  nd : NDE Γ
  names : s.env.map Prod.fst = Γ.map Prod.fst
  nores : Γ.lookup "result" = none
  bind : ∀ x vi b, Γ.lookup x = some vi → s.env.lookup x = some b → BindOK p s.env vi b
  wf : ∀ x vi, Γ.lookup x = some vi → WFVar Γ vi
  own : s.live.Perm (ownedOf Γ s.env ++ L)
  outer : ∀ x vi b v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
    (vi.dead = false ∨ vi.role ≠ .readOnly) →
    s.env.lookup x = some b → b.val = some v → ∀ i ∈ v.handles, i ∈ L
  borrow : ∀ x vi src b v, Γ.lookup x = some vi → vi.role = .borrower src → vi.dead = false →
    s.env.lookup x = some b → b.val = some v → BorrowOK Γ s.env L x src v
  deep : ∀ x vi src, Γ.lookup x = some vi → vi.role = .borrower src → vi.dead = false → Deeper Γ x src

theorem TInvB.toR {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInvB p Γ s L) :
    TInvR p Γ s L := ⟨h.nd, h.names, h.nores, h.bind, h.wf, h.own, h.outer, h.borrow, h.deep⟩

theorem TInvR.toB {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInvR p Γ s L)
    (ho : OwnInv s) : TInvB p Γ s L := ⟨h.nd, h.names, h.nores, h.bind, h.wf, h.own, h.outer, h.borrow, h.deep, ho⟩

/-- **The copy-back of a loan keeps the relaxed invariant** (#811 stage 2): the `with mutable`
owner `x` lent to a `mutable` parameter receives the callee's final value `v'` (typed, conformed);
the live set changed by what the callee released and acquired
(`v.handles ++ live' ~ v'.handles ++ live`, R-00-MUTABLE-20); so the lender keeps ownership and
the handles owned outside the frame (`L`) are untouched. -/
theorem TInvR.loanBack {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x : String}
    {vi : VarInfo} {b : Binding} {v v' : Val}
    (hT : TInvR p Γ s L) (hl : Γ.lookup x = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ x = false)
    (hb : s.env.lookup x = some b) (hv : b.val = some v)
    (he : s'.env = updateEnv x (fun b => { b with val := some v' }) s.env)
    (hlive : (v.handles ++ s'.live).Perm (v'.handles ++ s.live))
    (hwt : WT p vi.ty v') (hvt : ValTy s'.env vi.ty v') (hconf : Conformed vi.ty v') :
    TInvR p Γ s' L := by
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have hB := hT.bind x vi b hl hb
  have hd : vi.dead = false := by
    cases hdd : vi.dead
    · rfl
    · have := (hB.owner hr).mp hdd; rw [hv] at this; cases this
  have hsx : ∀ {y vs}, Γ.lookup y = some vs → vs.role ≠ .withOwner → y ≠ x := fun hy hro e => by
    subst e; rw [hl] at hy; cases hy; exact hro hr
  refine ⟨hT.nd, hen.trans hT.names, hT.nores, ?bind, hT.wf, ?own, ?outer, ?borrow, hT.deep⟩
  · intro y vi0 c' hy hc'
    by_cases hyx : y = x
    · subst hyx
      rw [hl] at hy; cases hy
      rw [he, lookup_update_self hb] at hc'; cases hc'
      refine ⟨fun _ w hw => ?_, fun _ => rfl, fun _ w hw => ?_, hB.typed, fun _ => rfl,
        fun _ => by simp [hd], fun _ w hw => ?_⟩
      · simp only [Option.some.injEq] at hw; subst hw; exact hwt
      · simp only [Option.some.injEq] at hw; subst hw; exact hvt
      · simp only [Option.some.injEq] at hw; subst hw; exact hconf
    · rw [he, lookup_update_ne hyx] at hc'
      have hB' := hT.bind y vi0 c' hy hc'
      refine ⟨hB'.wt, hB'.live, fun hd' w hw => ?_, hB'.typed, hB'.kept, hB'.owner, hB'.conf⟩
      refine ValTy.relist (hT.wf y vi0 hy).posok (fun z hz c vs hc hcv => ?_) (hB'.valty hd' w hw)
      have hzx : z ≠ x := by
        intro e; subst e
        exact (hT.wf y vi0 hy).posOwn z vi hz hl hr
      exact ⟨c, vs, by rw [he, lookup_update_ne hzx]; exact hc, hcv, rfl⟩
  · have hsw := ownedOf_swap (v' := v') hb hv hT.nd hl hr
    rw [← he] at hsw
    have h1 : (v.handles ++ s'.live).Perm (v.handles ++ (ownedOf Γ s'.env ++ L)) := by
      refine hlive.trans ((hT.own.append_left _).trans ?_)
      rw [← List.append_assoc, ← List.append_assoc]
      exact hsw.append_right L
    exact (List.perm_append_left_iff _).mp h1
  · intro y vi0 c' w hy hro hno hd' hc' hw i hi
    rw [he, lookup_update_ne (hsx hy hro)] at hc'
    exact hT.outer y vi0 c' w hy hro hno hd' hc' hw i hi
  · intro y vi0 src c' w hy hro hd' hc' hw
    have hyx : y ≠ x := by
      intro e; subst e; rw [hl] at hy; cases hy; rw [hr] at hro; cases hro
    rw [he, lookup_update_ne hyx] at hc'
    have hsrc : src ≠ x := by
      intro e; subst e
      rw [Env.lentFrom_dead hlent hy hro] at hd'; cases hd'
    exact (hT.borrow y vi0 src c' w hy hro hd' hc' hw).mono rfl (fun vs hls hrs => ⟨vs, hls, hrs⟩)
      (fun _ _ _ => by rw [he, lookup_update_ne hsrc]) fun _ h => h

theorem TInvB.loanBack {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x : String}
    {vi : VarInfo} {b : Binding} {v v' : Val}
    (hT : TInvB p Γ s L) (hl : Γ.lookup x = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ x = false)
    (hb : s.env.lookup x = some b) (hv : b.val = some v)
    (he : s'.env = updateEnv x (fun b => { b with val := some v' }) s.env)
    (hlive : (v.handles ++ s'.live).Perm (v'.handles ++ s.live))
    (hwt : WT p vi.ty v') (hvt : ValTy s'.env vi.ty v') (hconf : Conformed vi.ty v')
    (ho : OwnInv s') : TInvB p Γ s' L :=
  (hT.toR.loanBack hl hr hlent hb hv he hlive hwt hvt hconf).toB ho

theorem TInvN.loanBack {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x : String}
    {vi : VarInfo} {b : Binding} {v v' : Val}
    (hT : TInvN p Γ s L) (hl : Γ.lookup x = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ x = false)
    (hb : s.env.lookup x = some b) (hv : b.val = some v)
    (he : s'.env = updateEnv x (fun b => { b with val := some v' }) s.env)
    (hlive : (v.handles ++ s'.live).Perm (v'.handles ++ s.live))
    (hwt : WT p vi.ty v') (hvt : ValTy s'.env vi.ty v') (hconf : Conformed vi.ty v')
    (ho : OwnInv s') : TInvN p Γ s' L :=
  ⟨hT.toTInvB.loanBack hl hr hlent hb hv he hlive hwt hvt hconf ho⟩

/-- **Killing an owner nobody borrows from keeps the relaxed invariant** (`TInvB.kill` without the
owner table): the panic arm of a loan of handles marks the lent owners dead one by one at
intermediate accountings (#811, R-00-MUTABLE-20). -/
theorem TInvR.kill {p : Program} {Γ : Env} {s s' : St} {L L' : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} (hT : TInvR p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ h = false)
    (hb : s.env.lookup h = some b)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env)
    (hown' : s'.live.Perm (ownedOf Γ (updateEnv h (fun b => { b with val := none }) s.env) ++ L'))
    (hLL : ∀ j ∈ L, j ∈ L')
    : TInvR p (Γ.modify h fun vi => { vi with dead := true }) s' L' := by
  have hsh := same_modify Γ h (f := fun vi => { vi with dead := true }) fun _ => ⟨rfl, rfl⟩
  have hnm := hsh.same_names
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have LΓ : ∀ y, (Γ.modify h fun vi => { vi with dead := true }).lookup y =
      if y = h then (Γ.lookup y).map (fun vi => { vi with dead := true }) else Γ.lookup y :=
    lookup_modify Γ h _
  refine ⟨hT.nd.of_names hnm, hen.trans (hT.names.trans hnm.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hres : (Γ.modify h fun vi => { vi with dead := true }).lookup "result" with
    | none => rfl
    | some w => obtain ⟨vi0, hl0, _⟩ := hsh.same_lookup hres; rw [hT.nores] at hl0; cases hl0
  · intro y vi' c hy hc
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh
      simp only [↓reduceIte, hl, Option.map_some, Option.some.injEq] at hy
      subst hy
      rw [he, lookup_update_self hb] at hc; cases hc
      have hB := hT.bind y vi b hl hb
      refine ⟨fun _ v hv => ?_, fun hd => ?_, fun hd => ?_, hB.typed, fun h' => ?_, fun _ => ?_,
        fun _ v hv => by cases hv⟩
      · cases hv
      · cases hd
      · cases hd
      · rw [hr] at h'; rcases h' with h' | h' <;> cases h'
      · simp
    · simp only [hyh, ↓reduceIte] at hy
      rw [he, lookup_update_ne hyh] at hc
      have hB := hT.bind y vi' c hy hc
      refine ⟨hB.wt, hB.live, fun hd v hv' => ?_, hB.typed, hB.kept, hB.owner, hB.conf⟩
      refine ValTy.relist (hT.wf y vi' hy).posok (fun z hz c' vs hc' hcv => ?_) (hB.valty hd v hv')
      have hzh : z ≠ h := by
        intro e; subst e
        exact (hT.wf y vi' hy).posOwn z vi hz hl hr
      exact ⟨c', vs, by rw [he, lookup_update_ne hzh]; exact hc', hcv, rfl⟩
  · intro y vi' hy
    obtain ⟨vi0, hl0, ht0, hro0⟩ := hsh.same_lookup hy
    have hW := hT.wf y vi0 hl0
    refine ⟨ht0 ▸ hW.posok, fun xs hxs => ?_, fun h' => ht0 ▸ hW.plain (hro0 ▸ h'),
      fun h' => ht0 ▸ hW.owner (hro0 ▸ h'), fun xs vl hxs hxl => ?_⟩
    · obtain ⟨vl, el, hxl, hel⟩ := hW.posList xs (ht0 ▸ hxs)
      obtain ⟨vl', hl', ht', _⟩ := hsh.same_lookup' hxl
      exact ⟨vl', el, hl', by rw [ht', hel]⟩
    · obtain ⟨vl0, hl0', _, hr0⟩ := hsh.same_lookup hxl
      rw [hr0]; exact hW.posOwn xs vl0 (ht0 ▸ hxs) hl0'
  · rw [ownedOf_same hsh, he]
    exact hown'
  · intro y vi' c v hy hro hno hd' hc hv j hj
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh; rw [he, lookup_update_self hb] at hc; cases hc; cases hv
    · simp only [hyh, ↓reduceIte] at hy
      rw [he, lookup_update_ne hyh] at hc
      exact hLL j (hT.outer y vi' c v hy hro hno hd' hc hv j hj)
  · intro y vi' src c v hy hro hd' hc hv
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh; rw [he, lookup_update_self hb] at hc; cases hc; cases hv
    · simp only [hyh, ↓reduceIte] at hy
      rw [he, lookup_update_ne hyh] at hc
      have hsrc : src ≠ h := by
        intro e; subst e
        rw [Env.lentFrom_dead hlent hy hro] at hd'; cases hd'
      refine (hT.borrow y vi' src c v hy hro hd' hc hv).mono hnm (fun vs hls hrs => ?_)
        (fun _ _ _ => by rw [he, lookup_update_ne hsrc]) hLL
      exact ⟨vs, by rw [LΓ]; simp [hsrc, hls], hrs⟩
  · intro y vi' src hy hro hd'
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh
      simp only [↓reduceIte, hl, Option.map_some, Option.some.injEq] at hy
      subst hy; simp only at hro; rw [hr] at hro; cases hro
    · simp only [hyh, ↓reduceIte] at hy
      exact (hT.deep y vi' src hy hro hd').of_names hnm

/-- **Releasing an owner keeps the relaxed invariant** (`TInvB.release` without the owner table). -/
theorem TInvR.release {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} {w : Val} (hT : TInvR p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ h = false)
    (hb : s.env.lookup h = some b) (hv : b.val = some w)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env) (hlive : s.live.Perm (w.handles ++ s'.live)) :
    TInvR p (Γ.modify h fun vi => { vi with dead := true }) s' L := by
  refine hT.kill hl hr hlent hb he ?_ (fun _ h => h)
  have hp := ownedOf_release hb hv hT.nd hl hr
  have h1 : (w.handles ++ s'.live).Perm (w.handles ++ (ownedOf Γ (updateEnv h (fun b => { b with val := none }) s.env) ++ L)) :=
    hlive.symm.trans (hT.own.trans (by rw [← List.append_assoc]; exact hp.append_right L))
  exact (List.perm_append_left_iff _).mp h1

/-- A `for` loop with no loop state and a body that always continues, by an invariant indexed by
the elements still to come (the copy-back of the loans, #811). -/
theorem Hoare.forInL {α : Type} {E : Signal → St → Prop} :
    ∀ {l : List α} {f : α → PUnit → M (ForInStep PUnit)} {I : List α → St → Prop},
    (∀ a rest, Hoare (I (a :: rest)) (f a ⟨⟩) (fun r s => r = .yield ⟨⟩ ∧ I rest s) E) →
    Hoare (I l) (forIn l ⟨⟩ f) (fun _ => I []) E
  | [], _, _, _ => Hoare.pure' fun _ h => h
  | a :: l, f, I, hf => by
      simp only [List.forIn_cons]
      refine Hoare.bind' (hf a l) fun r => ?_
      cases r with
      | done b => exact Hoare.pure' fun _ h => absurd h.1 (by simp)
      | yield b => exact Hoare.pre (Hoare.forInL hf) fun _ h => h.2

/-- The environment after copying back the loans `ps` (variable, final value) in order. -/
def loanBackEnv : List (String × Val) → List (String × Binding) → List (String × Binding)
  | [], env => env
  | (x, w) :: ps, env => loanBackEnv ps (updateEnv x (fun b => { b with val := some w }) env)

/-- The handles the lenders of `ps` own in `env` before their copy-back. -/
def loanOldH (ps : List (String × Val)) (env : List (String × Binding)) : List HandleId :=
  ps.flatMap fun xw => (((env.lookup xw.1).bind (·.val)).map Val.handles).getD []

theorem loanOldH_update {x : String} {f : Binding → Binding} {env : List (String × Binding)} :
    ∀ {ps : List (String × Val)}, x ∉ ps.map Prod.fst →
      loanOldH ps (updateEnv x f env) = loanOldH ps env
  | [], _ => rfl
  | (y, w) :: ps, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [loanOldH, List.flatMap_cons] at *
      rw [lookup_update_ne (Ne.symm h.1)]
      exact congrArg _ (loanOldH_update (ps := ps) h.2)

/-- **The copy-back of several loans keeps the relaxed invariant** (#811 D1): the `with mutable`
owners of `ps`, distinct, none borrowed from and without positions, receive their final values
(typed, conformed) in order; the live set changed by what the callee released and acquired
(`old ++ live' ~ finals ++ live`, R-00-MUTABLE-20). Each copy-back is `TInvR.loanBack` at an
intermediate accounting whose live set holds the finals copied so far and the old handles of the
lenders still to come. -/
theorem TInvR.loanBackL {p : Program} {Γ : Env} {L : List HandleId} :
    ∀ {ps : List (String × Val)} {s s' : St}, TInvR p Γ s L → (ps.map Prod.fst).Nodup →
      (∀ xw ∈ ps, ∃ vi, Γ.lookup xw.1 = some vi ∧ vi.role = .withOwner ∧ Env.lentFrom Γ xw.1 = false ∧
        vi.ty.hasPosition = false ∧ WT p vi.ty xw.2 ∧ Conformed vi.ty xw.2 ∧
        ∃ b v, s.env.lookup xw.1 = some b ∧ b.val = some v) →
      s'.env = loanBackEnv ps s.env →
      (loanOldH ps s.env ++ s'.live).Perm (ps.flatMap (·.2.handles) ++ s.live) →
      TInvR p Γ s' L
  | [], s, s', hT, _, _, he, hlive => by
      simp only [loanOldH, List.flatMap_nil, List.nil_append, loanBackEnv] at hlive he
      cases s; cases s'
      simp only at he hlive; subst he
      exact { hT with own := hlive.trans hT.own }
  | (x, w) :: ps, s, s', hT, hnd, hps, he, hlive => by
      obtain ⟨vi, hl, hr, hlent, hpos, hwt, hconf, b, v, hb, hv⟩ := hps (x, w) (.head _)
      have hnd' := List.nodup_cons.mp hnd
      let env1 := updateEnv x (fun b => { b with val := some w }) s.env
      have hsw := ownedOf_swap (v' := .bool true) hb hv hT.nd hl hr
      simp only [Val.handles, List.nil_append] at hsw
      let R := ownedOf Γ (updateEnv x (fun b => { b with val := some (Val.bool true) }) s.env) ++ L
      have hsR : s.live.Perm (v.handles ++ R) := by
        refine hT.own.trans ?_
        rw [← List.append_assoc]; exact hsw.append_right L
      let t : St := { s with env := env1, live := w.handles ++ R }
      have hlt : (v.handles ++ t.live).Perm (w.handles ++ s.live) := by
        show (v.handles ++ (w.handles ++ R)).Perm (w.handles ++ s.live)
        rw [List.perm_iff_count]; intro c
        have h1 := hsR.count_eq c
        simp only [List.count_append] at h1 ⊢; omega
      have hT1 : TInvR p Γ t L := hT.loanBack hl hr hlent hb hv rfl hlt hwt (.free hpos) hconf
      have hold : loanOldH ((x, w) :: ps) s.env = v.handles ++ loanOldH ps s.env := by
        simp [loanOldH, hb, hv]
      refine TInvR.loanBackL (ps := ps) (s := t) hT1 hnd'.2 (fun xw hm => ?_) he ?_
      · obtain ⟨vi', h1, h2, h3, h4, h5, h6, b', v', hb', hv'⟩ := hps xw (.tail _ hm)
        have hne : xw.1 ≠ x := fun e => hnd'.1 (List.mem_map.mpr ⟨xw, hm, e⟩)
        exact ⟨vi', h1, h2, h3, h4, h5, h6, b', v', by
          show (updateEnv x _ s.env).lookup xw.1 = _; rw [lookup_update_ne hne]; exact hb', hv'⟩
      · show (loanOldH ps env1 ++ s'.live).Perm (ps.flatMap (·.2.handles) ++ (w.handles ++ R))
        rw [loanOldH_update hnd'.1]
        rw [hold, List.flatMap_cons] at hlive
        rw [List.perm_iff_count]; intro c
        have h1 := hsR.count_eq c
        have h2 := hlive.count_eq c
        simp only [List.count_append] at h1 h2 ⊢; omega

theorem lookup_none_not_mem {β : Type} : ∀ {l : List (String × β)} {x : String},
    l.lookup x = none → x ∉ l.map Prod.fst
  | [], _, _ => by simp
  | (y, b) :: l, x, h => by
      by_cases hy : x = y
      · subst hy; simp at h
      · rw [lookup_cons_ne hy] at h
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨hy, lookup_none_not_mem h⟩

/-- **The callee frame of a loan of a handle-carrying value** (#811 stage 2, callee side;
R-00-MUTABLE-9, R-00-MUTABLE-20, R-15-WITH-16): `bindParams` declares the `mutable` parameter `q`
(value `v`, typed) and its entry copy `q'old` (untyped). The parameter owns the lent handles for
the call (role `withOwner`). The entry copy `q'old` holds the same handles and is no holder of
them: it is bound dead (the callee may release lent entries, so `Check` keeps `q'old` of a lent
handle unreadable), so neither `outer` nor `borrow` constrains it. The frame's outside set shrinks
from `L0` to `L` by the lent handles (`L0 ~ v.handles ++ L`), and the earlier bindings' handles
lie in `L` (they do not alias the lent value). -/
theorem TInvB.pushLent {p : Program} {Γ : Env} {s s' : St} {L0 L : List HandleId} {q : String}
    {ty : Ty} {v : Val}
    (h : TInvB p Γ s L0) (hq : Γ.lookup q = none) (hqo : Γ.lookup (q ++ "'old") = none)
    (hne : q ++ "'old" ≠ q) (hres : q ≠ "result") (hreso : q ++ "'old" ≠ "result")
    (he : s'.env = (q ++ "'old", ⟨none, some v⟩) :: (q, ⟨some ty, some v⟩) :: s.env)
    (hlv : s'.live = s.live) (hL : L0.Perm (v.handles ++ L))
    (hwt : WT p ty v) (hvt : ValTy ((q, ⟨some ty, some v⟩) :: s.env) ty v) (hconf : Conformed ty v)
    (hW : WFVar ((q, ⟨ty, .withOwner, false⟩) :: Γ) ⟨ty, .withOwner, false⟩)
    (hWo : WFVar ((q ++ "'old", ⟨ty, .readOnly, true⟩) :: (q, ⟨ty, .withOwner, false⟩) :: Γ)
      ⟨ty, .readOnly, true⟩)
    (htyo : (⟨ty, .readOnly, true⟩ : VarInfo).typedB = false)
    (houtΓ : ∀ y w c v, Γ.lookup y = some w → w.role ≠ .withOwner → (∀ src, w.role ≠ .borrower src) →
      (w.dead = false ∨ w.role ≠ .readOnly) →
      s.env.lookup y = some c → c.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hborΓ : ∀ y w src c v, Γ.lookup y = some w → w.role = .borrower src → w.dead = false →
      s.env.lookup y = some c → c.val = some v → BorrowOK Γ s.env L y src v)
    (ho : OwnInv s') :
    TInvB p ((q ++ "'old", ⟨ty, .readOnly, true⟩) :: (q, ⟨ty, .withOwner, false⟩) :: Γ) s' L := by
  have hnq := lookup_none_not_mem hq
  let sm : St := { s' with env := (q, ⟨some ty, some v⟩) :: s.env }
  have hsm : sm.env = (q, ⟨some ty, some v⟩) :: s.env := rfl
  have hes : s'.env = (q ++ "'old", ⟨none, some v⟩) :: sm.env := he
  have hcg : ownedOf Γ sm.env = ownedOf Γ s.env :=
    ownedOf_congr fun z hz => by
      rw [hsm, lookup_cons_ne (fun e => hnq (by rw [← e]; exact hz))]
  have hown1 : sm.live.Perm (ownedOf ((q, ⟨ty, .withOwner, false⟩) :: Γ) sm.env ++ L) := by
    rw [ownerItem_toList, hcg]
    simp only [ownerItem, ↓reduceIte, List.lookup_cons_self, sm]
    show s'.live.Perm _
    rw [hlv]
    refine h.own.trans ((hL.append_left _).trans ?_)
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right L
  have h1 : TInvB p ((q, ⟨ty, .withOwner, false⟩) :: Γ) sm L :=
    h.push' hq hres hsm
      ⟨fun _ w hw => by cases hw; exact hwt, fun _ => rfl, fun _ w hw => by cases hw; exact hvt,
        fun _ => rfl, fun hr => by simp at hr, fun _ => by simp, fun _ w hw => by cases hw; exact hconf⟩
      hW hown1 (fun hr => absurd rfl hr) (fun _ hr => by cases hr) (fun _ hr => by cases hr)
      houtΓ hborΓ ho
  have hqo' : List.lookup (q ++ "'old") ((q, (⟨ty, .withOwner, false⟩ : VarInfo)) :: Γ) = none := by
    rw [lookup_cons_ne hne]; exact hqo
  have hnqo := lookup_none_not_mem hqo'
  have hcg2 : ownedOf ((q, ⟨ty, .withOwner, false⟩) :: Γ) s'.env =
      ownedOf ((q, ⟨ty, .withOwner, false⟩) :: Γ) sm.env :=
    ownedOf_congr fun z hz => by
      rw [hes, lookup_cons_ne (fun e => hnqo (by rw [← e]; exact hz))]
  refine h1.push hqo' hreso hes
    { wt := fun hd => by rcases hd with hd | hd <;> simp at hd
      live := fun hd => by simp at hd
      valty := fun hd => by simp at hd
      typed := fun ht => by rw [htyo] at ht; cases ht
      kept := fun _ => rfl
      owner := fun hr => by simp at hr
      conf := fun hr => by simp at hr }
    hWo ?_ (fun _ _ hd => by simp at hd) (fun _ hr => by cases hr) (fun _ hr => by cases hr) ho
  rw [ownerItem_toList, hcg2]
  simp only [ownerItem, reduceCtorEq, ↓reduceIte, List.nil_append]
  exact h1.own


/-- The environment after `for x in xs do setVal x none` (the panic arm of a loan, R-00-MUTABLE-20). -/
def killEnv : List String → List (String × Binding) → List (String × Binding)
  | [], env => env
  | x :: xs, env => killEnv xs (updateEnv x (fun b => { b with val := none }) env)

theorem markDead_modify_cons (Γ : Env) (x : String) (xs : List String) :
    markDead (Γ.modify x fun vi => { vi with dead := true }) xs = markDead Γ (x :: xs) := by
  unfold markDead Env.modify
  rw [List.map_map]
  refine List.map_congr_left fun ⟨y, vi⟩ _ => ?_
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

/-- **The panic arm of a loan of handles keeps the relaxed invariant** (#811): the lent
`with mutable` owners `xs`, none borrowed from, are marked dead one by one (`TInvR.kill`, each at
the intermediate accounting whose live set is the owner table of that state); the end state's live
set is the owner table of the dead lenders, since the callee's unwind released their handles. -/
theorem TInvR.markDeadL {p : Program} {L : List HandleId} :
    ∀ {xs : List String} {Γ : Env} {s s' : St}, TInvR p Γ s L →
      (∀ x ∈ xs, ∃ vi, Γ.lookup x = some vi ∧ vi.role = .withOwner ∧ Env.lentFrom Γ x = false ∧
        ∃ b, s.env.lookup x = some b) →
      s'.env = killEnv xs s.env →
      s'.live.Perm (ownedOf (markDead Γ xs) s'.env ++ L) →
      TInvR p (markDead Γ xs) s' L
  | [], Γ, s, s', hT, _, he, hlive => by
      have hm : markDead Γ [] = Γ := by
        unfold markDead; conv => rhs; rw [← List.map_id Γ]
        exact List.map_congr_left fun _ _ => by simp
      rw [hm] at hlive ⊢
      simp only [killEnv] at he
      obtain ⟨env, live, _⟩ := s'
      simp only at he hlive; subst he
      exact { hT with own := hlive }
  | x :: xs, Γ, s, s', hT, hxs, he, hlive => by
      obtain ⟨vi, hl, hr, hlent, b, hb⟩ := hxs x (.head _)
      let env1 := updateEnv x (fun b => { b with val := none }) s.env
      let Γ1 := Γ.modify x fun vi => { vi with dead := true }
      let t : St := { s with env := env1, live := ownedOf Γ env1 ++ L }
      have hT1 : TInvR p Γ1 t L := hT.kill hl hr hlent hb rfl (List.Perm.refl _) (fun _ h => h)
      have hsh := same_modify Γ x (f := fun vi => { vi with dead := true }) fun _ => ⟨rfl, rfl⟩
      rw [← markDead_modify_cons] at hlive ⊢
      refine TInvR.markDeadL (s := t) hT1 (fun y hy => ?_) he hlive
      obtain ⟨vy, hly, hry, hlenty, by', hby⟩ := hxs y (.tail _ hy)
      refine ⟨if y = x then { vy with dead := true } else vy, ?_, ?_, ?_, ?_⟩
      · show (Γ.modify x _).lookup y = _
        rw [lookup_modify]
        by_cases hyx : y = x
        · subst hyx; simp [hly]
        · simp [hyx, hly]
      · by_cases hyx : y = x <;> simp [hyx, hry]
      · show Env.lentFrom (Γ.modify x _) y = false
        unfold Env.lentFrom Env.modify at *
        rw [List.any_map]
        apply List.any_eq_false.mpr
        intro ⟨z, vz⟩ hm
        have := List.any_eq_false.mp hlenty (z, vz) hm
        simp only [Function.comp_apply]
        split <;> simp_all [VarInfo.borrows]
      · by_cases hyx : y = x
        · subst hyx; exact ⟨_, lookup_update_self hb⟩
        · exact ⟨by', by show (updateEnv x _ s.env).lookup y = _; rw [lookup_update_ne hyx]; exact hby⟩

end Core
