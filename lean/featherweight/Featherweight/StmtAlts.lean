/-
Featherweight Brava — blocks analysed from the alternatives of a call's `ensure` (finding #1359).

`ablockL` (Proof.lean) analyses a block from several states, one of which the run is in. This file
proves it sound: `BlockLOK`, the statement of `BlockOK` for a list of states, and `block_cons`, the
step of `ablock`, whose rest after a call bound to a variable is `splitRest`: the analysis from the
joined state, else from the alternatives of the callee's `ensure` clauses (`entryAlts_sound`) carried
by `ablockL`.
-/
import Featherweight.StmtProof
import Featherweight.EntryAlts
import Featherweight.FlowShape
import Featherweight.CallAlts
import Featherweight.StmtCases

namespace Core

open Core.Proof

theorem callEnsOf_mem {p : Program} {x : String} {tx : Option Ty} {f : String} {c : Expr}
    (h : c ∈ callEnsOf p x tx f) :
    ∃ fn tx' t, p.fns.find? (·.name == f) = some fn ∧ tx = some tx' ∧ fn.result = some t ∧
      t.confId = true ∧ tx'.confId = true ∧ c ∈ resEnsCalls fn x := by
  unfold callEnsOf at h
  cases hf : p.fns.find? (·.name == f) with
  | none => simp [hf] at h
  | some fn =>
    cases tx with
    | none => simp [hf] at h
    | some tx' =>
      simp only [hf] at h
      cases hres : fn.result with
      | none => simp [hres] at h
      | some t =>
        simp only [hres] at h
        by_cases hc : (t.confId && tx'.confId) = true
        · rw [if_pos hc] at h
          have hc' := Bool.and_eq_true_iff.mp hc
          exact ⟨fn, tx', t, rfl, rfl, hres, hc'.1, hc'.2, h⟩
        · rw [if_neg hc] at h
          cases h

/-- The tail of a call statement: the returned value goes through `conform` into a binding of a
`confId` type, which keeps it, and the binding holds it afterwards. -/
theorem callBind_evals {cx : Ctx} {f x : String} {args : List Expr} {fn : Fn} {t tt : Ty} {k : Nat}
    {s0 s2 s3 : St} {v0 w : Val} {env' : List (String × Binding)}
    (hfind : cx.prog.fns.find? (·.name == f) = some fn) (hres : fn.result = some t) (htc : tt.confId = true)
    (hrun : (ExceptT.run (evalExpr cx k (.call f args))).run s0 = (.ok v0, s2))
    (hconf : (ExceptT.run (conform tt v0)).run s2 = (.ok w, s3))
    (hx : (env'.lookup x).bind (·.val) = some w) :
    ∀ c ∈ resEnsCalls fn x, Evals cx env' c (.bool true) := by
  have hw : w = v0 := conform_id tt v0 w s2 s3 htc hconf
  subst hw
  exact callEns_evals hfind hres hrun hx

theorem stuck_bind_ne {α β : Type} {m : String} {f : α → M β} {s s' : St} {b : β} :
    (ExceptT.run ((stuck m : M α) >>= f)).run s ≠ (.ok b, s') := by
  intro h
  obtain ⟨a, s1, h1, _⟩ := bind_ok h
  simp only [stuck, throw, throwThe, MonadExceptOf.throw] at h1
  exact absurd (congrArg Prod.fst h1) (by simp)

/-- **The clauses a call statement adds are true after it** (`stmEns`): a call bound by `x = f(..)` or
`x: T = f(..)` leaves `x` holding the value the call returned (both types bind identically), and
the callee evaluated `g(result)` for each clause. -/
theorem stmEns_evals {cx : Ctx} {st : AState} {Γ : Env} {s s1 : St} {n : Nat} {stm : Stmt} {u : Unit}
    (hs : SInv cx.prog st Γ s.env) (h : (ExceptT.run (execStmt cx n stm)).run s = (.ok u, s1)) :
    ∀ c ∈ stmEns cx.prog st stm, Evals cx s1.env c (.bool true) := by
  intro c hc
  cases stm with
  | assign x e =>
      cases e with
      | call f args =>
          obtain ⟨fn, tx', t, hfind, htx, hres, htc, hxc, hcm⟩ := callEnsOf_mem hc
          cases n with
          | zero => rw [execStmt] at h; cases h
          | succ k =>
          have : execStmt cx (k + 1) (.assign x (.call f args)) = (do
              let b ← lookup x
              let some t := b.ty | stuck s!"{x} is read-only"
              if let some (.handle _) := b.val then
                stuck s!"rebinding {x} would drop the handle it owns"
              let v ← conform t (← evalExpr cx k (.call f args))
              checkPos t v
              setVal x (some v)) := by rw [execStmt]; rfl
          rw [this] at h
          obtain ⟨b, s1', h1, hr⟩ := bind_ok h
          have hlk := lookup_post (x := x) s s rfl
          rw [h1] at hlk
          obtain ⟨rfl, hb0⟩ := hlk
          cases hbt : b.ty with
          | none =>
              simp only [hbt] at hr
              simp only [stuck, throw, throwThe, MonadExceptOf.throw] at hr
              exact absurd (congrArg Prod.fst hr) (by simp)
          | some tt =>
              simp only [hbt] at hr
              split at hr
              · exact (stuck_bind_ne hr).elim
              · obtain ⟨v0, s2, hrun, hr⟩ := bind_ok hr
                obtain ⟨w, s3, hconf, hr⟩ := bind_ok hr
                obtain ⟨u1, s4, hcp, hr⟩ := bind_ok hr
                have he2 : s2.env = s1'.env := by
                  have := (eval_env cx k).1 (.call f args) s1'
                  rw [hrun] at this; exact this
                have he3 : s3 = s2 := by
                  have := conform_st tt v0 s2
                  rw [hconf] at this; exact this
                have he4 : s4 = s3 := by
                  have := checkPos_stp tt w s3
                  rw [hcp] at this; exact this
                have hsv := setVal_post (x := x) (o := some w) s4 s4 rfl
                rw [hr] at hsv
                change s1.env = _ at hsv
                have hl4 : s4.env.lookup x = some b := by rw [he4, he3, he2]; exact hb0
                obtain ⟨⟨t0, a0⟩, hsx, htx0⟩ := Option.map_eq_some_iff.mp htx
                have htt : t0 = tt := hs.tyEq x b tt t0 a0 hb0 hbt hsx
                simp only at htx0
                have htt' : tx' = tt := htx0 ▸ htt
                subst htt'
                refine callBind_evals hfind hres hxc hrun hconf ?_ c hcm
                rw [hsv, lookup_updateEnv, if_pos rfl, hl4]
                rfl
      | _ => simp [stmEns] at hc
  | decl x t e =>
      cases e with
      | call f args =>
          obtain ⟨fn, tx', t', hfind, htx, hres, htc, hxc, hcm⟩ := callEnsOf_mem hc
          have htt : tx' = t := (Option.some.inj htx).symm
          subst htt
          cases n with
          | zero => rw [execStmt] at h; cases h
          | succ k =>
          have : execStmt cx (k + 1) (.decl x tx' (.call f args)) = (do
              let v ← conform tx' (← evalExpr cx k (.call f args))
              checkPos tx' v
              declare x (some tx') v) := by rw [execStmt]
          rw [this] at h
          obtain ⟨v0, s2, hrun, hr⟩ := bind_ok h
          obtain ⟨w, s3, hconf, hr⟩ := bind_ok hr
          obtain ⟨u1, s4, hcp, hr⟩ := bind_ok hr
          have he3 : s3 = s2 := by
            have := conform_st tx' v0 s2
            rw [hconf] at this; exact this
          have he4 : s4 = s3 := by
            have := checkPos_stp tx' w s3
            rw [hcp] at this; exact this
          have hd := declare_post (x := x) (ty := some tx') (v := w) s4 s4 rfl
          rw [hr] at hd
          obtain ⟨_, hd2⟩ := hd
          refine callBind_evals hfind hres hxc hrun hconf ?_ c hcm
          rw [hd2]
          simp
      | _ => simp [stmEns] at hc
  | _ => simp [stmEns] at hc

/-! ## Blocks from several states -/

/-- A block's guarantee for a flow is its guarantee for any flow with the same fall-through that
contains the same early completions. -/
theorem spost_flow {pg : Program} {fc : PCx} {st : AFState} {Γ : Env} {env : List (String × Binding)}
    {b : List Stmt} {fl1 fl2 : Flow} {r : Option Env} {p : Except Signal Unit × St}
    (h : SPost pg fc st Γ env b fl1 r p)
    (hf : fl1.fall = fl2.fall) (hn : ∀ x ∈ fl1.next, x ∈ fl2.next) (hx : ∀ x ∈ fl1.exits, x ∈ fl2.exits) :
    SPost pg fc st Γ env b fl2 r p := by
  obtain ⟨q, s'⟩ := p
  cases q with
  | ok u =>
      obtain ⟨st', Γ', h1, h2, h3, h4⟩ := h
      exact ⟨st', Γ', hf ▸ h1, h2, h3, h4⟩
  | error e =>
      cases e with
      | next => obtain ⟨st', hm, rest⟩ := h; exact ⟨st', hn _ hm, rest⟩
      | exit => obtain ⟨st', hm, rest⟩ := h; exact ⟨st', hx _ hm, rest⟩
      | ret v => exact h
      | panic p => exact h
      | fatal => trivial
      | stuck _ => trivial
      | fuel => trivial

/-- Blocks of fuel `n` are sound from any of several states of one shape, one of which holds. -/
def BlockLOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (as : List AFState) (a : AFState) (Γ : Env) (s : St) (b : List Stmt) (fl : Flow)
    (r : Option Env),
    fcP.prog = cx.prog → fcC.prog = cx.prog → fcC.fn = fcP.fn → a ∈ as →
    (∀ a' ∈ as, AState.shape a'.b = AState.shape a.b) → SInv cx.prog a.b Γ s.env →
    RelDom.FHolds cx.prog a.f s.env → NDE Γ →
    ablockL fcP as b = .ok fl → checkBlock fcC Γ b = .ok r →
    SPost cx.prog fcP a Γ s.env b fl r ((ExceptT.run (execBlock cx n b)).run s)

theorem shape_all_eq {y : AFState} {ys : List AFState} (h : sameShape y ys = true) {w : AFState}
    (hw : w ∈ y :: ys) : ∀ a' ∈ y :: ys, AState.shape a'.b = AState.shape w.b := by
  have hs := sameShape_spec h
  have hw' : AState.shape w.b = AState.shape y.b := by
    rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    · exact hs w hw
  intro a' ha'
  rw [hw']
  rcases List.mem_cons.mp ha' with rfl | ha'
  · rfl
  · exact hs a' ha'

/-- **The rest of a block after a call** (`splitRest`) is sound from the state where the call left
the frame: the plain analysis, else the analysis from the alternatives of the callee's `ensure`,
one of which covers the frame (`entryAlts_sound`). -/
theorem splitRest_post {cx : Ctx} {n : Nat} (ho : OracleFits cx) (ihB : BlockOK cx n) (ihL : BlockLOK cx n)
    {fcP : PCx} {fcC : FnCx} {J : AFState} {cs : List Expr} {Γ1 : Env} {s1 : St} {ss : List Stmt}
    {rest : Flow} {r : Option Env} (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn)
    (hs : SInv cx.prog J.b Γ1 s1.env) (hfh : RelDom.FHolds cx.prog J.f s1.env) (hnd : NDE Γ1)
    (hcs : ∀ c ∈ cs, Evals cx s1.env c (.bool true))
    (h : splitRest fcP J cs (ablock fcP J ss) (fun alts => ablockL fcP alts ss) = .ok rest)
    (hc : checkBlock fcC Γ1 ss = .ok r) :
    SPost cx.prog fcP J Γ1 s1.env ss rest r ((ExceptT.run (execBlock cx n ss)).run s1) := by
  unfold splitRest at h
  cases hpl : ablock fcP J ss with
  | ok r' =>
      rw [hpl] at h
      simp only [except_pure_eq_ok] at h
      subst h
      exact ihB fcP fcC J Γ1 s1 ss r' r hP hC hfn hs hfh hnd hpl hc
  | error e =>
      rw [hpl] at h
      by_cases hce : cs.isEmpty = true
      · simp [hce, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hce, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨al, hal, hcov, hF⟩ := entryAlts_sound ho hP (cap := maxEntryAltsHigh)
          (s := { J with f := J.f ++ reqFacts fcP J.b cs }) (cs := cs) (env := s1.env) hs.r.fits hs.covers
          (RelDom.fholds_append hfh (reqFacts_sound hs.covers hP cs hcs)) hcs
        have hsh0 : ∀ a' ∈ entryAlts fcP maxEntryAltsHigh { J with f := J.f ++ reqFacts fcP J.b cs } cs,
            AState.shape a'.b = AState.shape J.b := fun a' ha' =>
          entryAlts_shape (s := { J with f := J.f ++ reqFacts fcP J.b cs }) a' ha'
        have hsh : ∀ a' ∈ entryAlts fcP maxEntryAltsHigh { J with f := J.f ++ reqFacts fcP J.b cs } cs,
            AState.shape a'.b = AState.shape al.b := fun a' ha' => (hsh0 a' ha').trans (hsh0 al hal).symm
        have hsa : SInv cx.prog al.b Γ1 s1.env := hs.reshape' (hsh0 al hal) hcov
        exact spost_start (hsh0 al hal)
          (ihL fcP fcC _ al Γ1 s1 ss rest r hP hC hfn hal hsh hsa hF hnd h hc)

/-- **The step of a block**: its first statement, then the rest from where the statement left the
frame (`splitRest`). -/
theorem block_cons {cx : Ctx} {n : Nat} (ho : OracleFits cx) {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env}
    {s : St} {stm : Stmt} {ss : List Stmt} {fl : Flow} {r : Option Env} (ihS : StmtOK cx n)
    (ihB : BlockOK cx n) (ihL : BlockLOK cx n) (hP : fcP.prog = cx.prog)
    (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn) (hs : SInv cx.prog st.b Γ s.env)
    (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (hnm : ∀ dst src r rest, stm = .move dst src → ss = .ret (.var r) :: rest → False)
    (ha : ablock fcP st (stm :: ss) = .ok fl) (hc : checkBlock fcC Γ (stm :: ss) = .ok r) :
    SPost cx.prog fcP st Γ s.env (stm :: ss) fl r ((ExceptT.run (execBlock cx (n + 1) (stm :: ss))).run s) := by
  rw [ablock.eq_3 _ _ _ _ hnm] at ha
  simp only [except_bind_eq_ok] at ha
  obtain ⟨f, hf, ha⟩ := ha
  rw [checkBlock] at hc
  rotate_left
  · exact hnm
  simp only [except_bind_eq_ok] at hc
  obtain ⟨c, hcs, hc⟩ := hc
  have hS := ihS fcP fcC st Γ s stm f c hP hC hfn hs hfh hnd hf hcs
  rw [execBlock]
  refine run_bind_cases (fun u s1 h1 => ?_) (fun e s1 h1 => ?_)
  · rw [h1] at hS
    obtain ⟨st1, Γ1, hfall, rfl, hf1, hat⟩ := hS
    rw [hfall] at ha
    simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
    obtain ⟨rest, hrest, rfl⟩ := ha
    simp only at hc
    have hev := stmEns_evals hs h1
    rw [hP] at hrest
    exact spost_tail hat (splitRest_post ho ihB ihL hP hC hfn hat.1 hf1 hat.2.1 (hP ▸ hev) hrest hc)
  · rw [h1] at hS
    refine spost_head (ksub_head stm ss) ?_ ?_ hS
    · intro x hx
      split at ha
      · simp only [except_pure_eq_ok] at ha; subst ha; exact hx
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
        obtain ⟨rest, _, rfl⟩ := ha; exact List.mem_append_left _ hx
    · intro x hx
      split at ha
      · simp only [except_pure_eq_ok] at ha; subst ha; exact hx
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
        obtain ⟨rest, _, rfl⟩ := ha; exact List.mem_append_left _ hx

theorem blockL_nil {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {as : List AFState} {a : AFState} {Γ : Env}
    {s : St} {fl : Flow} {r : Option Env} (hmem : a ∈ as)
    (hsame : ∀ a' ∈ as, AState.shape a'.b = AState.shape a.b) (hs : SInv cx.prog a.b Γ s.env)
    (hfh : RelDom.FHolds cx.prog a.f s.env) (hnd : NDE Γ) (ha : ablockL fcP as [] = .ok fl)
    (hc : checkBlock fcC Γ [] = .ok r) :
    SPost cx.prog fcP a Γ s.env [] fl r ((ExceptT.run (execBlock cx (n + 1) [])).run s) := by
  simp only [checkBlock, except_pure_eq_ok] at hc
  subst hc
  cases as with
  | nil => cases hmem
  | cons y ys =>
      simp only [ablockL, except_bind_eq_ok, except_pure_eq_ok] at ha
      have hsh : sameShape y ys = true := by
        by_cases h : sameShape y ys = true
        · exact h
        · simp [h, unproven, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at ha
      simp only [hsh, ↓reduceIte, except_pure_eq_ok] at ha
      subst ha
      simp only [execBlock]
      have hall := shape_all_eq hsh hmem
      have hS := sameShape_spec hsh
      have hJ := joinAll_hold (pg := cx.prog) (Γ := Γ) (env := s.env) ys y (AState.shape y.b) rfl hS a hmem
      have hshJ : AState.shape (Proof.joinAll y ys).b = AState.shape a.b :=
        (joinAll_shape ys y rfl hS).trans (hall y (List.mem_cons_self ..))
      have hsJ := hJ.2 hs
      exact ⟨Proof.joinAll y ys, Γ, rfl, rfl, hJ.1 hfh,
        atPoint_end hshJ hsJ (atPoint_refl _ hs hnd)⟩

theorem blockLOK_zero (cx : Ctx) : BlockLOK cx 0 := by
  intro fcP fcC as a Γ s b fl r _ _ _ _ _ _ _ _ _ _
  rw [execBlock]
  trivial

theorem blockL_cons {cx : Ctx} {n : Nat} (ho : OracleFits cx) {fcP : PCx} {fcC : FnCx} {as : List AFState}
    {a : AFState} {Γ : Env} {s : St} {stm : Stmt} {ss : List Stmt} {fl : Flow} {r : Option Env}
    (ihS : StmtOK cx n) (ihB : BlockOK cx n) (ihL : BlockLOK cx n) (hP : fcP.prog = cx.prog)
    (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn) (hmem : a ∈ as)
    (hsame : ∀ a' ∈ as, AState.shape a'.b = AState.shape a.b) (hs : SInv cx.prog a.b Γ s.env)
    (hfh : RelDom.FHolds cx.prog a.f s.env) (hnd : NDE Γ)
    (ha : ablockL fcP as (stm :: ss) = .ok fl) (hc : checkBlock fcC Γ (stm :: ss) = .ok r) :
    SPost cx.prog fcP a Γ s.env (stm :: ss) fl r ((ExceptT.run (execBlock cx (n + 1) (stm :: ss))).run s) := by
  have hnm : ∀ d s0, stm = Stmt.move d s0 → False := by
    rintro d s0 rfl
    simp [ablockL, unproven, throw, throwThe, MonadExceptOf.throw] at ha
  unfold ablockL at ha
  split at ha
  · exact absurd rfl (hnm _ _)
  simp only [except_bind_eq_ok] at ha
  obtain ⟨fs, hfs, ha⟩ := ha
  obtain ⟨fa, hfa_mem, hfa⟩ := mapM_ok_of_mem hfs a hmem
  rw [checkBlock] at hc
  rotate_left
  · exact fun dst src r rest h _ => hnm dst src h
  simp only [except_bind_eq_ok] at hc
  obtain ⟨c, hcs, hc⟩ := hc
  have hS := ihS fcP fcC a Γ s stm fa c hP hC hfn hs hfh hnd hfa hcs
  -- every early completion of every alternative is one of the block
  have hnx : (∀ f' ∈ fs, ∀ x ∈ f'.next, x ∈ fl.next) ∧ (∀ f' ∈ fs, ∀ x ∈ f'.exits, x ∈ fl.exits) := by
    cases hfl : fs.filterMap (·.fall) with
    | nil =>
        rw [hfl] at ha
        simp only [except_pure_eq_ok] at ha
        subst ha
        exact ⟨fun f' hf' x hx => List.mem_flatMap.mpr ⟨f', hf', hx⟩,
          fun f' hf' x hx => List.mem_flatMap.mpr ⟨f', hf', hx⟩⟩
    | cons y ys =>
        rw [hfl] at ha
        by_cases hsh : sameShape y ys = true
        · simp only [hsh, ↓reduceIte] at ha
          split at ha
          · split at ha
            · simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
              obtain ⟨rest, _, rfl⟩ := ha
              exact ⟨fun f' hf' x hx => List.mem_append_left _ (List.mem_flatMap.mpr ⟨f', hf', hx⟩),
                fun f' hf' x hx => List.mem_append_left _ (List.mem_flatMap.mpr ⟨f', hf', hx⟩)⟩
            · simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
              obtain ⟨rest, _, rfl⟩ := ha
              exact ⟨fun f' hf' x hx => List.mem_append_left _ (List.mem_flatMap.mpr ⟨f', hf', hx⟩),
                fun f' hf' x hx => List.mem_append_left _ (List.mem_flatMap.mpr ⟨f', hf', hx⟩)⟩
          · simp only [List.mapM_nil, except_pure_eq_ok] at hfs
            subst hfs; simp at hfl
        · simp [hsh, unproven, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at ha
  rw [execBlock]
  refine run_bind_cases (fun u s1 h1 => ?_) (fun e s1 h1 => ?_)
  · rw [h1] at hS
    obtain ⟨st1, Γ1, hfall, rfl, hf1, hat⟩ := hS
    simp only at hc
    have hmem1 : st1 ∈ fs.filterMap (·.fall) := List.mem_filterMap.mpr ⟨fa, hfa_mem, hfall⟩
    cases hfl : fs.filterMap (·.fall) with
    | nil => rw [hfl] at hmem1; cases hmem1
    | cons y ys =>
        rw [hfl] at hmem1 ha
        by_cases hsh : sameShape y ys = true
        · simp only [hsh, ↓reduceIte] at ha
          have hall := shape_all_eq hsh hmem1
          split at ha
          · rename_i _ a0 tail
            have hs0 : AState.shape a0.b = AState.shape a.b := hsame a0 (List.mem_cons_self ..)
            have hev := stmEns_evals hs h1
            have hfl_n : ∀ x ∈ fa.next, x ∈ fs.flatMap (·.next) := fun x hx =>
              List.mem_flatMap.mpr ⟨fa, hfa_mem, hx⟩
            have hfl_x : ∀ x ∈ fa.exits, x ∈ fs.flatMap (·.exits) := fun x hx =>
              List.mem_flatMap.mpr ⟨fa, hfa_mem, hx⟩
            split at ha
            · simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
              obtain ⟨rest, hrest, rfl⟩ := ha
              have key := spost_tail (f := fa) hat
                (ihL fcP fcC (y :: ys) st1 Γ1 s1 ss rest r hP hC hfn hmem1 hall hat.1 hf1 hat.2.1 hrest hc)
              refine spost_flow key rfl ?_ ?_
              · intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact List.mem_append_left _ (hfl_n x hx)
                · exact List.mem_append_right _ hx
              · intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact List.mem_append_left _ (hfl_x x hx)
                · exact List.mem_append_right _ hx
            · simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
              obtain ⟨rest, hrest, rfl⟩ := ha
              have hS' := sameShape_spec hsh
              have hJ := joinAll_hold (pg := cx.prog) (Γ := Γ1) (env := s1.env) ys y (AState.shape y.b) rfl hS'
                st1 hmem1
              have hshJ := joinAll_shape ys y rfl hS'
              have hshst1 : AState.shape y.b = AState.shape st1.b := hall y (List.mem_cons_self ..)
              have hevs : ∀ c ∈ stmEns fcP.prog a0.b stm, Evals cx s1.env c (.bool true) := by
                rw [stmEns_shape hs0, hP]; exact hev
              have hpost := splitRest_post ho ihB ihL hP hC hfn (hJ.2 hat.1) (hJ.1 hf1) hat.2.1 hevs hrest hc
              have key := spost_tail (f := fa) hat (spost_start (hshJ.trans hshst1) hpost)
              refine spost_flow key rfl ?_ ?_
              · intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact List.mem_append_left _ (hfl_n x hx)
                · exact List.mem_append_right _ hx
              · intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact List.mem_append_left _ (hfl_x x hx)
                · exact List.mem_append_right _ hx
          · simp only [List.mapM_nil, except_pure_eq_ok] at hfs
            subst hfs; simp at hfa_mem
        · simp [hsh, unproven, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at ha
  · rw [h1] at hS
    exact spost_head (ksub_head stm ss) (hnx.1 fa hfa_mem) (hnx.2 fa hfa_mem) hS

/-- **Blocks from several states are sound, one fuel step up.** -/
theorem blockLOK_succ {cx : Ctx} {n : Nat} (ho : OracleFits cx) (ihS : StmtOK cx n) (ihB : BlockOK cx n)
    (ihL : BlockLOK cx n) : BlockLOK cx (n + 1) := by
  intro fcP fcC as a Γ s b fl r hP hC hfn hmem hsame hs hfh hnd ha hc
  rcases b with _ | ⟨stm, ss⟩
  · exact blockL_nil hmem hsame hs hfh hnd ha hc
  · exact blockL_cons ho ihS ihB ihL hP hC hfn hmem hsame hs hfh hnd ha hc

end Core
