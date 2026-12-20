/-
Featherweight Brava — T5: the plain call.
-/
import Featherweight.T5Call

namespace Core
namespace Deloan

open Core.Proof

theorem SX.lookupBind {LN : List String} {x : String} {k k' : Binding → M β}
    (h : ∀ b0 b, b.ty = b0.ty → (b.val = b0.val ∨ b0.val = none) → SX LN false (k b0) (k' b)) :
    SX LN false (lookup x >>= k) (lookup x >>= k') := by
  intro s0 s ⟨hsame, henv⟩ hg
  simp only [run_bind_eq, lookup_run] at hg ⊢
  rcases EnvRev.lookup henv x with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _, ht, hr⟩
  · rw [h1] at hg; exact hg.elim
  · rw [h1] at hg ⊢; rw [h2]
    exact h b0 b ht (hr.imp id fun h => h.1) s0 s ⟨hsame, henv⟩ hg

theorem SX.ofConst {LN : List String} {w : Bool} {x : M α} (hx : Const.Is x) : SX LN w x x :=
  Sim.ofIs hx fun r _ _ _ _ => resRX_refl r

theorem SX.checkPos' {LN : List String} : ∀ (t : Ty) (v : Val), SX LN false (checkPos t v) (checkPos t v)
  | t, v => by
    unfold checkPos
    split
    · refine SX.lookupBind fun b0 b _ hv => ?_
      rcases hv with hv | hn
      · rw [hv]; exact SX.ofConst (by constp)
      · rw [hn]; exact Sim.ofBad (bad_stuck _)
    · exact SX.checkPos' _ _
    · exact SX.pure' _

theorem resultOf_plain (fn : Fn) : resultOf (plainFn (keepNames p) fn) = resultOf fn := rfl

/-- `resultOf` is the same text on both sides. -/
theorem SX.resultOf' {LN : List String} (fn : Fn) (r : Except Signal Unit) :
    SX LN false (resultOf fn r) (resultOf fn r) := by
  unfold resultOf
  split
  · split
    · exact SX.pure' _
    · exact SX.stuck' _
  · split
    · exact SX.bind' (SX.envFree (envFree_conform _ _)) fun _ => SX.bind' (SX.checkPos' _ _) fun _ => SX.pure' _
    · exact SX.stuck' _
  · exact SX.stuck' _
  · exact SX.stuck' _
  · exact SX.throw' _

theorem reads_stuck (l : List Param) (s : St) (e : Signal)
    (h : ((ExceptT.run (l.mapM fun q => readVar q.name)).run s).1 = .error e) : ¬ Good5 e := by
  induction l with
  | nil => cases h
  | cons q l ih =>
      rw [List.mapM_cons, run_bind_eq, readVar_run] at h
      revert h
      rcases s.env.lookup q.name with _ | ⟨_, _ | v⟩
      · intro h; cases h; exact id
      · intro h; cases h; exact id
      · intro h
        dsimp only at h
        rw [run_bind_eq] at h
        revert h ih
        generalize (ExceptT.run (l.mapM fun q => readVar q.name)).run s = q
        obtain ⟨r, t⟩ := q
        cases r with
        | ok _ => intro _ h; cases h
        | error e' => intro ih h; cases h; exact ih rfl

/-- Reading values the rewritten side does not read: the original's reads leave the
state alone. -/
theorem SX.readsVsNone {LN : List String} {w : Bool} (l : List Param) :
    Sim (KX LN w) (fun _ _ => True) (l.mapM fun q => readVar q.name) (pure ([] : List Val)) := by
  intro s0 s hS hg
  have hst0 : ((ExceptT.run (l.mapM fun q => readVar q.name)).run s0).2 = s0 :=
    StPres.mapM' (fun _ => readVar_st _) l s0
  revert hg hst0
  generalize hq : (ExceptT.run (l.mapM fun q => readVar q.name)).run s0 = q
  obtain ⟨r, t⟩ := q
  intro hg ht
  simp only at ht hg ⊢
  subst ht
  cases r with
  | ok _ => exact ⟨trivial, hS⟩
  | error e => exact (reads_stuck l t e (by rw [hq]) hg).elim

theorem width_fn {p : Program} {fn : Fn} (h : fn ∈ p.fns) :
    fn.params.length ≤ width p ∧ blockWidth fn.body ≤ width p := by
  unfold width
  generalize p.fns = l at h
  induction l with
  | nil => cases h
  | cons g l ih =>
      simp only [List.foldr_cons]
      cases h with
      | head => exact ⟨by omega, by omega⟩
      | tail _ h => obtain ⟨h1, h2⟩ := ih h; exact ⟨by omega, by omega⟩

theorem bok_body {p : Program} (hc : Clean p) {fn : Fn} (h : fn ∈ p.fns) : BOk p fn fn.body :=
  ⟨fun s hs => ⟨(hc fn h).2.2.2.1 s hs, hs⟩, (width_fn h).2⟩

theorem plain_muts {K : List String} {fn : Fn} (hk : keeps fn = false) :
    (plainFn K fn).params.filter (·.isMutable) = [] := by
  simp [plainFn, plainParams, hk]

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include hc ih hm

theorem ss_reqLoop {F : Fn} {L : Option (List Param)} (fn g : Fn) (hg : g.require = fn.require) :
    SS p F L (reqLoop (cx0 p o) n fn) (reqLoop (cx1 p o) m g) := by
  unfold reqLoop
  rw [hg]
  refine SS.forIn' fun c _ => ?_
  refine SS.bind' (SS.ofSX (ih.expr false m hm c) ((nc _ n).1 c) ((eval_env _ m).1 c)) fun v => ?_
  split
  · exact SS.pure' _
  · exact SS.bind' (SS.raise' _) fun _ => SS.pure' _
  · exact SS.bind' (SS.stuck' _) fun _ => SS.pure' _

theorem sx_ensures (fn : Fn) (w : Bool) (l : List Expr) (hl : l = fn.ensure.map (sub w)) :
    SX (loanedNames p) w
      (forIn fn.ensure PUnit.unit fun c _ => do
        match ← evalExpr (cx0 p o) n c with
        | .bool true => pure (ForInStep.yield PUnit.unit)
        | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
        | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit))
      (forIn l PUnit.unit fun c _ => do
        match ← evalExpr (cx1 p o) m c with
        | .bool true => pure (ForInStep.yield PUnit.unit)
        | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
        | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit)) := by
  subst hl
  rw [List.forIn_map]
  refine SX.forIn' fun c _ => ?_
  refine SX.bind' (ih.expr w m hm c) fun v => ?_
  split
  · exact SX.pure' _
  · exact SX.bind' (SX.raise' _) fun _ => SX.pure' _
  · exact SX.bind' (SX.stuck' _) fun _ => SX.pure' _

theorem sx_endPhase_plain (fn : Fn) (hk : keeps fn = false) (res : Option Val) :
    Sim (KX (loanedNames p) false) Rc (endPhase (cx0 p o) n fn res) (endPhase (cx1 p o) m (plainFn (keepNames p) fn) res) := by
  unfold endPhase
  rw [plain_muts hk]
  have hid : ∀ l : List Expr, l.map (sub false) = l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, ih]; rfl
  have hens := sx_ensures hc ih hm fn false (plainFn (keepNames p) fn).ensure (by rw [hid]; rfl)
  have tail : Sim (KX (loanedNames p) false) Rc (do
      forIn fn.ensure PUnit.unit fun c _ => do
        match ← evalExpr (cx0 p o) n c with
        | .bool true => pure (ForInStep.yield PUnit.unit)
        | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
        | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit)
      let finals ← List.mapM (fun x => readVar x.name) (List.filter (fun x => x.isMutable) fn.params)
      pure (res, finals)) (do
      forIn (plainFn (keepNames p) fn).ensure PUnit.unit fun c _ => do
        match ← evalExpr (cx1 p o) m c with
        | .bool true => pure (ForInStep.yield PUnit.unit)
        | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
        | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit)
      let finals ← List.mapM (fun x => readVar x.name) ([] : List Param)
      pure (res, finals)) :=
    Sim.bind' (Sim.mono hens fun _ _ _ => trivial) fun _ _ _ =>
      Sim.bind' (SX.readsVsNone _) fun _ _ _ => Sim.pure' rfl
  dsimp only
  split
  · exact Sim.bind' (SX.declare' _ _ _) fun _ _ _ => tail
  · exact tail

theorem call_succ (w : Bool) (fn : Fn) (hfn : fn ∈ p.fns) (hk : keeps fn = false) (vs : List Val) :
    Sim (KX (loanedNames p) w) Rc (callFn (cx0 p o) (n + 1) fn vs) (callFn (cx1 p o) (m + 1) (plainFn (keepNames p) fn) vs) := by
  have hpp := plain_params_of (K := keepNames p) hk
  rw [callFn_eq, callFn_eq, stackMut_of_none (hk),
    stackMut_of_none (by rw [hpp]; exact plainParams_noMut fn.params), unwindMut_of_none _ (hk),
    unwindMut_of_none _ (by rw [hpp]; exact plainParams_noMut fn.params)]
  have hl : (plainFn (keepNames p) fn).params.length = fn.params.length := by simp [hpp, plainParams]
  rw [hl]
  by_cases hc' : (fn.params.length != vs.length) = true
  · simp only [hc', ↓reduceIte]
    exact Sim.ofBad (Bad.bindL (bad_stuck _))
  · simp only [hc', Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine frame5 fun s0 s he hs => ?_
    subst s
    rw [callInner_eq, callInner_eq, bindParams_plain fn (plainFn (keepNames p) fn) hpp]
    have hS : (KS p fn none).S s0 s0 := ⟨⟨rfl, by rw [he]; exact .nil⟩, by rw [he]; exact Inv.nil p fn,
      fun _ h => by cases h⟩
    have hE : ∀ e e' t0 t, (KS p fn none).G e → (KS p fn none).E e e' t0 t → (KS p fn none).S t0 t →
        KE.G e ∧ KE.E e e' t0 t ∧ KE.S t0 t := fun e e' t0 t hg he hs => ⟨hg, he, hs.1.1⟩
    refine Sim2.bindTo (SS.bindParams' hc hfn vs) (fun _ _ _ => ?_) hE (fun _ h => h) s0 s0 hS
    refine Sim2.bindTo (ss_reqLoop hc ih hm fn (plainFn (keepNames p) fn) rfl) (fun _ _ _ => ?_) hE (fun _ h => h)
    refine Sim2.attemptTo (ih.block fn hfn none (.inl rfl) m hm fn.body (bok_body hc hfn))
      (fun r r' t0 t hg hs hr => ?_) (fun e he => ?_)
    · have : r' = r := by
        cases r <;> cases r' <;> first | rfl | exact hr.elim | (cases hr; rfl)
      subst r'
      rw [resultOf_plain]
      have h1 : Sim (KX (loanedNames p) false) Rc (resultOf fn r >>= endPhase (cx0 p o) n fn)
          (resultOf fn r >>= endPhase (cx1 p o) m (plainFn (keepNames p) fn)) :=
        Sim.bind' (SX.resultOf' fn r) fun a b h => by subst h; exact sx_endPhase_plain hc ih hm fn hk a
      refine SimAt.weakenEnd (h1 t0 t hs.1) (fun _ h => h) (fun _ _ _ _ h => h) fun _ _ h => h.1
    · cases e <;> first | exact absurd trivial he | exact Bad.bindL (Bad.throw' he)

end succ

end Deloan
end Core
