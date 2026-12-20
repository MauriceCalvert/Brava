/-
Featherweight Brava — expressions of a proven program raise no logic panic
(towards T7).

For an expression the proof layer accepts (`aexpr`) and `Check` types, in a
frame the abstract state covers and `Check`'s environment describes, every
run raises no logic panic, and a value it returns is admitted by the
abstract result, fits `MAX_LENGTH`, and is valid for its static type
(positions, R51). Calls are taken from the hypothesis `CallOK` (the
function-level induction supplies it).
-/
import Featherweight.EnsCond

namespace Core

open Core.Proof

/-! ### `proveRequiresAt` is sound (finding #779) -/

section reqAt
open Core.Proof.RelDom

/-- **One `require` at a call is sound** (finding #779). `reqAt` holds and `c` evaluates to
`false` in the callee's frame: the frame's facts of `c` false hold under the valuation that
reads each renamed atom from the caller's agreeing valuation (the parameter holds the
argument variable's number or length) and every other atom from one of the callee frame, so
their renaming holds of the caller's valuation beside the caller's facts, which the box
refutes. -/
theorem reqChk_sound {cx : Ctx} {fc : PCx} (hP : fc.prog = cx.prog) {st frame : AState}
    {σ : List (String × String × Ty)} {Γe env : List (String × Binding)} {g : RelDom.Facts}
    (hst : Covers st Γe) (hF : FHolds cx.prog fc.fs Γe) (hfr : Covers frame env)
    (hσ : ∀ p y t, σ.lookup p = some (y, t) → ∃ v w, (Γe.lookup y).bind (·.val) = some v ∧
      (env.lookup p).bind (·.val) = some w ∧ ConfOK t v w)
    (hG : FHolds cx.prog g env) : reqChk fc st σ g = false := by
  obtain ⟨ρ', hρ', hbx⟩ := exists_agree (pg := cx.prog) hst
  obtain ⟨ρ0, hρ0, -⟩ := exists_agree (pg := cx.prog) hfr
  let ρ : Atom → Int := fun a => match renAtom σ a with
    | some b => ρ' b
    | none => ρ0 a
  have hr : ∀ a b, renAtom σ a = some b → ρ a = ρ' b := by
    intro a b hb; simp only [ρ, hb]
  have hag0 : VarAgree ρ env ∧ CallAgree cx.prog ρ env := by
    refine ⟨fun p a w m hp hw hm => ?_, fun f ys vs m hc ha hv => by
      cases hb : renAtom σ (f, callF :: ys) with
      | none => simp only [ρ, hb]; exact hρ0.2.1 f ys vs m hc ha hv
      | some b =>
        simp only [ρ, hb]
        obtain ⟨zs, hzs, rfl⟩ := renAtom_call hb
        refine hρ'.2.1 f zs vs m hc (renArgs_vals (fun p z t w hl hcid hw => ?_) hzs ha) hv
        obtain ⟨v1, w1, hv1, hw1, hcf1⟩ := hσ p z t hl
        rw [hw] at hw1; cases hw1
        rw [conf_id hcid hcf1]; exact hv1⟩
    cases hb : renAtom σ a with
    | none => simp only [ρ, hb]; exact hρ0.1 p a w m hp hw hm
    | some b =>
      rw [hr a b hb]
      obtain ⟨y, t, hl, rfl, hk⟩ := renAtom_some (atomOf_not_call p a hp) (mulDec_atomOf hp) hb
      obtain ⟨v, w0, hv, hw0, hcf0⟩ := hσ a.1 y t hl
      rw [pathVal_atom _ p a hp] at hw
      unfold pathValA at hw
      rw [hw0] at hw
      rcases hk with ⟨h2 | ⟨h2, hky⟩, ht⟩ | ht | ⟨hci, hnc0, hnp, hnq, -⟩
      rotate_left 3
      · -- a numeric path of a parameter that binds identically: the same value (finding #856)
        rw [conf_id hci hcf0] at hw
        have hnc : callF ∉ a.2 := fun hm' => atomOf_noCall p a hp hm'
        have hnm : mulF ∉ a.2 := atomOf_noMul p a hp
        refine hρ'.1 (extPath (.var y) a.2) (y, a.2) w m ?_ ?_ hm
        · simpa using extPath_atom a.2 (.var y) (y, []) hnc hnm hnp hnq rfl
        · rw [extPath_val, show pathVal Γe (.var y) = some v by simpa [pathVal] using hv]
          exact hw
      · rw [h2] at hw ⊢
        simp only [List.foldl_nil, Option.some.injEq] at hw
        subst hw
        rw [conf_num ht hcf0] at hm
        exact hρ'.1 (.var y) (y, []) v m rfl (by simpa [pathVal] using hv) hm
      · -- a power of a parameter that keeps numbers (finding #996): the same exponent
        rw [h2] at hw ⊢
        simp only [List.foldl_cons, List.foldl_nil] at hw
        rw [conf_num ht hcf0] at hw
        refine hρ'.1 (.prim .ipow [.val (.int 2), .var y]) (y, [powF]) w m (by simp [atomOf, hky]) ?_ hm
        simp only [pathVal]
        rw [show (Γe.lookup y).bind (·.val) = some v by simpa [pathVal] using hv]
        exact hw
      · obtain ⟨fs, t', h2, hnp, hnq, hat, ht⟩ := ht
        have hnc : callF ∉ fs := fun hm' =>
          atomOf_noCall p a hp (by rw [h2]; exact List.mem_append_left _ hm')
        have hnm : mulF ∉ fs := fun hm' =>
          atomOf_noMul p a hp (by rw [h2]; exact List.mem_append_left _ hm')
        rw [h2] at hw ⊢
        rw [List.foldl_append] at hw
        simp only [List.foldl_cons, List.foldl_nil] at hw
        obtain ⟨v', w', hv', hw', hc'⟩ := conf_path fs t t' v w0 hcf0 hat
        rw [hw', conf_len ht hc'] at hw
        refine hρ'.1 (.prim .count [extPath (.var y) fs]) (y, fs ++ [countF]) w m ?_ ?_ hm
        · simp [atomOf, extPath_atom fs (.var y) (y, []) hnc hnm hnp hnq rfl]
        · simp only [pathVal]
          rw [extPath_val, show pathVal Γe (.var y) = some v by simpa [pathVal] using hv, hv']
          exact hw
  have hag := withMuls_agree hag0.1 hag0.2
  have hr' : ∀ a b, renAtom σ a = some b → withMuls ρ a = ρ' b :=
    withMuls_ren (fun a b h _ => hr a b h) hρ'.2.2
  unfold reqChk
  exact infeasibleWith_sound
    (fun f hf => (List.mem_append.mp hf).elim (hF ρ' hρ' f) (mulScale_holds hbx hρ'.2.2 (hF ρ' hρ') f))
    (renFacts_holds hr' (hG _ hag)) hbx

/-- **One `require` at a call is sound** (finding #779, #1360). -/
theorem reqAt1_sound {cx : Ctx} (ho : OracleFits cx) {fc : PCx} (hP : fc.prog = cx.prog) {st frame : AState}
    {σ : List (String × String × Ty)} {Γe env : List (String × Binding)} {c : Expr}
    (hst : Covers st Γe) (hF : FHolds cx.prog fc.fs Γe) (hfr : Covers frame env) (hfit : EnvFits env)
    (hσ : ∀ p y t, σ.lookup p = some (y, t) → ∃ v w, (Γe.lookup y).bind (·.val) = some v ∧
      (env.lookup p).bind (·.val) = some w ∧ ConfOK t v w)
    (h : reqAt1 fc st σ frame c = true) : ¬ Evals cx env c (.bool false) := by
  intro he
  unfold reqAt1 at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact provenX_sound ho hP hfr hfit h (he)
  obtain ⟨n, s1, s2, hs1, hrun⟩ := he
  subst hs1
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨_, h | h⟩ := h
  · have hcf := condFactsC_sound (fc := fc) hfr hrun hP
    rw [reqChk_sound hP hst hF hfr hσ hcf] at h
    exact Bool.false_ne_true h
  · unfold reqEq at h
    split at h
    · rename_i l r
      simp only [Bool.and_eq_true] at h
      rw [hP] at h
      obtain ⟨_, _, va, vb, _, _, hA, hB, hne, hk⟩ := eval_eqF hrun
      by_cases hlt : ∀ x y, RelDom.numOf va = some x → RelDom.numOf vb = some y → x - y ≤ -1
      · have hf := fholds_of_factOK (diffFact_fwd (k := -1) hfr hA hB hlt)
        rw [reqChk_sound hP hst hF hfr hσ hf] at h
        exact Bool.false_ne_true h.1
      · have hgt : ∀ x y, RelDom.numOf va = some x → RelDom.numOf vb = some y → y - x ≤ -1 := by
          intro x y hx hy
          have hxy : x ≠ y := num_ne hx hy hne hk
          by_cases hc' : y - x ≤ -1
          · exact hc'
          exfalso
          apply hlt
          intro x' y' hx' hy'
          rw [hx] at hx'; rw [hy] at hy'; cases hx'; cases hy'
          omega
        have hf := fholds_of_factOK (diffFact_swap (k := -1) hfr hA hB hgt)
        rw [reqChk_sound hP hst hF hfr hσ hf] at h
        exact Bool.false_ne_true h.2
    · exact Bool.false_ne_true h

theorem reqAt_cases {fc : PCx} {st frame : AState} {σ : List (String × String × Ty)} {c : Expr}
    (h : reqAt fc st σ frame c = true) : reqAt1 fc st σ frame c = true ∨
      ∃ a b, c = .prim .and [a, b] ∧ reqAt fc st σ frame a = true ∧ reqAt fc st σ frame b = true := by
  unfold reqAt at h
  split at h
  next a b =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inl h
    · simp only [Bool.and_eq_true] at h
      exact .inr ⟨a, b, rfl, h.1, h.2⟩
  next => exact .inl h

/-- `reqAt` is sound: `reqAt1`, or each operand of a conjunction. -/
theorem reqAt_sound {cx : Ctx} (ho : OracleFits cx) {fc : PCx} (hP : fc.prog = cx.prog) {st frame : AState}
    {σ : List (String × String × Ty)} {Γe env : List (String × Binding)}
    (hst : Covers st Γe) (hF : FHolds cx.prog fc.fs Γe) (hfr : Covers frame env) (hfit : EnvFits env)
    (hσ : ∀ p y t, σ.lookup p = some (y, t) → ∃ v w, (Γe.lookup y).bind (·.val) = some v ∧
      (env.lookup p).bind (·.val) = some w ∧ ConfOK t v w) :
    ∀ c, reqAt fc st σ frame c = true → ¬ Evals cx env c (.bool false) := by
  suffices H : ∀ n c, sizeOf c < n → reqAt fc st σ frame c = true → ¬ Evals cx env c (.bool false) from
    fun c => H _ c (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro c hc; omega
  | succ n ih =>
    intro c hc h he
    rcases reqAt_cases h with h1 | ⟨a, b, rfl, ha, hb⟩
    · exact reqAt1_sound ho hP hst hF hfr hfit hσ h1 he
    · have hsa : sizeOf a < n := by simp at hc; omega
      have hsb : sizeOf b < n := by simp at hc; omega
      rcases Evals.and he with ⟨hea, _⟩ | ⟨_, heb⟩
      · exact ih a hsa ha hea
      · exact ih b hsb hb heb

theorem proveRequiresAt_ok {fc : PCx} {st : AState} {σ : List (String × String × Ty)} {f : Fn}
    {frame : AState} (h : proveRequiresAt fc st σ f frame = .ok ()) :
    ∀ r ∈ f.require, reqAt fc st σ frame r = true := by
  unfold proveRequiresAt at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨u, h, _⟩ := h
  revert u h
  generalize f.require = l
  intro u h
  induction l generalizing u with
  | nil => intro r hr; cases hr
  | cons c l ih =>
      rw [List.forIn_cons] at h
      by_cases hc : reqAt fc st σ frame c = true
      · simp only [hc, if_true] at h
        simp only [bind, Except.bind, pure, Except.pure] at h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hc
        · exact ih _ h r hr
      · simp [hc, unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- **A call's `require` from the caller's facts** (finding #779): what `proveRequiresAt`
accepts, with the caller's state covering its frame `Γe`, its facts holding there, and each
argument that is a variable `y` evaluated to `y`'s value, is `ReqOK`. -/
theorem reqOK_at {cx : Ctx} (ho : OracleFits cx) {fc : PCx} (hP : fc.prog = cx.prog) {st frame : AState} {f : Fn}
    {names : List (Option String)} {vs : List Val} {Γe : List (String × Binding)}
    (hq : proveRequiresAt fc st (argRen f names) f frame = .ok ()) (hst : Covers st Γe)
    (hF : FHolds cx.prog fc.fs Γe)
    (hargs : ∀ (i : Nat) y, names[i]? = some (some y) → ∃ v, vs[i]? = some v ∧ (Γe.lookup y).bind (·.val) = some v) :
    ReqOK cx f frame vs :=
  .inr fun _ hfr hfit hpv c hc =>
    reqAt_sound ho hP hst hF hfr hfit (argRen_link hargs hpv) c (proveRequiresAt_ok hq c hc)
end reqAt

/-- Calls of fuel `n` are sound: for a function of the program other than a `release` function
(only a release invokes one, R-15-WITH-18; `callRelease`), arguments
the caller's abstractions admit and whose closures are the program's, and a
`require` proven (`ReqOK`). -/
def CallOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fn : Fn) (vs : List Val) (avs : List AVal) (frame : AState) (s : St),
    cx.prog.fns.find? (·.name == fn.name) = some fn → fn.releases = none →
    All2 (fun a w => Conc a w ∧ Fits w) avs vs →
    All2 (fun (q : Param) w => CloTy cx.prog q.ty w) fn.params vs →
    FrameOf fn avs frame → ReqOK cx fn frame vs →
    CPost cx.prog fn frame vs s.env ((ExceptT.run (callFn cx n fn vs)).run s)

/-- Expressions of fuel `n` are sound (T7 for expressions). -/
def ExprOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st : AState) (Γ : Env) (s : St) (e : Expr) (r : AVal) (T : Ty) (ap : Bool),
    fcP.prog = cx.prog → fcC.prog = cx.prog → EInv cx.prog st Γ s.env → RelDom.FHolds cx.prog fcP.fs s.env →
    aexpr fcP st e = .ok r → TypedAt fcC Γ ap e T →
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx n e)).run s)

end Core
