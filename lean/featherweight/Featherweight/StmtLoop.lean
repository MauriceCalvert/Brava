
/-
Featherweight Brava — `while` loops of a proven program raise no logic panic
(towards T7).
-/
import Featherweight.TripRun
import Featherweight.FrameGrow

namespace Core

open Core.Proof


/-- The head a loop is analysed from: the ordinary one, or a counted loop's, narrowed by the
trip-count rule (R-10-INVARIANT-1), when the frame satisfies the relational invariant after
`j` completed iterations within the trip count; `leave` narrows the states the loop is left in by
an `exit` (nothing, or the least and greatest number of updates, `tripLeave`). -/
def LoopHead (fn : Fn) (st0 head0 : AState) (body : List Stmt) (head : AState) (leave : AState → AState) (fbo : Flow)
    (env : List (String × Binding)) : Prop :=
  (head = head0 ∧ leave = id) ∨ (fbo.next = [] ∧ ∃ pre h i k down J, countedLoop body = some (pre, h, i, k, down) ∧
    tripMax fn st0 head0 pre h i k down = some J ∧ tripHead fn st0 head0 body = some head ∧
    leave = tripLeave fn st0 head0 body ∧ ∃ j, j ≤ J ∧ TripInvAt st0 head0 pre i k down j env)

/-- The carried facts an iteration kept (`carryKept`) hold where its facts do. -/
theorem fholds_carryKept {pg : Program} {carry fs : RelDom.Facts} {env : List (String × Binding)}
    (hk : carryKept carry fs = true) (hf : RelDom.FHolds pg fs env) : RelDom.FHolds pg carry env := by
  intro ρ hρ g hg
  simp only [carryKept, List.all_eq_true] at hk
  obtain ⟨h, hh, hd⟩ := List.any_eq_true.mp (hk g hg)
  obtain ⟨h1, h2⟩ := of_decide_eq_true hd
  have := hf ρ hρ h hh
  simp only [RelDom.Lin.eval] at this ⊢
  rw [h1]
  omega

/-- The carried facts are facts before the loop (`kill` keeps a sublist). -/
theorem loopCarry_sub {body : List Stmt} : ∀ {fs : RelDom.Facts}, ∀ g ∈ loopCarry fs body, g ∈ fs := by
  unfold loopCarry
  generalize assignedIn body = xs
  induction xs with
  | nil => intro fs g hg; exact hg
  | cons x xs ih =>
      intro fs g hg
      simp only [List.foldl_cons] at hg
      have := ih g hg
      split at this
      · exact (List.mem_filter.mp this).1
      · exact (List.mem_filter.mp this).1

/-- Loops of fuel `m` are sound, from any head whose frame is related to the
loop's entry frame. -/
def LoopOK (cx : Ctx) (m : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st0 head head0 : AState) (leave : AState → AState) (Γ0 : Env) (env0 : List (String × Binding)) (c : Expr)
    (invs : List Expr) (carry : RelDom.Facts) (body : List Stmt) (fb0 : Flow) (rbody : Option Env) (s : St),
    fcP.prog = cx.prog → fcC.prog = cx.prog → fcC.fn = fcP.fn →
    SInv cx.prog st0 Γ0 env0 → NDE Γ0 →
    (∀ inv ∈ invs, ¬ Evals cx env0 inv (.bool false)) →
    acheckAll fcP (loopHead0 st0 body) invs = .ok (some head0) →
    LoopHead fcP.fn st0 head0 body head leave (fb0.outer st0.length) s.env →
    (∃ a, aexpr (fcP.withF []) head c = .ok a) →
    (∀ s', refine head c true = some s' → ablock fcP { b := s', f := carry ++ reqFacts fcP head invs ++ condFactsC fcP head c true } body = .ok fb0) →
    (refine head c true = none → fb0 = Flow.stop) →
    (∀ x ∈ fb0.fall.toList ++ fb0.next, carryKept carry (x.outerF st0.length).f = true) →
    (∀ x ∈ fb0.fall.toList ++ fb0.next, ∀ inv ∈ invs,
      provenF fcP (x.outerF st0.length).f (x.outerF st0.length).b inv = true) →
    ownersUntouched Γ0 body "loop" = .ok () →
    check fcC (loopHead Γ0 body) false c .boolean = .ok () →
    (∀ inv ∈ invs, check fcC (loopHead Γ0 body) false inv .boolean = .ok ()) →
    checkBlock (loopCx fcC Γ0 body) (loopHead Γ0 body) body = .ok rbody →
    Ext (Kof [.while c invs body]) Γ0 (loopHead Γ0 body) → NDE (loopHead Γ0 body) →
    All2 (VRel (assignedIn body)) env0 s.env → All2 (GRel (growSet body)) env0 s.env →
    RInv cx.prog (loopHead Γ0 body) s.env →
    RelDom.FHolds cx.prog carry s.env →
    (∃ sk : AFState, ((sk = .ofB st0 ∧ s.env = env0) ∨ ∃ y ∈ fb0.fall.toList ++ fb0.next,
      sk = y.outerF st0.length) ∧ Covers sk.b s.env ∧ RelDom.FHolds cx.prog sk.f s.env) →
    SPost cx.prog fcP (.ofB st0) Γ0 env0 [.while c invs body] { fall := loopLeave fcP invs carry head c fb0 st0.length leave } (some (loopHead Γ0 body))
      ((ExceptT.run (execWhile cx m c invs body)).run s)

theorem loopOK_zero (cx : Ctx) : LoopOK cx 0 := by
  unfold LoopOK
  intros
  unfold execWhile; trivial

/-- `return` and panic completions through a scope (`spost_scope` without the
flow arguments, which only fall, `next` and `exit` use). -/
theorem spost_scope_rp {fc : PCx} {st stb : AFState} {Γ Γb : Env} {env0 envb : List (String × Binding)}
    {b b' : List Stmt} {fl fl' : Flow} {r r' : Option Env} {e : Signal} {s1 : St}
    (he : (∃ v, e = .ret v) ∨ ∃ p, e = .panic p)
    (h0 : SInv pg st.b Γ env0) (hbase : Aligned st.b env0 stb.b envb) (hΓb : Ext (Kof b') Γ Γb) (hK : KSub b (Kof b'))
    (h : SPost pg fc stb Γb envb b fl r (.error e, s1)) :
    SPost pg fc st Γ env0 b' fl' r' (.error e, { s1 with env := kept env0 s1.env }) := by
  have e0 := hbase.2.2.2.1
  have n0 := hbase.2.2.2.2
  rcases he with ⟨v, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨st', Γ', envr, pre, a, a', t, ha, he, hle, hk, rest⟩ := h
    have hle' := Nat.le_trans e0 hle
    refine ⟨st', Γ', envr, pre ++ pushed env0 s1.env, a, a', t, ha.rebase hbase hΓb hK, ?_, ?_, ?_, rest⟩
    · show envr = (pre ++ pushed env0 s1.env) ++ kept env0 s1.env
      rw [List.append_assoc, pushed_kept]; exact he
    · show env0.length ≤ (kept env0 s1.env).length
      rw [kept_length hle']; exact Nat.le_refl _
    · show (kept env0 (kept env0 s1.env)).map Prod.fst = _
      rw [kept_idem]; exact kept_names_trans e0 hle n0 hk
  · obtain ⟨hn', Γ', hr, hnd', hext, hle, hk⟩ := h
    have hle' := Nat.le_trans e0 hle
    have hk' := kept_names_trans e0 hle n0 hk
    have hext' : Ext (Kof b').pan Γ Γ' := hΓb.toPan.trans (Ext.monoP hK hext)
    refine ⟨hn', restrict Γ Γ', RInv.pop h0.r hr hk' hext' hnd', hnd'.drop _,
      ⟨[], _, rfl, ext_restrict hext'⟩, ?_, ?_⟩
    · show env0.length ≤ (kept env0 s1.env).length
      rw [kept_length hle']; exact Nat.le_refl _
    · show (kept env0 (kept env0 s1.env)).map Prod.fst = _
      rw [kept_idem]; exact hk'

theorem joinOpt_shape'_fold {S : List (String × Ty)} {xs : List AState} {acc : Option AState}
    (ha : ∀ y, acc = some y → AState.shape y = S) (hxs : ∀ y ∈ xs, AState.shape y = S) :
    ∀ y, xs.foldl (fun acc s => joinOpt acc (some s)) acc = some y → AState.shape y = S :=
  foldl_joinOpt xs acc ha hxs

theorem hasPosition_of_positionList {t : Ty} (h : t.positionList?.isSome) : t.hasPosition = true := by
  unfold Ty.positionList? at h; split at h <;> simp_all [Ty.hasPosition]

/-- **The runtime invariant at the next head.** After an iteration, `Check`'s
environment at the point reached relates to the head's: a position live at the
head was not killed (its list's length is unchanged, it was not lent, no owner
was touched), so it is still live. -/
theorem rinv_head {fc : FnCx} {Γ0 Γ' : Env} {body : List Stmt} {rbody : Option Env}
    {env : List (String × Binding)} (hown : ownersUntouched Γ0 body "loop" = .ok ())
    (hcb : checkBlock fc (loopHead Γ0 body) body = .ok rbody) (hndd : NDE (loopHead Γ0 body))
    (hext : Ext (Kof body) (loopHead Γ0 body) Γ') (hnd' : NDE Γ')
    (h : RInv pg (restrict (loopHead Γ0 body) Γ') env) : RInv pg (loopHead Γ0 body) env := by
  have hm := ext_restrict hext
  refine h.transfer (fun y vi hl => ?_) (fun y via hl => ?_)
  · obtain ⟨vi', hl', _, ht', hr', _⟩ := hext.lookup hnd' hl
    refine ⟨vi', restrict_lookup_of hext hnd' hl hl', ht', hr', fun hd hpl => ?_⟩
    -- the head's environment and the entry's
    have hlΓd := hl
    unfold loopHead killPositions at hl
    rw [lookup_markDead, lookup_markDead] at hl
    obtain ⟨vi1, hl1, he1⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨vi0, hl0, he0⟩ := Option.map_eq_some_iff.mp hl1
    have hlc : ∀ xs, vi.ty.positionList? = some xs → xs ∉ lengthChangedIn body := by
      -- its list's length is unchanged: otherwise `killPositions` killed it
      intro xs hxs hm'
      have hml : (markDead Γ0 (deadAtHead Γ0 body)).lookup y = some vi1 := by
        rw [lookup_markDead, hl0]; exact congrArg some he0
      have hty1 : vi1.ty = vi.ty := by rw [← he1]; split <;> rfl
      obtain ⟨vd, hld, hdd⟩ := killPositions_dead hml (hty1 ▸ hxs) hm'
      unfold loopHead at hlΓd
      rw [hlΓd] at hld; cases hld; rw [hd] at hdd; cases hdd
    have hlnot : y ∉ tryLoanedIn body := by
      -- it was not lent in a `try`: such a name is plain, so dead at the head
      intro hln
      have hpl0 := checkBlock_loaned_plain hcb hndd (tryLoaned_loaned hln) hlΓd fun hm' hro =>
        ownersUntouched_ok hown y hm' vi0 hl0
          ((show vi.role = vi0.role by rw [← he1, ← he0]; split <;> split <;> rfl) ▸ hro)
      have hr0 : vi0.role = .plain := by
        have : vi.role = vi0.role := by rw [← he1, ← he0]; split <;> split <;> rfl
        rw [← this]; exact hpl0
      have ht0 : vi.ty = vi0.ty := by rw [← he1, ← he0]; split <;> split <;> rfl
      have hfil : (deadAtHead Γ0 body).contains y = true := by
        simp only [deadAtHead, loopCand, List.contains_iff_mem, List.mem_filter]
        refine ⟨⟨hln, by rw [hl0]; simp [hr0]⟩, ?_⟩
        rw [hl0]; simp [← ht0, hasPosition_of_positionList hpl]
      rw [← he0] at he1
      simp only [hfil, ↓reduceIte] at he1
      rw [← he1] at hd
      split at hd <;> cases hd
    have hown' : ¬ (y ∈ ownersTouched body ∧ vi.role = .withOwner) := by
      -- no owner was touched
      rintro ⟨hm', hro⟩
      have : vi.role = vi0.role := by rw [← he1, ← he0]; split <;> split <;> rfl
      exact ownersUntouched_ok hown y hm' vi0 hl0 (this ▸ hro)
    obtain ⟨vk, hlk, hdk, htk⟩ := live_keep hext hnd' hlΓd hd hpl hlc hlnot hown'
    rw [hl'] at hlk; cases hlk; exact hdk
  · have hy : y ∈ (loopHead Γ0 body).map Prod.fst := hm.rv_names ▸ mem_names_of_lookup hl
    obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hy)
    obtain ⟨via', hl', _, ht', _⟩ := hm.rv_lookup hvi
    rw [hl] at hl'; cases hl'
    exact ⟨vi, hvi, ht'.symm⟩

/-- One more `exit` joined into the state a loop is left in: the shape stays. -/
theorem loopLeaveStep_shape {S : List (String × Ty)} {n : Nat} {leave : AState → AState}
    (hl : ∀ x, AState.shape (leave x) = AState.shape x) {y : AFState} (hy : AState.shape (y.outerF n).b = S)
    {acc : Option AFState} (h : ∀ x, acc = some x → AState.shape x.b = S) :
    ∀ x, loopLeaveStep n leave acc y = some x → AState.shape x.b = S := by
  intro x hx
  unfold loopLeaveStep at hx
  cases hacc : acc with
  | none =>
      rw [hacc] at hx
      simp only [Option.some.injEq] at hx; subst hx
      exact (hl _).trans hy
  | some a =>
      rw [hacc] at hx
      simp only [Option.some.injEq] at hx; subst hx
      have ha := h a hacc
      show AState.shape (a.b.join _) = S
      rw [AState.shape_join (ha.trans (((hl _).trans hy).symm))]
      exact ha

/-- **The state a loop is left in covers the frame, and holds its facts.** Where the state so far or
one of the `exit`s still to join is the one the frame comes from, the fold of `loopLeaveStep` ends in a
state with the property `P` (kept by joins) and the facts `H` (kept by `factsJoin`). -/
theorem foldl_loopLeaveStep_P {st0 : AState} {n : Nat} {leave : AState → AState}
    {P : AState → Prop} {H : RelDom.Facts → Prop} (hP : JoinStable st0 P)
    (hH : ∀ a b, (H a → H (RelDom.factsJoin a b)) ∧ (H b → H (RelDom.factsJoin a b)))
    (hl : ∀ x, AState.shape (leave x) = AState.shape x) :
    ∀ (exits : List AFState), (∀ y ∈ exits, AState.shape (y.outerF n).b = AState.shape st0) →
    ∀ (acc : Option AFState), (∀ a, acc = some a → AState.shape a.b = AState.shape st0) →
      ((∃ a, acc = some a ∧ P a.b ∧ H a.f) ∨ ∃ y ∈ exits, P (leave (y.outerF n).b) ∧ H (y.outerF n).f) →
      ∃ z, exits.foldl (loopLeaveStep n leave) acc = some z ∧ P z.b ∧ H z.f
  | [], _, acc, _, h => by
      rcases h with ⟨a, ha, hp, hf⟩ | ⟨_, hy, _⟩
      · exact ⟨a, ha, hp, hf⟩
      · cases hy
  | y :: ys, hx, acc, hacc, h => by
      have hy := hx y (List.mem_cons_self ..)
      have hsh := loopLeaveStep_shape hl hy hacc
      refine foldl_loopLeaveStep_P hP hH hl ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (loopLeaveStep n leave acc y) hsh ?_
      have hyb : AState.shape (leave (y.outerF n).b) = AState.shape st0 := (hl _).trans hy
      rcases h with ⟨a, ha, hp, hf⟩ | ⟨w, hw, hpw, hfw⟩
      · refine .inl ?_
        unfold loopLeaveStep
        rw [ha]
        exact ⟨_, rfl, (hP a.b _ (hacc a ha) hyb).1 hp, (hH a.f _).1 hf⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · refine .inl ?_
          unfold loopLeaveStep
          cases hac : acc with
          | none => exact ⟨_, rfl, hpw, hfw⟩
          | some a => exact ⟨_, rfl, (hP a.b _ (hacc a hac) hyb).2 hpw, (hH a.f _).2 hfw⟩
        · exact .inr ⟨w, hw, hpw, hfw⟩

section loop
variable {cx : Ctx} {m : Nat}

theorem loopOK_succ (ho : OracleFits cx) (ihE : ExprOK cx m) (ihB : BlockOK cx m) (ihL : LoopOK cx m) :
    LoopOK cx (m + 1) := by
  intro fcP fcC st0 head head0 leave Γ0 env0 c invs carry body fb0 rbody s hP hC hfn hs0 hnd0 hpe hhead hlh hca hfb hfb0 hkc hpr hown hcc
    hci hcb hextd hndd hrel hrelG hrd hH hsk
  rw [execWhile]
  -- the invariants: no logic panic, and the head covers the frame
  have hsH := hs0.havocAt hrel (weaker_trans (weaker_markDead Γ0 _) (weaker_markDead _ _)) hrd.fits hrd.nd
    hrd.hasTy hrd.valty (fun y hy vi hl => by
      obtain ⟨vi', hl', hty, hro⟩ := (SeesTR.markDead.trans SeesTR.killPositions) y vi hl
      rw [← VarInfo.typedB_congr hro hty]
      exact checkBlock_assigned_typed hcb hndd hy hl') hrd.clo |>.growAt hs0.covers hrelG
  have hinv := invs_ok ho ihE hP hC invs _ s (some head0) hsH (fun inv hi => by
      obtain ⟨sk, hsk, hcov, hF⟩ := hsk
      rcases hsk with ⟨rfl, he0⟩ | ⟨y, hy, rfl⟩
      · exact he0 ▸ hpe inv hi
      · exact provenF_sound ho hcov hrd.fits hF hP (hpr y hy inv hi)) hci hhead
  have hlen0 : env0.length = s.env.length := All2.length' hrel
  have hnames0 : s.env.map Prod.fst = env0.map Prod.fst := hrel.vrel_names
  -- a quiet error at a frame with the loop's names
  have quiet : ∀ {e : Signal} {s' : St}, NoLogic e → s'.env = s.env →
      SPost cx.prog fcP (.ofB st0) Γ0 env0 [.while c invs body] { fall := loopLeave fcP invs carry head c fb0 st0.length leave } (some (loopHead Γ0 body))
        (.error e, s') := fun hn he =>
    spost_quiet' hn (he ▸ hrd) hndd hextd (by rw [he, hlen0]; exact Nat.le_refl _)
      (by rw [he]; unfold kept; rw [← hlen0, Nat.sub_self, List.drop_zero]; exact hnames0)
  have hhs0 : AState.shape head0 = AState.shape st0 :=
    (acheckAll_shape invs _ head0 hhead).trans (loopHead0_shape st0 _)
  have hhs : AState.shape head = AState.shape st0 := by
    rcases hlh with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, htr, _⟩
    · exact hhs0
    · exact (tripHead_shape htr).trans hhs0
  have hhl : head.length = st0.length := by simpa [AState.shape] using congrArg List.length hhs
  have hlvs : ∀ x, AState.shape (leave x) = AState.shape x := by
    rcases hlh with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩
    · exact fun _ => rfl
    · exact tripLeave_shape _ st0 head0 body
  -- the shapes of the body's flow
  have hfbok : FlowOK head fb0 := by
    cases hr : refine head c true with
    | none => rw [hfb0 hr]; exact FlowOK.stop _
    | some s' =>
        exact FlowOK.trans (SExt.same (refine_shape (sizeOf c + 1) c true head s' (Nat.lt_succ_self _) hr))
          ((flow_ok_all fcP).2.2.1 { b := s', f := carry ++ reqFacts fcP head invs ++ condFactsC fcP head c true } body fb0 (hfb s' hr))
  have hout : FlowEq st0 (fb0.outer st0.length) := by
    have := hfbok.outer; rw [hhl] at this
    exact ⟨fun x hx => (this.1 x hx).trans hhs, fun x hx => (this.2.1 x hx).trans hhs,
      fun x hx => (this.2.2 x hx).trans hhs⟩
  -- leaving the loop in a state that some state of the leave fold covers
  -- the shapes of the states the loop is left in
  have hexs : ∀ y ∈ fb0.exits, AState.shape (y.outerF st0.length).b = AState.shape st0 := fun y hy =>
    hout.2.2 (y.outer st0.length) (List.mem_map_of_mem hy)
  have hshape : ∀ y, refine head c false = some y → AState.shape y = AState.shape st0 := fun y hy =>
    (refine_shape (sizeOf c + 1) c false head y (Nat.lt_succ_self _) hy).trans hhs
  have hinit : ∀ a, ((refine head c false).map fun y => ({ b := y, f := carry ++ reqFacts fcP head invs ++ condFactsC fcP head c false } : AFState)) = some a →
      AState.shape a.b = AState.shape st0 := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact hshape w hw
  have leaveP : ∀ (s' : St) (y0 : AState),
      ((refine head c false = some y0 ∧
          RelDom.FHolds cx.prog (carry ++ reqFacts fcP head invs ++ condFactsC fcP head c false) s'.env) ∨
        ∃ x ∈ fb0.exits, y0 = leave (x.outerF st0.length).b ∧ RelDom.FHolds cx.prog (x.outerF st0.length).f s'.env) →
      SInv cx.prog y0 (loopHead Γ0 body) s'.env → s'.env.map Prod.fst = env0.map Prod.fst →
      SPost cx.prog fcP (.ofB st0) Γ0 env0 [.while c invs body] { fall := loopLeave fcP invs carry head c fb0 st0.length leave } (some (loopHead Γ0 body))
        (.ok (), s') := by
    intro s' y0 hy0 hsy hn'
    obtain ⟨z, hz, hPz, hHz⟩ := foldl_loopLeaveStep_P (st0 := st0) (n := st0.length) (leave := leave)
      (P := fun y => SInv cx.prog y (loopHead Γ0 body) s'.env) (H := fun fa => RelDom.FHolds cx.prog fa s'.env)
      (fun a b ha hb => ⟨fun h => h.join_left (ha.trans hb.symm), fun h => h.join_right (ha.trans hb.symm)⟩)
      (fun a b => ⟨fun h => RelDom.fholds_factsJoin_left h, fun h => RelDom.fholds_factsJoin_right h⟩)
      hlvs fb0.exits hexs _ hinit (by
        rcases hy0 with ⟨hr, hF⟩ | ⟨x, hx, rfl, hF⟩
        · exact .inl ⟨_, by rw [hr]; rfl, hsy, hF⟩
        · exact .inr ⟨x, hx, hsy, hF⟩)
    have hshz : AState.shape z.b = AState.shape st0 :=
      foldl_loopLeaveStep_shape hlvs fb0.exits hexs _ hinit z hz
    have hlz : z.b.length = st0.length := by simpa [AState.shape] using congrArg List.length hshz
    exact ⟨z, _, hz, rfl, hHz, hPz, hndd, hextd, aligned_same hlz hshz hn'⟩
  refine run_bind_cases (fun u s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · erw [h1] at hinv; exact quiet hinv.2 hinv.1
  erw [h1] at hinv
  obtain ⟨e1, hevs, _, hh, hsh⟩ := hinv
  cases hh
  have hsh0 : SInv cx.prog head0 (loopHead Γ0 body) s1.env := e1 ▸ hsh
  -- a name the analysis knows of is one of the frame's
  have hnmH : ∀ x, (head0.lookup x).isSome → x ∈ s.env.map Prod.fst := fun x hx =>
    isSome_iff_mem.mp (e1 ▸ hsh0.r.inEnv x (hsh0.stΓ x hx))
  have hnmS : ∀ x, (st0.lookup x).isSome → x ∈ s.env.map Prod.fst := fun x hx =>
    hnmH x (by
      obtain ⟨⟨t, a⟩, hl⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨a', hl'⟩ := AState.lookup_shape hhs0.symm hl
      rw [hl']; rfl)
  have hsh1 : SInv cx.prog head (loopHead Γ0 body) s1.env := by
    rcases hlh with ⟨rfl, _⟩ | ⟨_, pre, h, i, k, down, J, hcl, hJ, htr, _, j, hj, hti⟩
    · exact hsh0
    · obtain ⟨pre', _, _, _, _, J', hcl', hJ', rfl⟩ := tripHead_eq htr
      rw [hcl] at hcl'; cases hcl'; rw [hJ] at hJ'; cases hJ'
      exact hsh0.reshape' (tripHead_shape htr)
        (trip_covers hsh0.covers hj (tripInv_lookup' hti fun x _ => by rw [e1]))
  obtain ⟨a, hae⟩ := hca
  have hE := ihE (fcP.withF []) fcC head (loopHead Γ0 body) s1 c a .boolean false hP hC hsh1.einv RelDom.fholds_nil hae (.inr hcc)
  refine run_bind_cases (fun v s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · rw [h2] at hE; exact quiet hE.2 (hE.1.trans e1)
  have hrun := h2
  rw [h2] at hE
  obtain ⟨e2, _, _, _⟩ := hE
  have e21 : s2.env = s.env := e2.trans e1
  split
  · -- the condition failed: leave
    have hev : Evals cx s1.env c (.bool false) := ⟨m, s1, s2, rfl, hrun⟩
    obtain ⟨y0, hrf, hcov⟩ := refine_sound ho _ c false head s1.env (Nat.lt_succ_self _) hsh1.covers
      hsh1.r.fits hev
    have hsy : SInv cx.prog y0 (loopHead Γ0 body) s2.env :=
      e2 ▸ hsh1.reshape' (refine_shape _ c false head y0 (Nat.lt_succ_self _) hrf) hcov
    have hF : RelDom.FHolds cx.prog (carry ++ reqFacts fcP head invs ++ condFactsC fcP head c false) s2.env :=
      e2 ▸ RelDom.fholds_append (RelDom.fholds_append (by rw [e1]; exact hH)
        (reqFacts_sound hsh1.covers hP invs (fun i hi => e1 ▸ hevs i hi)))
        (RelDom.condFactsC_sound hsh1.covers hrun hP)
    exact leaveP s2 y0 (.inl ⟨hrf, hF⟩) hsy (by rw [e21]; exact hnames0)
  · -- the condition held: run the body
    have hev : Evals cx s1.env c (.bool true) := ⟨m, s1, s2, rfl, hrun⟩
    obtain ⟨s', hrf, hcov⟩ := refine_sound ho _ c true head s1.env (Nat.lt_succ_self _) hsh1.covers
      hsh1.r.fits hev
    have hshs := refine_shape _ c true head s' (Nat.lt_succ_self _) hrf
    have hss : SInv cx.prog s' (loopHead Γ0 body) s2.env := e2 ▸ hsh1.reshape' hshs hcov
    have hsl : s'.length = st0.length := by
      simpa [AState.shape] using congrArg List.length (hshs.trans hhs)
    have hB := ihB fcP (loopCx fcC Γ0 body) { b := s', f := carry ++ reqFacts fcP head invs ++ condFactsC fcP head c true } (loopHead Γ0 body) s2 body fb0 rbody hP hC
      hfn hss (e2 ▸ RelDom.fholds_append (RelDom.fholds_append (by rw [e1]; exact hH)
        (reqFacts_sound hsh1.covers hP invs (fun i hi => e1 ▸ hevs i hi)))
        (RelDom.condFactsC_sound hsh1.covers hrun hP)) hndd (hfb s' hrf) hcb
    have hfr := (frameAt cx m).block (assignedIn body) body (fun _ h => h) s2.env s2 (Frame.refl _ hss.r.nd)
    have hKb : KSub body (Kof [.while c invs body]) := KSub.of_flat (fun _ h => flat_while h) (KSub.self _)
    have hrel2 : All2 (VRel (assignedIn body)) env0 s2.env := e21 ▸ hrel
    have hrelG2 : All2 (GRel (growSet body)) env0 s2.env := e21 ▸ hrelG
    have hfrG := (growAt cx m).block (growSet body) body (growSet_safe body) s2.env s2 (GFrame.refl _ hss.r.nd)
    refine run_bind_cases (fun q s3 h3 => ?_) (fun e3 s3 h3 => ?_)
    rotate_left
    · rw [attempt_run] at h3; cases h3
    rw [attempt_run, withScope_run] at h3
    revert hB hfr hfrG h3
    generalize hpB : (ExceptT.run (execBlock cx m body)).run s2 = p
    obtain ⟨qb, sb⟩ := p
    intro hB hfr hfrG h3
    have hq : q = qb := by have := congrArg Prod.fst h3; simp only at this; cases this; rfl
    have hs3 : s3 = { sb with env := kept s2.env sb.env } := (congrArg Prod.snd h3).symm
    subst hq; subst hs3
    have hfr' : Frame (assignedIn body) s2.env sb.env := by cases q <;> exact hfr
    have hrel3 : All2 (VRel (assignedIn body)) env0 (kept s2.env sb.env) :=
      All2.trans' (R := VRel (assignedIn body)) (fun _ _ _ => VRel.trans) hrel2 (Frame.drop hfr')
    have hfrG' : GFrame (growSet body) s2.env sb.env := by cases q <;> exact hfrG
    have hrelG3 : All2 (GRel (growSet body)) env0 (kept s2.env sb.env) :=
      All2.trans' (R := GRel (growSet body)) (fun _ _ _ => GRel.trans) hrelG2 (GFrame.drop hfrG')
    -- what holds at a point the body reached, once its scope is left
    have atBody : ∀ {x Γ'}, AtPoint cx.prog s' (loopHead Γ0 body) s2.env body x Γ' sb.env →
        RInv cx.prog (loopHead Γ0 body) (kept s2.env sb.env) ∧ Covers (kept s' x) (kept s2.env sb.env) ∧
        AState.shape (kept s' x) = AState.shape st0 := by
      intro x Γ' hat
      have hpop := SInv.pop hss hat.1 hat.2.2.2 hat.2.2.1 hat.2.1
      exact ⟨rinv_head hown hcb hndd hat.2.2.1 hat.2.1 hpop.r, hpop.covers, hat.2.2.2.2.1.trans hshs |>.trans hhs⟩
    have hkx : ∀ x : AState, kept s' x = AState.outer x st0.length := fun x => by
      unfold kept AState.outer; rw [hsl]
    -- the facts of a point the body reached, over the loop's variables, once its scope is left
    -- (finding #777)
    have fBody : ∀ {x : AFState} {Γ'}, AtPoint cx.prog s' (loopHead Γ0 body) s2.env body x.b Γ' sb.env →
        RelDom.FHolds cx.prog x.f sb.env → RelDom.FHolds cx.prog (x.outerF st0.length).f (kept s2.env sb.env) := by
      intro x Γ' hat hfx
      have hpop := SInv.pop hss hat.1 hat.2.2.2 hat.2.2.1 hat.2.1
      show RelDom.FHolds cx.prog (RelDom.keepIn ((x.b.outer st0.length).map (·.1)) x.f) _
      refine RelDom.fholds_keepIn (fun z hz => ?_) hfx
      have hz' : z ∈ (kept s' x.b).map Prod.fst := by rw [hkx]; exact hz
      have hk : z ∈ (kept s2.env sb.env).map Prod.fst := by
        obtain ⟨⟨z', t⟩, hm, rfl⟩ := List.mem_map.mp hz'
        have h1 : ((kept s' x.b).lookup z').isSome := List.lookup_isSome_of_mem' hm
        exact isSome_iff_mem.mp (hpop.r.inEnv z' (hpop.stΓ z' h1))
      exact RelDom.lookup_drop_nd _ _ hat.1.r.nd z hk
    cases q with
    | ok u =>
        obtain ⟨x, Γ', hx, _, hfx, hat⟩ := hB
        obtain ⟨hr3, hc3, _⟩ := atBody hat
        -- a counted loop: one more completed iteration, within the trip count
        have hlh' : LoopHead fcP.fn st0 head0 body head leave (fb0.outer st0.length) (kept s2.env sb.env) := by
          rcases hlh with ⟨rfl, hlv⟩ | ⟨hnx, pre, h, i, k, down, J, hcl, hJ, htr, hlv, j, hj, hti⟩
          · exact .inl ⟨rfl, hlv⟩
          · cases u
            obtain ⟨hjJ, hti'⟩ := trip_iter ho hcl hJ hpB (by rw [e2]; exact hsh0.covers) hss.r.fits hss.r.nd
              (fun x hx => by rw [e21]; exact hnmH x hx) hhs0
              (tripInv_lookup' hti fun x _ => by rw [e21])
            exact .inr ⟨hnx, pre, h, i, k, down, J, hcl, hJ, htr, hlv, j + 1, hjJ,
              tripInv_lookup' hti' fun x hx => kept_lookup hfr' (by rw [e21]; exact hnmS x hx)⟩
        have hxm : x ∈ fb0.fall.toList ++ fb0.next := List.mem_append_left _ (by simp [hx])
        exact ihL fcP fcC st0 head head0 leave Γ0 env0 c invs carry body fb0 rbody _ hP hC hfn hs0 hnd0 hpe hhead hlh' ⟨a, hae⟩ hfb hfb0
          hkc hpr hown hcc hci hcb hextd hndd hrel3 hrelG3 hr3 (fholds_carryKept (hkc x hxm) (fBody hat hfx))
          ⟨x.outerF st0.length, .inr ⟨x, hxm, rfl⟩,
            (show Covers (x.b.outer st0.length) _ from hkx x.b ▸ hc3), fBody hat hfx⟩
    | error e =>
        cases e with
        | next =>
            obtain ⟨x, hx, Γ', hfx, hat⟩ := hB
            obtain ⟨hr3, hc3, _⟩ := atBody hat
            -- a counted loop is never left by `next`
            have hlh' : LoopHead fcP.fn st0 head0 body head leave (fb0.outer st0.length) (kept s2.env sb.env) := by
              rcases hlh with ⟨rfl, hlv⟩ | ⟨hnx, _⟩
              · exact .inl ⟨rfl, hlv⟩
              · exfalso
                have hm : x.outer st0.length ∈ (fb0.outer st0.length).next := List.mem_map_of_mem hx
                rw [hnx] at hm; cases hm
            exact ihL fcP fcC st0 head head0 leave Γ0 env0 c invs carry body fb0 rbody _ hP hC hfn hs0 hnd0 hpe hhead hlh' ⟨a, hae⟩ hfb
              hfb0 hkc hpr hown hcc hci hcb hextd hndd hrel3 hrelG3 hr3
              (fholds_carryKept (hkc x (List.mem_append_right _ hx)) (fBody hat hfx))
              ⟨x.outerF st0.length, .inr ⟨x, List.mem_append_right _ hx, rfl⟩, (show Covers (x.b.outer st0.length) _ from hkx x.b ▸ hc3), fBody hat hfx⟩
        | exit =>
            obtain ⟨x, hx, Γ', hfx, hat⟩ := hB
            obtain ⟨hr3, hc3, hsx⟩ := atBody hat
            -- a counted loop left by its test only: the least and greatest number of updates
            have hc3' : Covers (leave (kept s' x.b)) (kept s2.env sb.env) := by
              rcases hlh with ⟨_, rfl⟩ | ⟨hnx, pre, h, i, k, down, J, hcl, hJ, htr, rfl, j, hj, hti⟩
              · exact hc3
              · unfold tripLeave
                rw [hcl]
                dsimp only
                split
                · rename_i J' mm hJ' hm
                  rw [hJ] at hJ'; cases hJ'
                  split
                  · rename_i hxf
                    have hka : ∀ a b, (kept s2.env sb.env).lookup a = some b → st0.get a ≠ .top →
                        sb.env.lookup a = some b := fun a b hb hinit => by
                      have ha : a ∈ s2.env.map Prod.fst := by
                        rw [e21]
                        exact hnmS a (by
                          cases hl : st0.lookup a with
                          | none => simp [AState.get, hl] at hinit
                          | some _ => rfl)
                      rw [kept_lookup hfr' ha] at hb; exact hb
                    refine trip_leave_covers_c (trip_leave_covers hc3 fun a e g before hmA b w init hb hw hinit => ?_)
                      fun a e g before hmA b w init hb hw hinit => ?_
                    · exact trip_exit ho hcl hm hxf hpB (by rw [e2]; exact hsh0.covers) hss.r.fits hss.r.nd
                        (fun x hx => by rw [e21]; exact hnmH x hx) hhs0 hj
                        (tripInv_lookup' hti fun x _ => by rw [e21]) a e g before hmA b w init
                        (hka a b hb (by rw [hinit]; simp)) hw hinit
                    · exact trip_exit_c ho hcl hJ hxf hpB (by rw [e2]; exact hsh0.covers) hss.r.fits hss.r.nd
                        (fun x hx => by rw [e21]; exact hnmH x hx) hhs0 hj
                        (tripInv_lookup' hti fun x _ => by rw [e21]) a e g before hmA b w init
                        (hka a b hb (by rw [hinit]; simp)) hw hinit
                  · exact hc3
                · exact hc3
            refine leaveP _ (leave (kept s' x.b)) (.inr ⟨x, hx, by rw [hkx]; rfl, fBody hat hfx⟩) ?_
              (by have := hrel3.vrel_names; exact this)
            exact SInv.of_shape hss (((hlvs _).trans hsx).trans (hshs.trans hhs).symm) hc3' hr3 (Frame.drop hfr')
        | ret v =>
            have := spost_scope_rp (fl' := { fall := loopLeave fcP invs carry head c fb0 st0.length leave })
              (r' := some (loopHead Γ0 body)) (st := .ofB st0) (stb := { b := s', f := carry ++ reqFacts fcP head invs ++ condFactsC fcP head c true }) (.inl ⟨v, rfl⟩) hs0
              (aligned_same hsl (hshs.trans hhs) (by rw [e21]; exact hnames0)) hextd hKb hB
            rwa [kept_len_eq (l1 := s2.env) (by rw [e21]; exact hlen0)] at this
        | panic p =>
            have := spost_scope_rp (fl' := { fall := loopLeave fcP invs carry head c fb0 st0.length leave })
              (r' := some (loopHead Γ0 body)) (st := .ofB st0) (stb := { b := s', f := carry ++ reqFacts fcP head invs ++ condFactsC fcP head c true }) (.inr ⟨p, rfl⟩) hs0
              (aligned_same hsl (hshs.trans hhs) (by rw [e21]; exact hnames0)) hextd hKb hB
            rwa [kept_len_eq (l1 := s2.env) (by rw [e21]; exact hlen0)] at this
        | _ => trivial
  · trivial

end loop


/-! ## The `while` statement -/

theorem astmt_while_inv {fc : PCx} {st : AFState} {c : Expr} {invs : List Expr} {body : List Stmt} {fl : Flow}
    (h : astmt fc st (.while c invs body) = .ok fl) :
    (∀ inv ∈ invs, provenF fc st.f st.b inv = true) ∧
    ((acheckAll fc (loopHead0 st.b body) invs = .ok none ∧ fl = Flow.stop) ∨
     ∃ head0 head leave fb0 carry, acheckAll fc (loopHead0 st.b body) invs = .ok (some head0) ∧
      (∀ g ∈ carry, g ∈ st.f ∨ RelDom.entails st.f g = true) ∧
      ((head = head0 ∧ leave = id) ∨
        (tripHead fc.fn st.b head0 body = some head ∧ leave = tripLeave fc.fn st.b head0 body ∧ (fb0.outer st.b.length).next = [])) ∧
      (∃ a, aexpr (fc.withF []) head c = .ok a) ∧
      (∀ s', refine head c true = some s' → ablock fc { b := s', f := carry ++ reqFacts fc head invs ++ condFactsC fc head c true } body = .ok fb0) ∧
      (refine head c true = none → fb0 = Flow.stop) ∧
      (∀ x ∈ fb0.fall.toList ++ fb0.next, carryKept carry (x.outerF st.b.length).f = true) ∧
      (∀ x ∈ fb0.fall.toList ++ fb0.next, ∀ inv ∈ invs,
        provenF fc (x.outerF st.b.length).f (x.outerF st.b.length).b inv = true) ∧
      fl = { fall := loopLeave fc invs carry head c fb0 st.b.length leave }) := by
  simp only [astmt, except_bind_eq_ok] at h
  obtain ⟨_, hfor, oh, hoh, h⟩ := h
  have hpe : ∀ inv ∈ invs, provenF fc st.f st.b inv = true := by
    intro inv hi
    obtain ⟨r, hr⟩ := forIn_ok (by
        intro a r h; revert h
        split
        · simp [pure, Except.pure]; intro h; exact h.symm
        · simp [unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]) hfor inv hi
    revert hr
    split
    · intro _; assumption
    · simp [unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  refine ⟨hpe, ?_⟩
  split at h
  · simp only [except_pure_eq_ok] at h; subst h; exact .inl ⟨hoh, rfl⟩
  · rename_i head0
    refine .inr ?_
    have run : ∀ carry, (∀ g ∈ carry, g ∈ st.f ∨ RelDom.entails st.f g = true) →
        aloopRun fc c invs st.b.length (fun s => ablock fc s body) st.b head0 body carry = .ok fl →
        ∃ head leave fb0 carry, acheckAll fc (loopHead0 st.b body) invs = .ok (some head0) ∧
          (∀ g ∈ carry, g ∈ st.f ∨ RelDom.entails st.f g = true) ∧
          ((head = head0 ∧ leave = id) ∨
            (tripHead fc.fn st.b head0 body = some head ∧ leave = tripLeave fc.fn st.b head0 body ∧ (fb0.outer st.b.length).next = [])) ∧
          (∃ a, aexpr (fc.withF []) head c = .ok a) ∧
          (∀ s', refine head c true = some s' → ablock fc { b := s', f := carry ++ reqFacts fc head invs ++ condFactsC fc head c true } body = .ok fb0) ∧
          (refine head c true = none → fb0 = Flow.stop) ∧
          (∀ x ∈ fb0.fall.toList ++ fb0.next, carryKept carry (x.outerF st.b.length).f = true) ∧
          (∀ x ∈ fb0.fall.toList ++ fb0.next, ∀ inv ∈ invs,
            provenF fc (x.outerF st.b.length).f (x.outerF st.b.length).b inv = true) ∧
          fl = { fall := loopLeave fc invs carry head c fb0 st.b.length leave } := by
      intro carry hcar hr
      obtain ⟨head, leave, counted, hh, hal⟩ := aloopRun_spec hr
      obtain ⟨fb0, hca, hfb, hfb0, hnx, hkc, hpr, rfl⟩ := aloop_spec hal
      refine ⟨head, leave, fb0, carry, hoh, hcar, ?_, hca, hfb, hfb0, hkc, hpr, rfl⟩
      rcases hh with ⟨hh1, hl, _⟩ | ⟨ht, hl, hc⟩
      · exact .inl ⟨hh1, hl⟩
      · exact .inr ⟨ht, hl, hnx hc⟩
    have hcs : ∀ g ∈ loopCands fc.fn head0 st.f body, RelDom.entails st.f g = true :=
      fun g hg => (List.mem_filter.mp hg).2
    split at h
    · rename_i f hf
      simp only [except_pure_eq_ok] at h; subst h
      exact ⟨head0, run _ (fun g hg => by
        rcases List.mem_append.mp hg with h1 | h1
        · exact Or.inl (loopCarry_sub g h1)
        · exact Or.inr (hcs g h1)) hf⟩
    · split at h
      · exact ⟨head0, run [] (fun _ h => nomatch h) h⟩
      · split at h
        · rename_i f hf
          simp only [except_pure_eq_ok] at h; subst h
          exact ⟨head0, run _ (fun g hg => Or.inl (loopCarry_sub g hg)) hf⟩
        · exact ⟨head0, run [] (fun _ h => nomatch h) h⟩


/-- What `Check`'s `while` rule establishes, with the body's end checked as a loop-back. -/
theorem check_while_back {fc : FnCx} {Γ : Env} {c : Expr} {invs : List Expr} {body : List Stmt} {r : Option Env}
    (h : checkStmt fc Γ (.while c invs body) = .ok r) :
    ownersUntouched Γ body "loop" = .ok () ∧ check fc (loopHead Γ body) false c .boolean = .ok () ∧
      (∀ inv ∈ invs, check fc (loopHead Γ body) false inv .boolean = .ok ()) ∧
      (∃ rbody, checkBlock (loopCx fc Γ body) (loopHead Γ body) body = .ok rbody ∧
        ∀ Γb, rbody = some Γb → liveIn (loopBack Γ body) Γb = .ok ()) ∧
      r = some (loopExit Γ body) := by
  simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at h
  obtain ⟨u1, hown, u2, hcc, u3, hfor, rbody, hcb, u4, hbe, rfl⟩ := h
  refine ⟨hown, hcc, fun inv hi => ?_, ⟨rbody, hcb, fun Γb hr => ?_⟩, rfl⟩
  rotate_left
  · subst hr; cases u4; exact hbe
  have key : ∀ (y : C Unit) (r : ForInStep PUnit), (y >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
      Except.ok r → (∃ u, y = .ok u) ∧ r = .yield PUnit.unit := by
    intro y r h; cases y <;> simp_all [bind, Except.bind, pure, Except.pure]
  obtain ⟨r', hr⟩ := forIn_ok (fun a r h => (key _ r h).2) hfor inv hi
  obtain ⟨⟨v, hv⟩, _⟩ := key _ _ hr
  exact hv

theorem check_while_inv {fc : FnCx} {Γ : Env} {c : Expr} {invs : List Expr} {body : List Stmt} {r : Option Env}
    (h : checkStmt fc Γ (.while c invs body) = .ok r) :
    ownersUntouched Γ body "loop" = .ok () ∧ check fc (loopHead Γ body) false c .boolean = .ok () ∧
      (∀ inv ∈ invs, check fc (loopHead Γ body) false inv .boolean = .ok ()) ∧
      (∃ rbody, checkBlock (loopCx fc Γ body) (loopHead Γ body) body = .ok rbody) ∧
      r = some (loopExit Γ body) := by
  obtain ⟨h1, h2, h3, ⟨rbody, h4, _⟩, h5⟩ := check_while_back h
  exact ⟨h1, h2, h3, ⟨rbody, h4⟩, h5⟩

/-- A loop whose invariants the analysis found unsatisfiable never gets past
its first head without a quiet error. -/
def LoopNoneOK (cx : Ctx) (m : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st0 : AState) (Γ0 : Env) (c : Expr) (invs : List Expr) (body : List Stmt) (s : St)
    (r : Option Env),
    fcP.prog = cx.prog → fcC.prog = cx.prog → SInv cx.prog st0 Γ0 s.env → NDE Γ0 →
    (∀ inv ∈ invs, ¬ Evals cx s.env inv (.bool false)) →
    acheckAll fcP (loopHead0 st0 body) invs = .ok none →
    (∀ inv ∈ invs, check fcC (loopHead Γ0 body) false inv .boolean = .ok ()) →
    (∃ rbody, checkBlock (loopCx fcC Γ0 body) (loopHead Γ0 body) body = .ok rbody) →
    ownersUntouched Γ0 body "loop" = .ok () →
    SPost cx.prog fcP (.ofB st0) Γ0 s.env [.while c invs body] Flow.stop r ((ExceptT.run (execWhile cx m c invs body)).run s)

theorem loopNoneOK_zero (cx : Ctx) : LoopNoneOK cx 0 := by
  unfold LoopNoneOK; intros; unfold execWhile; trivial

theorem loopNoneOK_succ {cx : Ctx} {m : Nat} (ho : OracleFits cx) (ihE : ExprOK cx m) : LoopNoneOK cx (m + 1) := by
  intro fcP fcC st0 Γ0 c invs body s r hP hC hs hnd hpe hnone hci ⟨rbody, hcb⟩ hown
  rw [execWhile]
  have hndd : NDE (loopHead Γ0 body) := by
    unfold loopHead killPositions markDead
    exact (hnd.map fun _ => by dsimp only; split <;> rfl).map fun _ => by dsimp only; split <;> rfl
  have hw : Weaker Γ0 (loopHead Γ0 body) := weaker_trans (weaker_markDead Γ0 _) (weaker_markDead _ _)
  have hrd : RInv cx.prog (loopHead Γ0 body) s.env := hs.r.transfer (fun y vi hl => by
      obtain ⟨vi0, hl0, ht, hr, hd⟩ := hw.1 y vi hl
      exact ⟨vi0, hl0, ht.symm, hr.symm, fun h _ => hd h⟩) (fun y vi0 hl => by
      obtain ⟨vi, hl', ht⟩ := hw.2 y vi0 hl
      exact ⟨vi, hl', ht⟩)
  have hsH := hs.havocAt (All2.refl'' (VRel.refl _) _) hw hrd.fits hrd.nd hrd.hasTy hrd.valty
    (fun y hy vi hl => by
      obtain ⟨vi', hl', hty, hro⟩ := (SeesTR.markDead.trans SeesTR.killPositions) y vi hl
      rw [← VarInfo.typedB_congr hro hty]
      exact checkBlock_assigned_typed hcb hndd hy hl') hrd.clo |>.growAt (G := growSet body) hs.covers (All2.refl'' (GRel.refl _) _)
  have hinv := invs_ok ho ihE hP hC invs _ s none hsH hpe hci hnone
  refine run_bind_cases (fun u s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  · erw [h1] at hinv
    obtain ⟨_, _, _, hh, _⟩ := hinv
    cases hh
  · erw [h1] at hinv
    exact spost_quiet hinv.2 hinv.1 hs.r hnd

/-- After a loop, `Check` also kills what an `exit` may leave dead: a weaker view of the same frame. -/
theorem SPost.of_b {pg : Program} {fc : PCx} {st st' : AFState} {Γ : Env} {env : List (String × Binding)}
    {b : List Stmt} {fl : Flow} {r : Option Env} {p : Except Signal Unit × St} (he : st.b = st'.b)
    (h : SPost pg fc st Γ env b fl r p) : SPost pg fc st' Γ env b fl r p := by
  obtain ⟨sb, f⟩ := st
  obtain ⟨sb', f'⟩ := st'
  simp only at he
  subst he
  obtain ⟨q, s'⟩ := p
  cases q with
  | ok u => exact h
  | error e => cases e <;> exact h

theorem spost_fall_markDead {pg : Program} {fc : PCx} {st : AFState} {Γ : Env} {env : List (String × Binding)}
    {b : List Stmt} {fl : Flow} {Γa : Env} {X : List String} {q : Except Signal Unit × St}
    (hX : ∀ x ∈ X, x ∈ (Kof b).lent) (h : SPost pg fc st Γ env b fl (some Γa) q) :
    SPost pg fc st Γ env b fl (some (markDead Γa X)) q := by
  obtain ⟨q, s'⟩ := q
  cases q with
  | ok u =>
      obtain ⟨st', Γ', hf, hr, hfh, hat⟩ := h
      cases hr
      exact ⟨st', _, hf, rfl, hfh, hat.1.weaken (weaker_markDead _ _),
        hat.2.1.map fun _ => by dsimp only; split <;> rfl, ext_markDead hat.2.2.1 hX, hat.2.2.2⟩
  | error e => cases e <;> exact h

theorem stmt_while {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {c : Expr}
    {invs : List Expr} {body : List Stmt} {fl : Flow} {r : Option Env}
    (ihL : LoopOK cx n) (ihN : LoopNoneOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn)
    (ho : OracleFits cx) (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.while c invs body) = .ok fl)
    (hc : checkStmt fcC Γ (.while c invs body) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.while c invs body] fl r ((ExceptT.run (execStmt cx (n + 1) (.while c invs body))).run s) := by
  obtain ⟨hown, hcc, hci, ⟨rbody, hcb⟩, rfl⟩ := check_while_inv hc
  obtain ⟨hextd, hndd⟩ := ext_loopHead (c := c) (invs := invs) (KSub.self _) hnd
  have hX : ∀ x ∈ deadAtExit Γ body, x ∈ (Kof [.while c invs body]).lent := fun x hx =>
    (KSub.of_flat (fun _ h => flat_while h) (KSub.self [.while c invs body])).2.1 x (mem_deadAtExit hx)
  have : execStmt cx (n + 1) (.while c invs body) = execWhile cx n c invs body := by rw [execStmt]
  rw [this]
  obtain ⟨hpe0, hrest⟩ := astmt_while_inv ha
  have hpe : ∀ inv ∈ invs, ¬ Evals cx s.env inv (.bool false) := fun inv hi =>
    provenF_sound ho hs.covers hs.r.fits hfh hP (hpe0 inv hi)
  obtain ⟨hnone, rfl⟩ | ⟨head0, head, leave, fb0, carry, hhead, hcar, hhd, hca, hfb, hfb0, hkc, hpr, rfl⟩ := hrest
  · exact SPost.of_b rfl (ihN fcP fcC st.b Γ c invs body s _ hP hC hs hnd hpe hnone hci ⟨rbody, hcb⟩ hown)
  · have hw : Weaker Γ (loopHead Γ body) := weaker_trans (weaker_markDead Γ _) (weaker_markDead _ _)
    have hrd : RInv cx.prog (loopHead Γ body) s.env := hs.r.transfer (fun y vi hl => by
        obtain ⟨vi0, hl0, ht, hr, hd⟩ := hw.1 y vi hl
        exact ⟨vi0, hl0, ht.symm, hr.symm, fun h _ => hd h⟩) (fun y vi0 hl => by
        obtain ⟨vi, hl', ht⟩ := hw.2 y vi0 hl
        exact ⟨vi, hl', ht⟩)
    have hlh : LoopHead fcP.fn st.b head0 body head leave (fb0.outer st.b.length) s.env := by
      rcases hhd with ⟨rfl, rfl⟩ | ⟨htr, hlv, hnx⟩
      · exact .inl ⟨rfl, rfl⟩
      · obtain ⟨pre, h, i, k, down, J, hcl, hJ, _⟩ := tripHead_eq htr
        exact .inr ⟨hnx, pre, h, i, k, down, J, hcl, hJ, htr, hlv, 0, Nat.zero_le _, trip_entry hs.covers⟩
    have hHc : RelDom.FHolds cx.prog carry s.env := fun ρ hρ g hg =>
      (hcar g hg).elim (fun h => hfh ρ hρ g h) (fun h => RelDom.entails_sound (hfh ρ hρ) h)
    exact SPost.of_b rfl (spost_fall_markDead hX (ihL fcP fcC st.b head head0 leave Γ s.env c invs carry body fb0 rbody s hP hC
      hfn hs hnd hpe hhead hlh hca hfb hfb0 hkc hpr hown hcc hci hcb hextd hndd (All2.refl'' (VRel.refl _) _)
      (All2.refl'' (GRel.refl _) _) hrd hHc
      ⟨.ofB st.b, .inl ⟨rfl, rfl⟩, hs.covers, RelDom.fholds_nil⟩))

end Core
