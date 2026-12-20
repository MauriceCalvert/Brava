
/-
Featherweight Brava — the compound statements of a proven program raise no
logic panic (towards T7): `if`, `case`, `while`, `try`, `with`, loans.
-/
import Featherweight.FlowShape
import Featherweight.NoExit
import Featherweight.RecAlts
import Featherweight.RetainedReturn

namespace Core

open Core.Proof

/-! ## `if` -/

theorem astmt_cond_inv {fc : PCx} {st : AFState} {c : Expr} {t f : List Stmt} {fl : Flow}
    (h : astmt fc st (.cond c t f) = .ok fl) :
    ∃ a ft ff, aexpr (fc.withF st.f) st.b c = .ok a ∧
      (∀ s, refineF fc st.f st.b c true = some s →
        ablock fc { b := s, f := st.f ++ condFactsC fc st.b c true } t = .ok ft) ∧
      (refineF fc st.f st.b c true = none → ft = Flow.stop) ∧
      (∀ s, refineF fc st.f st.b c false = some s →
        ablock fc { b := s, f := st.f ++ condFactsC fc st.b c false } f = .ok ff) ∧
      (refineF fc st.f st.b c false = none → ff = Flow.stop) ∧
      fl = Flow.condJoin st.b ft ff := by
  simp only [astmt, except_bind_eq_ok] at h
  obtain ⟨a, ha, h⟩ := h
  split at h <;> rename_i h1
  all_goals simp only [except_bind_eq_ok, except_pure_eq_ok] at h
  · obtain ⟨ft, hft, h⟩ := h
    split at h <;> rename_i h2
    all_goals simp only [except_bind_eq_ok, except_pure_eq_ok] at h
    · obtain ⟨ff, hff, rfl⟩ := h
      exact ⟨a, ft, ff, ha, fun s hs => (by rw [h1] at hs; cases hs; exact hft), fun hn => (by rw [h1] at hn; cases hn),
        fun s hs => (by rw [h2] at hs; cases hs; exact hff), fun hn => (by rw [h2] at hn; cases hn), rfl⟩
    · obtain ⟨_, rfl, rfl⟩ := h
      exact ⟨a, ft, Flow.stop, ha, fun s hs => (by rw [h1] at hs; cases hs; exact hft),
        fun hn => (by rw [h1] at hn; cases hn), fun s hs => (by rw [h2] at hs; cases hs), fun _ => rfl, rfl⟩
  · obtain ⟨_, rfl, h⟩ := h
    split at h <;> rename_i h2
    all_goals simp only [except_bind_eq_ok, except_pure_eq_ok] at h
    · obtain ⟨ff, hff, rfl⟩ := h
      exact ⟨a, Flow.stop, ff, ha, fun s hs => (by rw [h1] at hs; cases hs), fun _ => rfl,
        fun s hs => (by rw [h2] at hs; cases hs; exact hff), fun hn => (by rw [h2] at hn; cases hn), rfl⟩
    · obtain ⟨_, rfl, rfl⟩ := h
      exact ⟨a, Flow.stop, Flow.stop, ha, fun s hs => (by rw [h1] at hs; cases hs), fun _ => rfl,
        fun s hs => (by rw [h2] at hs; cases hs), fun _ => rfl, rfl⟩

/-- The flow of a branch the analysis took from `st` (or skipped). -/
theorem branch_flowOK {fc : PCx} {st : AState} {c : Expr} {b : Bool} {bl : List Stmt} {fb : Flow}
    {F fs : RelDom.Facts}
    (h1 : ∀ s, refineF fc fs st c b = some s → ablock fc { b := s, f := F } bl = .ok fb)
    (h2 : refineF fc fs st c b = none → fb = Flow.stop) :
    FlowOK st fb := by
  cases hr : refineF fc fs st c b with
  | none => rw [h2 hr]; exact FlowOK.stop st
  | some s =>
      exact FlowOK.trans (SExt.same (refine_shape (sizeOf (expandC fc.prog c) + 1) _ b st s (Nat.lt_succ_self _)
        (RelDom.refineF_some hr)))
        ((flow_ok_all fc).2.2.1 { b := s, f := F } bl fb (h1 s hr))

/-- A state left through a scope's pop: the one `Flow.outerK` gives. -/
theorem kept_mem_outerK {st : AState} {x : AFState} {xs : List AFState} (h : x ∈ xs) :
    ∃ x' ∈ xs.map (·.outerIn st), x'.b = kept st x.b ∧ ∀ g ∈ x'.f, g ∈ RelDom.popFacts x.f x.b st :=
  ⟨x.outerIn st, List.mem_map_of_mem h, rfl, fun _ h => h⟩

theorem kept_mem_outer {st : AState} {x : AFState} {xs : List AFState} (h : x ∈ xs) :
    AFState.ofB (kept st x.b) ∈ xs.map (·.outer st.length) :=
  List.mem_map_of_mem h

theorem RV.mono' {K K' : Kills} {p q : String × VarInfo} (h : RV K p q) (h1 : ∀ x ∈ K.lc, x ∈ K'.lc)
    (h2 : ∀ x ∈ K.lent, x ∈ K'.lent) (h3 : ∀ x ∈ K.owners, x ∈ K'.owners) : RV K' p q := by
  obtain ⟨n, t, r, d⟩ := h
  refine ⟨n, t, r, fun hd hp => ?_⟩
  rcases d hd hp with ⟨xs, a, b⟩ | a | ⟨a, b⟩
  · exact .inl ⟨xs, a, h1 _ b⟩
  · exact .inr (.inl (h2 _ a))
  · exact .inr (.inr ⟨h3 _ a, b⟩)

theorem JRel.refl (p : String × VarInfo) : JRel p p := ⟨rfl, rfl, rfl, fun h => h⟩

theorem weaker_refl (Γ : Env) : Weaker Γ Γ := weaker_of_jrel (All2.refl'' JRel.refl Γ)

theorem join_left_weaker {K K' : Kills} {Γ A : Env} {B r : Option Env} (h : join (some A) B = .ok r)
    (hA : All2 (RV K) Γ A) (hB : ∀ g, B = some g → All2 (RV K') Γ g) : ∃ Γj, r = some Γj ∧ Weaker A Γj := by
  cases B with
  | none => simp only [join, except_pure_eq_ok] at h; subst h; exact ⟨A, rfl, weaker_refl A⟩
  | some B =>
      simp only [join, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨j, hj, rfl⟩ := h
      have hB' := hB B rfl
      obtain ⟨h1, _⟩ := join_zip_jrel (K := ⟨K.lc ++ K'.lc, K.lent ++ K'.lent, K.owners ++ K'.owners, K.plent ++ K'.plent⟩)
        (All2.imp' (fun r => RV.mono' r (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
          (fun _ h => List.mem_append_left _ h)) hA)
        (All2.imp' (fun r => RV.mono' r (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h)
          (fun _ h => List.mem_append_right _ h)) hB') hj
      exact ⟨j, rfl, weaker_of_jrel h1⟩

theorem join_right_weaker {K K' : Kills} {Γ B : Env} {A r : Option Env} (h : join A (some B) = .ok r)
    (hA : ∀ g, A = some g → All2 (RV K) Γ g) (hB : All2 (RV K') Γ B) : ∃ Γj, r = some Γj ∧ Weaker B Γj := by
  cases A with
  | none => simp only [join, except_pure_eq_ok] at h; subst h; exact ⟨B, rfl, weaker_refl B⟩
  | some A =>
      simp only [join, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨j, hj, rfl⟩ := h
      have hA' := hA A rfl
      obtain ⟨_, h2⟩ := join_zip_jrel (K := ⟨K.lc ++ K'.lc, K.lent ++ K'.lent, K.owners ++ K'.owners, K.plent ++ K'.plent⟩)
        (All2.imp' (fun r => RV.mono' r (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
          (fun _ h => List.mem_append_left _ h)) hA')
        (All2.imp' (fun r => RV.mono' r (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h)
          (fun _ h => List.mem_append_right _ h)) hB) hj
      exact ⟨j, rfl, weaker_of_jrel h2⟩

theorem kept_idem {β : Type} (l0 l : List (String × β)) : kept l0 (kept l0 l) = kept l0 l := by
  unfold kept
  rw [List.length_drop]
  have : l.length - (l.length - l0.length) - l0.length = 0 := by omega
  rw [this, List.drop_zero]

/-- `spost_scope` whose fall case also sees the inner completion: its facts and its point. -/
theorem spost_scope_f {fc : PCx} {st stb : AFState} {Γ Γb : Env} {env0 envb : List (String × Binding)}
    {b b' : List Stmt} {fl fl' : Flow} {r r' : Option Env} {q : Except Signal Unit} {s1 : St}
    (h0 : SInv pg st.b Γ env0) (hbase : Aligned st.b env0 stb.b envb) (hΓb : Ext (Kof b') Γ Γb)
    (hK : KSub b (Kof b'))
    (hfall : ∀ (st' : AFState) Γ', fl.fall = some st' → r = some Γ' → RelDom.FHolds pg st'.f s1.env →
      RelDom.FHolds pg (RelDom.popFacts st'.f st'.b st.b) (kept env0 s1.env) →
      AtPoint pg stb.b Γb envb b st'.b Γ' s1.env →
      AtPoint pg st.b Γ env0 b' (kept st.b st'.b) (restrict Γ Γ') (kept env0 s1.env) →
      ∃ st'' Γ'', fl'.fall = some st'' ∧ r' = some Γ'' ∧ RelDom.FHolds pg st''.f (kept env0 s1.env) ∧
        AtPoint pg st.b Γ env0 b' st''.b Γ'' (kept env0 s1.env))
    (hn : ∀ st' ∈ fl.next, ∃ st'' ∈ fl'.next, st''.b = kept st.b st'.b ∧
      ∀ g ∈ st''.f, g ∈ RelDom.popFacts st'.f st'.b st.b)
    (hx : ∀ st' ∈ fl.exits, ∃ st'' ∈ fl'.exits, st''.b = kept st.b st'.b ∧
      ∀ g ∈ st''.f, g ∈ RelDom.popFacts st'.f st'.b st.b)
    (h : SPost pg fc stb Γb envb b fl r (q, s1)) :
    SPost pg fc st Γ env0 b' fl' r' (q, { s1 with env := kept env0 s1.env }) := by
  cases q with
  | ok u =>
      obtain ⟨st', Γ', hf, hr, hfh, ha⟩ := h
      exact hfall st' Γ' hf hr hfh (fholds_scope_pop h0 hbase ha hfh) ha (atPoint_pop h0 hbase hΓb hK ha)
  | error e =>
      have h' : SPost pg fc stb Γb envb b { fl with fall := none } r (.error e, s1) := by
        cases e <;> exact h
      exact spost_scopeK (fl := { fl with fall := none }) h0 hbase hΓb hK (fun _ _ hf => by cases hf) hn hx h'

/-- The branch an `if` takes, seen by the `if`: its scope is left, its fall
state joins the other branch's (keeping its facts over the `if`'s variables when the other
branch does not fall through), and `Check`'s environments join. -/
theorem cond_side {fcP : PCx} {st st' : AFState} {Γ : Env} {s s1 : St} {bl b' : List Stmt} {fb fl : Flow}
    {rb r : Option Env} {q : Except Signal Unit} {s2 : St}
    (hs : SInv pg st.b Γ s.env) (e1 : s1.env = s.env) (hshape : AState.shape st'.b = AState.shape st.b)
    (hB : SPost pg fcP st' Γ s1.env bl fb rb (q, s2)) (hK : KSub bl (Kof b'))
    (hext : ∀ Γj, r = some Γj → Ext (Kof b') Γ Γj ∧ NDE Γj)
    (hfall : ∀ (x : AFState), fb.fall = some x → ∃ y : AFState, fl.fall = some y ∧
      (∀ env', RelDom.FHolds pg (x.outerIn st.b).f env' → RelDom.FHolds pg y.f env') ∧
      (∀ Γ' env', SInv pg (kept st.b x.b) Γ' env' → SInv pg y.b Γ' env') ∧ AState.shape y.b = AState.shape st.b)
    (hr : ∀ g, rb = some g → ∃ Γj, r = some Γj ∧ Weaker (restrict Γ g) Γj)
    (hn : ∀ x ∈ fb.next, ∃ x' ∈ fl.next, x'.b = kept st.b x.b ∧ ∀ g ∈ x'.f, g ∈ RelDom.popFacts x.f x.b st.b)
    (hx : ∀ x ∈ fb.exits, ∃ x' ∈ fl.exits, x'.b = kept st.b x.b ∧ ∀ g ∈ x'.f, g ∈ RelDom.popFacts x.f x.b st.b) :
    SPost pg fcP st Γ s.env b' fl r (q, { s2 with env := kept s.env s2.env }) := by
  have hl : st'.b.length = st.b.length := by simpa [AState.shape] using congrArg List.length hshape
  have hbase : Aligned st.b s.env st'.b s.env := aligned_same hl hshape rfl
  rw [e1] at hB
  refine spost_scope_f (r := rb) hs hbase (Ext.refl _ Γ) hK ?_ hn hx hB
  intro x Γ'' hf hrb hfx hpf hin hat
  obtain ⟨y, hy, hyf, hsy, hshy⟩ := hfall x hf
  obtain ⟨Γj, hrj, hw⟩ := hr Γ'' hrb
  obtain ⟨hej, hnj⟩ := hext Γj hrj
  have hly : y.b.length = st.b.length := by simpa [AState.shape] using congrArg List.length hshy
  have hF : RelDom.FHolds pg y.f (kept s.env s2.env) := hyf _ hpf
  exact ⟨y, Γj, hy, hrj, hF, (hsy _ _ hat.1).weaken hw, hnj, hej,
    aligned_same hly hshy (by have := hat.2.2.2.2.2.2.2; rwa [kept_idem] at this)⟩

/-! ## `release` -/

/-- **Killing an owner keeps the invariant**: no position's list is an owner (`PosOwn`), so no
position depends on it. -/
theorem SInv.kill {st : AState} {Γ : Env} {env : List (String × Binding)} {h : String} {vi : VarInfo}
    {b : Binding} (hs : SInv pg st Γ env) (hl : Γ.lookup h = some vi) (hro : vi.role = .withOwner)
    (hb : env.lookup h = some b) :
    SInv pg st (Γ.modify h fun vi => { vi with dead := true }) (updateEnv h (fun b => { b with val := none }) env) := by
  have hbt : b.ty = some vi.ty := hs.r.plain h vi b hl (by simp [VarInfo.typedB, Role.typedRole, hro]) hb
  have Ly : ∀ {y}, y ≠ h → (updateEnv h (fun b => { b with val := none }) env).lookup y = env.lookup y :=
    fun hy => by rw [lookup_updateEnv]; simp [hy]
  have Lh : (updateEnv h (fun b => { b with val := none }) env).lookup h = some { b with val := none } := by
    rw [lookup_updateEnv]; simp [hb]
  have LΓ : ∀ y, (Γ.modify h fun vi => { vi with dead := true }).lookup y =
      if y = h then (Γ.lookup y).map (fun vi => { vi with dead := true }) else Γ.lookup y :=
    fun y => lookup_modify Γ h _ y
  have back : ∀ {y vi'}, (Γ.modify h fun vi => { vi with dead := true }).lookup y = some vi' →
      ∃ vi0, Γ.lookup y = some vi0 ∧ vi'.ty = vi0.ty ∧ vi'.role = vi0.role ∧ (y ≠ h → vi' = vi0) := by
    intro y vi' h1
    rw [LΓ] at h1
    by_cases hy : y = h
    · rw [if_pos hy] at h1
      obtain ⟨vi0, h0, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact ⟨vi0, h0, rfl, rfl, fun e => absurd hy e⟩
    · rw [if_neg hy] at h1; exact ⟨vi', h1, rfl, rfl, fun _ => rfl⟩
  have fwd : ∀ {y vi0}, Γ.lookup y = some vi0 →
      ∃ vi', (Γ.modify h fun vi => { vi with dead := true }).lookup y = some vi' ∧ vi'.ty = vi0.ty := by
    intro y vi0 h0
    rw [LΓ]
    by_cases hy : y = h
    · rw [if_pos hy, h0]; exact ⟨_, rfl, rfl⟩
    · rw [if_neg hy]; exact ⟨vi0, h0, rfl⟩
  refine ⟨⟨?fits, ?nd, ?hasTy, ?plain, ?valty, ?posok, ?posList, ?posOwn, ?inEnv, ?clo⟩, ?covers, ?agree, hs.stPos, ?tyEq, ?stΓ⟩
  · exact EnvFits.update (fun w hw => by cases hw) hs.r.fits
  · unfold ND; rw [updateEnv_fst]; exact hs.r.nd
  · intro y b' T w hb' ht hw hT
    by_cases hy : y = h
    · subst hy; rw [Lh] at hb'; cases hb'; cases hw
    · rw [Ly hy] at hb'; exact hs.r.hasTy y b' T w hb' ht hw hT
  · intro y vi' b' hl' hr hb'
    obtain ⟨vi0, h0, ht, hr0, _⟩ := back hl'
    rw [ht]
    by_cases hy : y = h
    · subst hy; rw [Lh] at hb'; cases hb'; rw [hl] at h0; cases h0; exact hbt
    · rw [Ly hy] at hb'; exact hs.r.plain y vi0 b' h0 (by first | exact (VarInfo.typedB_congr hr0 ht).trans hr | exact (VarInfo.typedB_congr hr0 ht).symm.trans hr) hb'
  · intro y vi' b' w hl' hd hb' hw
    obtain ⟨vi0, h0, ht, _, he⟩ := back hl'
    by_cases hy : y = h
    · subst hy; rw [Lh] at hb'; cases hb'; cases hw
    · rw [Ly hy] at hb'
      rw [he hy] at hd ⊢
      refine ValTy.move (hs.r.posok y vi0 h0) (fun xs hxs c hc => ?_) (hs.r.valty y vi0 b' w h0 hd hb' hw)
      have hxs' : xs ≠ h := by
        intro e; subst e
        exact hs.r.posOwn y vi0 xs vi h0 hxs hl hro
      rw [Ly hxs']; exact hc
  · intro y vi' hl'
    obtain ⟨vi0, h0, ht, _⟩ := back hl'
    rw [ht]; exact hs.r.posok y vi0 h0
  · intro y vi' xs hl' hxs
    obtain ⟨vi0, h0, ht, _⟩ := back hl'
    obtain ⟨vl, el, hxl, hel⟩ := hs.r.posList y vi0 xs h0 (ht ▸ hxs)
    obtain ⟨vl', hl'', ht''⟩ := fwd hxl
    exact ⟨vl', el, hl'', by rw [ht'', hel]⟩
  · exact hs.r.posOwn.back fun y vi' hl' => by
      obtain ⟨vi0, h0, ht, hr, _⟩ := back hl'; exact ⟨vi0, h0, ht, hr⟩
  · intro y hy'
    obtain ⟨vi', hl'⟩ := Option.isSome_iff_exists.mp hy'
    obtain ⟨vi0, h0, _⟩ := back hl'
    have := hs.r.inEnv y (by rw [h0]; rfl)
    by_cases hy : y = h
    · subst hy; rw [Lh]; rfl
    · rw [Ly hy]; exact this
  · intro y vi' b' w hl' hb' hw
    obtain ⟨vi0, h0, ht, _, he⟩ := back hl'
    by_cases hy : y = h
    · subst hy; rw [Lh] at hb'; cases hb'; cases hw
    · rw [Ly hy] at hb'
      rw [he hy]
      exact hs.r.clo y vi0 b' w h0 hb' hw
  · intro y b' w hb' hw
    by_cases hy : y = h
    · subst hy; rw [Lh] at hb'; cases hb'; cases hw
    · rw [Ly hy] at hb'; exact hs.covers y b' w hb' hw
  · intro y vi' T a hl' hd ha
    obtain ⟨vi0, h0, ht, _, he⟩ := back hl'
    by_cases hy : y = h
    · subst hy
      rw [LΓ, if_pos rfl, hl] at hl'
      cases hl'; cases hd
    · rw [he hy] at hd ⊢; exact hs.agree y vi0 T a h0 hd ha
  · intro y b' T T' a hb' ht ha
    by_cases hy : y = h
    · subst hy; rw [Lh] at hb'; cases hb'; exact hs.tyEq y b T T' a hb ht ha
    · rw [Ly hy] at hb'; exact hs.tyEq y b' T T' a hb' ht ha
  · intro y hy'
    obtain ⟨vi0, h0⟩ := Option.isSome_iff_exists.mp (hs.stΓ y hy')
    obtain ⟨vi', h', _⟩ := fwd h0
    rw [h']; rfl

/-! ## `with` -/

/-- A release step leaves the frame alone; under the trust premise its panic is a resource
group (`ReleaseRaise`). -/
theorem releaseId_post {cx : Ctx} (hO : OracleTrusted cx) {id : HandleId} (e0 : List (String × Binding)) :
    Hoare (fun s => s.env = e0) (releaseId cx id)
      (fun q s => s.env = e0 ∧ ∀ p, q = some p → p.cls = .resource)
      (fun e s => s.env = e0 ∧ (e = .fatal ∨ ∃ m, e = .stuck m)) :=
  Hoare.releaseId' (fun s hs _ q hq => ⟨hs, fun p hp => by
      rcases hq with rfl | ⟨g, hg, rfl⟩
      · cases hp
      · cases hp
        have := hO releaseGw [.handle id] s.gwCalls
        rw [hg] at this
        exact this.1.cls⟩)
    (fun _ hs _ => ⟨hs, .inl rfl⟩) (fun _ _ hs _ => ⟨hs, .inr ⟨_, rfl⟩⟩)

/-- A release step whose answered panic is not a logic panic, for every unit `U` admits. -/
def StepT7 {α : Type} (U : α → Prop) (step : α → M (Option Panic)) : Prop :=
  ∀ u e0, U u → Hoare (fun s => s.env = e0) (step u)
    (fun q s => s.env = e0 ∧ ∀ p, q = some p → p.cls ≠ .logic) (fun e s => s.env = e0 ∧ RelQuiet e)

/-- A release unit fit for T7: a handle; or a call of a `release` function of the program on
arguments of its parameter types that fit (the frame `callRelease` binds them in is then one the
proof layer's analysis of the body describes). -/
def UnitOK7 (pg : Program) : RelUnit → Prop
  | .handle _ => True
  | .call fn vs => fn ∈ pg.fns ∧ fn.releases.isSome = true ∧
      All2 (fun (q : Param) w => HasTy q.ty w ∧ Fits w) fn.params vs

/-- Release steps of fuel `n` raise no logic panic (T7). -/
def RelOK (cx : Ctx) (n : Nat) : Prop := StepT7 (UnitOK7 cx.prog) (relStepOf cx (callRelease cx n))

theorem releaseUnwind_postG {α : Type} {step : α → M (Option Panic)} (hQ : StepQ step)
    (e0 : List (String × Binding)) :
    ∀ (p : Panic) (us : List α), Hoare (fun s => s.env = e0) (releaseUnwind step p us)
      (fun p' s => s.env = e0 ∧ p'.cls = p.cls) (fun e s => s.env = e0 ∧ RelQuiet e)
  | _, [] => by rw [releaseUnwind]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | p, u :: _ => by
      rw [releaseUnwind]
      refine Hoare.bind' (hQ u e0) fun q => ?_
      cases q with
      | none => exact releaseUnwind_postG hQ e0 _ _
      | some q =>
          exact Hoare.post (releaseUnwind_postG hQ e0 _ _) fun _ _ h => ⟨h.1, h.2.trans (Panic.cls_suppress p q)⟩

theorem releaseAll_postG {α : Type} {U : α → Prop} {step : α → M (Option Panic)} (hS : StepT7 U step)
    (hQ : StepQ step) (e0 : List (String × Binding)) :
    ∀ (us : List α), (∀ u ∈ us, U u) → Hoare (fun s => s.env = e0) (releaseAll step us)
      (fun q s => s.env = e0 ∧ ∀ p, q = some p → p.cls ≠ .logic) (fun e s => s.env = e0 ∧ RelQuiet e)
  | [], _ => by rw [releaseAll]; exact Hoare.pure' fun _ h => ⟨h, fun _ hp => by cases hp⟩
  | u :: us, hU => by
      rw [releaseAll]
      refine Hoare.bind' (hS u e0 (hU u (.head _))) fun q => ?_
      cases q with
      | none => exact Hoare.pre (releaseAll_postG hS hQ e0 us fun u' h => hU u' (.tail _ h)) fun _ h => h.1
      | some q =>
          exact Hoare.withFact fun hq => Hoare.map' (Hoare.post (Hoare.pre (releaseUnwind_postG hQ e0 _ _)
            fun _ h => h.1) fun _ _ h => ⟨h.1, fun _ hp => by cases hp; rw [h.2]; exact hq q rfl⟩)

/-- The handle step is sound: its panic is a resource group (`ReleaseRaise`). -/
theorem releaseId_t7 {cx : Ctx} (hO : OracleTrusted cx) {U : RelUnit → Prop}
    {call : Fn → List Val → M (Option Panic)}
    (hc : ∀ fn vs, U (.call fn vs) → ∀ e0, Hoare (fun s => s.env = e0) (call fn vs)
      (fun q s => s.env = e0 ∧ ∀ p, q = some p → p.cls ≠ .logic) (fun e s => s.env = e0 ∧ RelQuiet e)) :
    StepT7 U (relStepOf cx call) := by
  intro u e0 hU
  cases u with
  | handle i =>
      exact Hoare.conseq (releaseId_post hO (id := i) e0) (fun _ h => h)
        (fun _ _ h => ⟨h.1, fun p hp => by rw [h.2 p hp]; decide⟩)
        (fun _ _ h => ⟨h.1, by rcases h.2 with h | h; exact .inl h; exact .inr (.inl h)⟩)
  | call fn vs => exact hc fn vs hU e0

/-! ### The units of a value of a type -/

theorem relFn_some {p : Program} {r : String} {fn : Fn} (h : p.releaseFn r = some fn) :
    fn ∈ p.fns ∧ fn.releases = some r := by
  unfold Program.releaseFn at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem relTyFields_lookup7 {p : Program} : ∀ {ms : List (String × Ty)} {tag : String} {t : Ty},
    relTyFields p ms = true → ms.lookup tag = some t → relTyOk p t = true
  | [], _, _, _, hl => by simp at hl
  | (m, t') :: ms, tag, t, h, hl => by
      simp only [relTyFields, Bool.and_eq_true] at h
      by_cases hm : tag = m
      · subst hm; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; subst hl; exact h.1
      · have e : (tag == m) = false := by simpa using hm
        simp only [List.lookup_cons, e] at hl
        exact relTyFields_lookup7 h.2 hl

theorem hasTyFields_params : ∀ {ps : List Param} {fts : List (String × Ty)} {fvs : List (String × Val)},
    HasTyFields fts fvs → (∀ q ∈ fvs, Fits q.2) → ps.map (·.ty) = fts.map (·.2) →
    All2 (fun (q : Param) w => HasTy q.ty w ∧ Fits w) ps (fieldVals fvs)
  | [], _, _, .nil, _, _ => by rw [fieldVals]; exact .nil
  | [], _, _, .cons _ _, _, h => by simp at h
  | _ :: _, _, _, .nil, _, h => by simp at h
  | _ :: _, _, _, .cons h1 hs, hf, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [fieldVals]
      exact .cons ⟨h.1 ▸ h1, hf _ (.head _)⟩ (hasTyFields_params hs (fun q hq => hf q (.tail _ hq)) h.2)

/-! ### Values that release nothing -/

theorem relUnitsList_nil {p : Program} : ∀ {vs : List Val}, (∀ w ∈ vs, Val.relUnits p w = []) →
    Val.relUnitsList p vs = []
  | [], _ => rfl
  | w :: vs, h => by
      rw [Val.relUnitsList, h w (List.mem_cons_self ..),
        relUnitsList_nil fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

theorem relUnitsPairs_nil {p : Program} : ∀ {es : List (Val × Val)}, (∀ kv ∈ es, Val.relUnits p kv.1 = []) →
    (∀ kv ∈ es, Val.relUnits p kv.2 = []) → Val.relUnitsPairs p es = []
  | [], _, _ => rfl
  | (k, v) :: es, h1, h2 => by
      rw [Val.relUnitsPairs, h1 (k, v) (List.mem_cons_self ..), h2 (k, v) (List.mem_cons_self ..),
        relUnitsPairs_nil (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx))]
      rfl

theorem fieldsRelFree_lookup {p : Program} : ∀ {fts : List (String × Ty)}, fieldsRelFree p fts = true →
    ∀ {f : String} {t : Ty}, fts.lookup f = some t → t.relFree p = true
  | [], _, _, _, h => by simp at h
  | (g, t') :: fts, hp, f, t, h => by
      simp only [fieldsRelFree, Bool.and_eq_true] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsRelFree_lookup hp.2 h

mutual
/-- A value of a `relFree` type releases nothing. -/
theorem HasTy.relUnits_free {p : Program} : ∀ {t : Ty} {v : Val}, HasTy t v → t.relFree p = true →
    Val.relUnits p v = []
  | _, _, .range _ _ _, _ | _, _, .integral _, _ | _, _, .position _ _, _ | _, _, .decimal _ _, _
  | _, _, .float _ _ _, _ | _, _, .boolean _, _ | _, _, .enum _, _
  | _, _, .none _, _ => by rw [Val.relUnits]
  | _, _, .record hf, h => by
      simp only [Ty.relFree, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      rw [Val.relUnits, h.1]
      exact HasTyFields.relUnits_free hf h.2
  | _, _, .union hl hw, h => by
      rw [Val.relUnits]; exact HasTy.relUnits_free hw (fieldsRelFree_lookup (by simpa [Ty.relFree] using h) hl)
  | _, _, .some hw, h => by rw [Val.relUnits]; exact HasTy.relUnits_free hw (by simpa [Ty.relFree] using h)
  | _, _, .list hw, h => by
      rw [Val.relUnits]
      exact relUnitsList_nil fun w hm => HasTy.relUnits_free (hw w hm) (by simpa [Ty.relFree] using h)
  | _, _, .set hw, h => by
      rw [Val.relUnits]
      exact relUnitsList_nil fun w hm => HasTy.relUnits_free (hw w hm) (by simpa [Ty.relFree] using h)
  | _, _, .map hk hv, h => by
      simp only [Ty.relFree, Bool.and_eq_true] at h
      rw [Val.relUnits]
      exact relUnitsPairs_nil (fun kv hm => HasTy.relUnits_free (hk kv hm) h.1)
        (fun kv hm => HasTy.relUnits_free (hv kv hm) h.2)
  | _, _, .fn he, h => by
      have hn : NoRelease p := fun fn hf => by
        simp only [Ty.relFree, List.all_eq_true, Option.isNone_iff_eq_none] at h; exact h fn hf
      rw [Val.relUnits, relUnits_noRel hn, he]; rfl
  | _, _, .iter hw, h => by
      rw [Val.relUnits, Val.relUnits]
      exact relUnitsList_nil fun w hm => HasTy.relUnits_free (hw w hm) (by simpa [Ty.relFree] using h)
  | _, _, .handle, h => by simp [Ty.relFree] at h
  | _, _, .namedRecord hl hf, h => by
      simp only [Ty.relFree] at h
      have hd := fieldsRelFree_lookup_true h hl
      simp only [Ty.relFree, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
      rw [Val.relUnits, hd.1]
      exact HasTyFields.relUnits_free hf (by rw [fieldsRelFree_closeFields h]; exact hd.2)
  | _, _, .namedUnion hl ht hw, h => by
      simp only [Ty.relFree] at h
      have hd := fieldsRelFree_lookup_true h hl
      simp only [Ty.relFree] at hd
      rw [Val.relUnits]
      exact HasTy.relUnits_free hw (fieldsRelFree_lookup (by rw [fieldsRelFree_closeFields h]; exact hd) ht)

theorem HasTyFields.relUnits_free {p : Program} : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)},
    HasTyFields fts fvs → fieldsRelFree p fts = true → Val.relUnitsFields p fvs = []
  | _, _, .nil, _ => rfl
  | _, _, .cons hw rest, h => by
      simp only [fieldsRelFree, Bool.and_eq_true] at h
      rw [Val.relUnitsFields, HasTy.relUnits_free hw h.1, HasTyFields.relUnits_free rest h.2]; rfl
end

mutual
/-- **Every release unit of a value of its type is fit for T7**, when the type's records release
themselves (`relTyOk`): a release call's arguments are the record's field values, of the field
types, which are its parameter types. -/
theorem relUnits_ok7 {p : Program} : ∀ (v : Val) {t : Ty}, relTyOk p t = true → HasTy t v → Fits v →
    ∀ u ∈ Val.relUnits p v, UnitOK7 p u
  | .handle _, _, _, _, _, u, hu => by
      simp only [Val.relUnits, List.mem_singleton] at hu; subst hu; trivial
  | .record r fvs, _, ht, hh, hf, u, hu => by
      cases hh with
      | record hfs =>
        have hfv : ∀ q ∈ fvs, Fits q.2 := by cases hf with | record _ _ h => exact h
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        cases hrf : p.releaseFn r with
        | some fn =>
            rw [hrf] at hu ht
            simp only [List.mem_singleton] at hu; subst hu
            obtain ⟨hm, hr⟩ := relFn_some hrf
            exact ⟨hm, by rw [hr]; rfl, hasTyFields_params hfs hfv (by simpa using ht)⟩
        | none =>
            rw [hrf] at hu ht
            exact relUnitsFields_ok7 fvs ht hfs hfv u hu
      | namedRecord hl hfs =>
        -- a recursive group's member (#897): its definition closed with the group, a record
        have ht' := relTyOk_unfold ht (unfold_of_record hl)
        have hfv : ∀ q ∈ fvs, Fits q.2 := by cases hf with | record _ _ h => exact h
        simp only [relTyOk] at ht'
        rw [Val.relUnits] at hu
        cases hrf : p.releaseFn r with
        | some fn =>
            rw [hrf] at hu ht'
            simp only [List.mem_singleton] at hu; subst hu
            obtain ⟨hm, hr⟩ := relFn_some hrf
            exact ⟨hm, by rw [hr]; rfl, hasTyFields_params hfs hfv (by simpa using ht')⟩
        | none =>
            rw [hrf] at hu ht'
            exact relUnitsFields_ok7 fvs ht' hfs hfv u hu
  | .tagged tag v, _, ht, hh, hf, u, hu => by
      cases hh with
      | union hl hv =>
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hf' : Fits v := by cases hf with | tagged _ _ h => exact h
        exact relUnits_ok7 v (relTyFields_lookup7 ht hl) hv hf' u hu
      | namedUnion hl hlk hv =>
        have ht' := relTyOk_unfold ht (unfold_of_union hl)
        simp only [relTyOk] at ht'
        rw [Val.relUnits] at hu
        have hf' : Fits v := by cases hf with | tagged _ _ h => exact h
        exact relUnits_ok7 v (relTyFields_lookup7 ht' hlk) hv hf' u hu
  | .some v, _, ht, hh, hf, u, hu => by
      cases hh with
      | some hv =>
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hf' : Fits v := by cases hf with | some _ h => exact h
        exact relUnits_ok7 v ht hv hf' u hu
  | .closure _ _, _, ht, hh, _, u, hu => by
      cases hh with
      | fn =>
        have hn : NoRelease p := fun fn hfn => by simp [relTyOk] at ht; exact ht fn hfn
        rw [relUnits_noRel hn] at hu
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        trivial
  | .iter (.list xs) _, _, ht, hh, hf, u, hu => by
      cases hh with
      | iter hxs =>
        simp only [relTyOk] at ht
        simp only [Val.relUnits] at hu
        have hf' : ∀ w ∈ xs, Fits w := by
          cases hf with | iter _ _ h => cases h with | list _ _ h' => exact h'
        exact relUnitsList_ok7 xs ht (fun w hw => ⟨hxs w hw, hf' w hw⟩) u hu
  | .iter (.handle _) _, _, _, hh, _, _, _
  | .iter (.record _ _) _, _, _, hh, _, _, _
  | .iter (.tagged _ _) _, _, _, hh, _, _, _
  | .iter (.some _) _, _, _, hh, _, _, _
  | .iter (.closure _ _) _, _, _, hh, _, _, _
  | .iter (.iter _ _) _, _, _, hh, _, _, _
  | .iter (.set _) _, _, _, hh, _, _, _
  | .iter (.map _) _, _, _, hh, _, _, _
  | .iter (.int _) _, _, _, hh, _, _, _
  | .iter (.dec ..) _, _, _, hh, _, _, _
  | .iter (.flt ..) _, _, _, hh, _, _, _
  | .iter (.bool _) _, _, _, hh, _, _, _
  | .iter (.lit ..) _, _, _, hh, _, _, _
  | .iter (.none) _, _, _, hh, _, _, _ => by cases hh
  | .list vs, _, ht, hh, hf, u, hu => by
      cases hh with
      | list hw =>
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hf' : ∀ w ∈ vs, Fits w := by cases hf with | list _ _ h => exact h
        exact relUnitsList_ok7 vs ht (fun w h => ⟨hw w h, hf' w h⟩) u hu
  | .set vs, _, ht, hh, hf, u, hu => by
      cases hh with
      | set hw =>
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hf' : ∀ w ∈ vs, Fits w := by cases hf with | set _ _ h => exact h
        exact relUnitsList_ok7 vs ht (fun w h => ⟨hw w h, hf' w h⟩) u hu
  | .map es, _, ht, hh, hf, u, hu => by
      cases hh with
      | map hk hv =>
        simp only [relTyOk, Bool.and_eq_true] at ht
        rw [Val.relUnits] at hu
        have hfk : ∀ kv ∈ es, Fits kv.1 := by cases hf with | map _ _ h1 _ => exact h1
        have hfv : ∀ kv ∈ es, Fits kv.2 := by cases hf with | map _ _ _ h2 => exact h2
        exact relUnitsPairs_ok7 es ht.1 ht.2 (fun kv h => ⟨hk kv h, hfk kv h⟩) (fun kv h => ⟨hv kv h, hfv kv h⟩) u hu
  | .int _, _, _, _, _, u, hu | .dec .., _, _, _, _, u, hu | .flt .., _, _, _, _, u, hu
  | .bool _, _, _, _, _, u, hu | .lit .., _, _, _, _, u, hu
  | .none, _, _, _, _, u, hu => by simp [Val.relUnits] at hu

theorem relUnitsFields_ok7 {p : Program} : ∀ (fvs : List (String × Val)) {fts : List (String × Ty)},
    relTyFields p fts = true → HasTyFields fts fvs → (∀ q ∈ fvs, Fits q.2) →
    ∀ u ∈ Val.relUnitsFields p fvs, UnitOK7 p u
  | [], _, _, _, _, u, hu => by simp [Val.relUnitsFields] at hu
  | (_, v) :: fvs, _, ht, hh, hf, u, hu => by
      cases hh with
      | cons h1 hs =>
        simp only [relTyFields, Bool.and_eq_true] at ht
        rw [Val.relUnitsFields, List.mem_append] at hu
        rcases hu with hu | hu
        · exact relUnits_ok7 v ht.1 h1 (hf _ (.head _)) u hu
        · exact relUnitsFields_ok7 fvs ht.2 hs (fun q hq => hf q (.tail _ hq)) u hu

theorem relUnitsList_ok7 {p : Program} : ∀ (vs : List Val) {t : Ty}, relTyOk p t = true →
    (∀ w ∈ vs, HasTy t w ∧ Fits w) → ∀ u ∈ Val.relUnitsList p vs, UnitOK7 p u
  | [], _, _, _, u, hu => by simp [Val.relUnitsList] at hu
  | v :: vs, _, ht, hw, u, hu => by
      rw [Val.relUnitsList, List.mem_append] at hu
      rcases hu with hu | hu
      · exact relUnits_ok7 v ht (hw v (.head _)).1 (hw v (.head _)).2 u hu
      · exact relUnitsList_ok7 vs ht (fun w h => hw w (.tail _ h)) u hu

theorem relUnitsPairs_ok7 {p : Program} : ∀ (es : List (Val × Val)) {kt vt : Ty}, relTyOk p kt = true →
    relTyOk p vt = true → (∀ kv ∈ es, HasTy kt kv.1 ∧ Fits kv.1) → (∀ kv ∈ es, HasTy vt kv.2 ∧ Fits kv.2) →
    ∀ u ∈ Val.relUnitsPairs p es, UnitOK7 p u
  | [], _, _, _, _, _, _, u, hu => by simp [Val.relUnitsPairs] at hu
  | (k, v) :: es, _, _, hkt, hvt, hk, hv, u, hu => by
      rw [Val.relUnitsPairs, List.mem_append, List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · exact relUnits_ok7 k hkt (hk _ (.head _)).1 (hk _ (.head _)).2 u hu
      · exact relUnits_ok7 v hvt (hv _ (.head _)).1 (hv _ (.head _)).2 u hu
      · exact relUnitsPairs_ok7 es hkt hvt (fun kv h => hk kv (.tail _ h)) (fun kv h => hv kv (.tail _ h)) u hu
end

/-- The units of a typed binding of a frame (`RInv`), whose type's records release themselves. -/
theorem relUnits_binding {pg : Program} {Γ : Env} {pre env : List (String × Binding)} {x : String}
    {b : Binding} {t : Ty} {w : Val} (hR : RInv pg Γ (pre ++ env)) (hl : env.lookup x = some b)
    (hty : b.ty = some t) (hv : b.val = some w) (hok : t.positionOk = true) (hrel : relTyOk pg t = true) :
    ∀ u ∈ Val.relUnits pg w, UnitOK7 pg u := by
  have hl' : (pre ++ env).lookup x = some b := lookup_of_suffix hR.nd hl
  exact relUnits_ok7 w hrel (hR.hasTy x b t w hl' hty hv hok) (hR.fits _ (List.lookup_mem' hl') w hv)

/-- A binding at the head of a frame keeps its type in every later frame. -/
theorem frame_head_ty {A : List String} {x : String} {bx : Binding} {e env : List (String × Binding)}
    (hF : Frame A ((x, bx) :: e) env) {b : Binding} (hl : env.lookup x = some b) : b.ty = bx.ty := by
  obtain ⟨⟨pre, rest, rfl, hall⟩, hnd⟩ := hF
  cases rest with
  | nil => cases hall
  | cons q rest' =>
    cases hall with
    | cons hv _ =>
      obtain ⟨hn, hty, _⟩ := hv
      obtain ⟨qx, qb⟩ := q
      simp only at hn hty
      subst hn
      have h1 : (pre ++ (qx, qb) :: rest').lookup qx = some qb := lookup_of_suffix hnd (by simp)
      rw [h1] at hl; cases hl; exact hty

theorem spost_env {fc : PCx} {st : AFState} {Γ : Env} {env : List (String × Binding)} {b : List Stmt} {fl : Flow}
    {r : Option Env} {q : Except Signal Unit} {s' s'' : St} (he : s''.env = s'.env)
    (h : SPost pg fc st Γ env b fl r (q, s')) : SPost pg fc st Γ env b fl r (q, s'') := by
  cases q with
  | ok u => obtain ⟨a, b, c, d, f, e⟩ := h; exact ⟨a, b, c, d, he ▸ f, he ▸ e⟩
  | error e =>
      cases e with
      | next => obtain ⟨a, b, c, f, d⟩ := h; exact ⟨a, b, c, he ▸ f, he ▸ d⟩
      | exit => obtain ⟨a, b, c, f, d⟩ := h; exact ⟨a, b, c, he ▸ f, he ▸ d⟩
      | ret v =>
          obtain ⟨a, b, envr, pre, c, d, t, h1, h2, h3, h4, rest⟩ := h
          exact ⟨a, b, envr, pre, c, d, t, h1, he ▸ h2, he ▸ h3, he ▸ h4, rest⟩
      | panic _ =>
          obtain ⟨hn, Γ', h1, h2, h3, h4, h5⟩ := h
          exact ⟨hn, Γ', he ▸ h1, h2, h3, he ▸ h4, he ▸ h5⟩
      | fatal | stuck _ | fuel => trivial


theorem attempt_run {α : Type} (x : M α) (s : St) :
    (ExceptT.run (attempt x)).run s = (.ok ((ExceptT.run x).run s).1, ((ExceptT.run x).run s).2) := by
  have := Hoare.attempt' (P := (· = s)) (E := fun _ _ => False)
    (Q := fun r s' => (ExceptT.run x).run s = (r, s')) (Hoare.self x s) s rfl
  revert this
  generalize (ExceptT.run (attempt x)).run s = p
  obtain ⟨q, s'⟩ := p
  cases q with
  | ok r => intro h; simp only [Post] at h; rw [h]
  | error e => intro h; exact h.elim

/-- A completion that leaves a `with` through its release: not an abort of the program. -/
def NotAbort (r : Except Signal Unit) : Prop :=
  r = .ok () ∨ (∃ v, r = .error (.ret v)) ∨ r = .error .exit ∨ r = .error .next ∨ ∃ p, r = .error (.panic p)

/-- At a normal completion of a block, its frame is (a suffix of) one where the invariant holds. -/
theorem spost_rinv {fc : PCx} {st : AFState} {Γ : Env} {env : List (String × Binding)} {b : List Stmt}
    {fl : Flow} {r : Option Env} {q : Except Signal Unit} {s' : St} (h : SPost pg fc st Γ env b fl r (q, s'))
    (hq : q = .ok () ∨ (∃ v, q = .error (.ret v)) ∨ q = .error .exit ∨ q = .error .next) :
    ∃ Γ' pre, RInv pg Γ' (pre ++ s'.env) := by
  rcases hq with rfl | ⟨v, rfl⟩ | rfl | rfl
  · obtain ⟨_, Γ', _, _, _, ha⟩ := h; exact ⟨Γ', [], ha.1.r⟩
  · obtain ⟨_, Γ', envr, pre, _, _, _, ha, he, _⟩ := h; exact ⟨Γ', pre, he ▸ ha.1.r⟩
  · obtain ⟨_, _, Γ', _, ha⟩ := h; exact ⟨Γ', [], ha.1.r⟩
  · obtain ⟨_, _, Γ', _, ha⟩ := h; exact ⟨Γ', [], ha.1.r⟩

/-- The end of a `with` scope (`withExit`): release what the owner `h` holds unless the body ended
the program, and pass the body's completion on, get stuck or fault, or panic: with a release panic
that is not a logic panic (R-15-WITH-13: the first unit's release that panics; `hU`: on a normal
exit every unit the owner holds is fit for T7), or the body's own panic still propagating
(R-15-WITH-14: a release during the unwind only adds suppressed panics). -/
theorem with_tailG {α : Type} {U : α → Prop} {step : α → M (Option Panic)} {units : Val → List α}
    (hS : StepT7 U step) (hQ : StepQ step) {h : String} (r : Except Signal Unit) (s0 : St)
    (hU : (r = .ok () ∨ (∃ v, r = .error (.ret v)) ∨ r = .error .exit ∨ r = .error .next) →
      ∀ b w, s0.env.lookup h = some b → b.val = some w → ∀ u ∈ units w, U u) :
    Hoare (fun s => s.env = s0.env) (withExit step units h r)
      (fun a s => s.env = s0.env ∧ Except.ok a = r)
      (fun e s => s.env = s0.env ∧ (Except.error e = r ∨ RelQuiet e ∨
        ∃ p, e = .panic p ∧ NotAbort r ∧
          (p.cls ≠ .logic ∨ ∃ p0, r = .error (.panic p0) ∧ p.cls = p0.cls))) := by
  have hlift : Hoare (fun s => s.env = s0.env) (liftExcept r : M Unit)
      (fun a s => s.env = s0.env ∧ Except.ok a = r)
      (fun e s => s.env = s0.env ∧ (Except.error e = r ∨ RelQuiet e ∨
        ∃ p, e = .panic p ∧ NotAbort r ∧
          (p.cls ≠ .logic ∨ ∃ p0, r = .error (.panic p0) ∧ p.cls = p0.cls))) := by
    cases r with
    | ok u => exact Hoare.pure' fun _ h => ⟨h, rfl⟩
    | error e => exact Hoare.throw' fun _ h => ⟨h, .inl rfl⟩
  have herr : ∀ (e : Signal) (s : St), s.env = s0.env ∧ RelQuiet e →
      s.env = s0.env ∧ (Except.error e = r ∨ RelQuiet e ∨
        ∃ p, e = .panic p ∧ NotAbort r ∧
          (p.cls ≠ .logic ∨ ∃ p0, r = .error (.panic p0) ∧ p.cls = p0.cls)) :=
    fun _ _ ⟨he, hf⟩ => ⟨he, .inr (.inl hf)⟩
  have hlk : Hoare (fun s => s.env = s0.env) (lookup h) (fun b s => s.env = s0.env ∧ s0.env.lookup h = some b)
      (fun e s => s.env = s0.env ∧ RelQuiet e) :=
    Hoare.intro fun s1 e1 => Hoare.conseq (lookup_post (x := h) s1) (fun _ h => h)
      (fun _ _ h => by rw [h.1, e1]; exact ⟨rfl, e1 ▸ h.2⟩)
      (fun _ _ h => ⟨by rw [h.1, e1], .inr (.inl h.2)⟩)
  rcases withExit_cases step units h r with ⟨_, he⟩ | ⟨p, rfl, he⟩ | ⟨hn, he⟩ <;> rw [he]
  · exact hlift
  · unfold withUnwind
    refine Hoare.bind' (Hoare.conseq hlk (fun _ h => h) (fun _ _ h => h) herr) fun _ => ?_
    refine Hoare.bind' (Hoare.conseq (releaseUnwind_postG hQ s0.env p _) (fun _ h => h.1) (fun _ _ h => h)
      herr) fun p' => ?_
    exact Hoare.throw' fun _ h => ⟨h.1, .inr (.inr ⟨p', rfl, .inr (.inr (.inr (.inr ⟨p, rfl⟩))),
      .inr ⟨p, rfl, h.2⟩⟩)⟩
  · have hna : NotAbort r := by
      rcases hn with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    unfold withNormal
    refine Hoare.bind' (Hoare.conseq hlk (fun _ h => h) (fun _ _ h => h) herr) fun b =>
      Hoare.intro fun s1 ⟨e1, hb⟩ => ?_
    have hUb : ∀ u ∈ (b.val.map units).getD [], U u := by
      intro u hu
      cases hv : b.val with
      | none => rw [hv] at hu; simp at hu
      | some w => rw [hv] at hu; exact hU hn b w hb hv u hu
    refine Hoare.bind' (Hoare.conseq (releaseAll_postG hS hQ s0.env _ hUb) (fun s h => by subst h; exact e1)
      (fun _ _ h => h) herr) fun q => ?_
    cases q with
    | none => exact Hoare.pre hlift fun _ h => h.1
    | some q =>
        dsimp only
        split
        · refine Hoare.withFact fun hq => ?_
          refine Hoare.bind' (Hoare.conseq (releaseUnwind_postG hQ s0.env q _) (fun _ h => h.1)
            (fun _ _ h => h) herr) fun p' => ?_
          exact Hoare.throw' fun _ h => ⟨h.1, .inr (.inr ⟨p', rfl, hna, .inl (by rw [h.2]; exact hq q rfl)⟩)⟩
        · exact Hoare.throw' fun _ h => ⟨h.1, .inr (.inr ⟨q, rfl, hna, .inl (h.2 q rfl)⟩)⟩

/-! ## Many branches -/


/-- A property of states that survives joining with a state of the same shape,
on either side. -/
def JoinStable (st : AState) (P : AState → Prop) : Prop :=
  ∀ a b, AState.shape a = AState.shape st → AState.shape b = AState.shape st →
    (P a → P (a.join b)) ∧ (P b → P (a.join b))

theorem fold_fall {st : AState} {P : AState → Prop} {H : RelDom.Facts → Prop} (hP : JoinStable st P)
    (hH : ∀ a b, (H a → H (RelDom.factsJoin a b)) ∧ (H b → H (RelDom.factsJoin a b))) :
    ∀ (fs : List Flow) (acc : Flow), FlowEq st acc → (∀ f ∈ fs, FlowOK st f) →
      ((∃ y : AFState, acc.fall = some y ∧ H y.f ∧ P y.b) ∨
        ∃ f ∈ fs, ∃ x : AFState, f.fall = some x ∧ H (RelDom.popFacts x.f x.b st) ∧ P (kept st x.b)) →
      ∃ y : AFState, (fs.foldl (fun acc f => acc.mergeK (f.outerK st)) acc).fall = some y ∧ H y.f ∧ P y.b
  | [], acc, _, _, h => by
      rcases h with h | ⟨_, hf, _⟩
      · exact h
      · cases hf
  | f :: fs, acc, hacc, hfs, h => by
      have hf := hfs f (.head _)
      have hout := hf.outerK
      refine fold_fall hP hH fs _ (hacc.mergeK hout) (fun g hg => hfs g (.tail _ hg)) ?_
      simp only [Flow.mergeK]
      rcases h with ⟨y, hy, hHy, hPy⟩ | ⟨g, hg, x, hx, hHx, hPx⟩
      · refine .inl ?_
        rw [hy]
        cases hz : (f.outerK st).fall with
        | none => exact ⟨y, rfl, hHy, hPy⟩
        | some z =>
            exact ⟨{ b := y.b.join z.b, f := RelDom.factsJoin y.f z.f }, rfl, (hH y.f z.f).1 hHy,
              (hP y.b z.b (hacc.1 y hy) (hout.1 z hz)).1 hPy⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · refine .inl ?_
          have hk : (g.outerK st).fall = some (x.outerIn st) := by
            show Option.map _ g.fall = _
            rw [hx]; rfl
          rw [hk]
          cases hy : acc.fall with
          | none => exact ⟨x.outerIn st, rfl, hHx, hPx⟩
          | some y =>
              exact ⟨{ b := y.b.join (x.outerIn st).b, f := RelDom.factsJoin y.f (x.outerIn st).f }, rfl,
                (hH y.f _).2 hHx, (hP y.b _ (hacc.1 y hy) (hout.1 _ hk)).2 hPx⟩
        · exact .inr ⟨g, hg, x, hx, hHx, hPx⟩

theorem fold_next {st : AState} : ∀ (fs : List Flow) (acc : Flow) (x : AFState),
    (x ∈ acc.next ∨ ∃ f ∈ fs, ∃ x', x' ∈ f.next ∧ x = x'.outerIn st) →
    x ∈ (fs.foldl (fun acc f => acc.mergeK (f.outerK st)) acc).next
  | [], acc, x, h => by
      rcases h with h | ⟨_, hf, _⟩
      · exact h
      · cases hf
  | f :: fs, acc, x, h => by
      refine fold_next fs _ x ?_
      rcases h with h | ⟨g, hg, x', hx', rfl⟩
      · exact .inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl (List.mem_append_right _ (List.mem_map_of_mem hx'))
        · exact .inr ⟨g, hg, x', hx', rfl⟩

theorem fold_exits {st : AState} : ∀ (fs : List Flow) (acc : Flow) (x : AFState),
    (x ∈ acc.exits ∨ ∃ f ∈ fs, ∃ x', x' ∈ f.exits ∧ x = x'.outerIn st) →
    x ∈ (fs.foldl (fun acc f => acc.mergeK (f.outerK st)) acc).exits
  | [], acc, x, h => by
      rcases h with h | ⟨_, hf, _⟩
      · exact h
      · cases hf
  | f :: fs, acc, x, h => by
      refine fold_exits fs _ x ?_
      rcases h with h | ⟨g, hg, x', hx', rfl⟩
      · exact .inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl (List.mem_append_right _ (List.mem_map_of_mem hx'))
        · exact .inr ⟨g, hg, x', hx', rfl⟩

theorem fold_fall0 {st : AState} {P : AState → Prop} (hP : JoinStable st P) :
    ∀ (fs : List Flow) (acc : Flow), FlowEq st acc → (∀ f ∈ fs, FlowOK st f) →
      ((∃ y : AFState, acc.fall = some y ∧ y.f = [] ∧ P y.b) ∨
        ∃ f ∈ fs, ∃ x : AFState, f.fall = some x ∧ P (kept st x.b)) →
      ∃ y : AFState, (fs.foldl (fun acc f => acc.merge (f.outer st.length)) acc).fall = some y ∧ y.f = [] ∧ P y.b
  | [], acc, _, _, h => by
      rcases h with h | ⟨_, hf, _⟩
      · exact h
      · cases hf
  | f :: fs, acc, hacc, hfs, h => by
      have hf := hfs f (.head _)
      have hout := hf.outer
      refine fold_fall0 hP fs _ (hacc.merge hout) (fun g hg => hfs g (.tail _ hg)) ?_
      simp only [Flow.merge]
      rcases h with ⟨y, hy, _, hPy⟩ | ⟨g, hg, x, hx, hPx⟩
      · refine .inl ?_
        rw [hy]
        cases hz : (f.outer st.length).fall with
        | none => exact ⟨.ofB y.b, rfl, rfl, hPy⟩
        | some z => exact ⟨.ofB (y.b.join z.b), rfl, rfl, (hP y.b z.b (hacc.1 y hy) (hout.1 z hz)).1 hPy⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · refine .inl ?_
          have hk : (g.outer st.length).fall = some (.ofB (kept st x.b)) := by
            show Option.map _ g.fall = _
            rw [hx]; rfl
          rw [hk]
          cases hy : acc.fall with
          | none => exact ⟨.ofB (kept st x.b), rfl, rfl, hPx⟩
          | some y => exact ⟨.ofB (y.b.join (kept st x.b)), rfl, rfl, (hP y.b _ (hacc.1 y hy) (hout.1 _ hk)).2 hPx⟩
        · exact .inr ⟨g, hg, x, hx, hPx⟩

theorem fold_next0 {st : AState} : ∀ (fs : List Flow) (acc : Flow) (x : AFState),
    (x ∈ acc.next ∨ ∃ f ∈ fs, ∃ x', x' ∈ f.next ∧ x = AFState.ofB (kept st x'.b)) →
    x ∈ (fs.foldl (fun acc f => acc.merge (f.outer st.length)) acc).next
  | [], acc, x, h => by
      rcases h with h | ⟨_, hf, _⟩
      · exact h
      · cases hf
  | f :: fs, acc, x, h => by
      refine fold_next0 fs _ x ?_
      rcases h with h | ⟨g, hg, x', hx', rfl⟩
      · exact .inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl (List.mem_append_right _ (kept_mem_outer hx'))
        · exact .inr ⟨g, hg, x', hx', rfl⟩

theorem fold_exits0 {st : AState} : ∀ (fs : List Flow) (acc : Flow) (x : AFState),
    (x ∈ acc.exits ∨ ∃ f ∈ fs, ∃ x', x' ∈ f.exits ∧ x = AFState.ofB (kept st x'.b)) →
    x ∈ (fs.foldl (fun acc f => acc.merge (f.outer st.length)) acc).exits
  | [], acc, x, h => by
      rcases h with h | ⟨_, hf, _⟩
      · exact h
      · cases hf
  | f :: fs, acc, x, h => by
      refine fold_exits0 fs _ x ?_
      rcases h with h | ⟨g, hg, x', hx', rfl⟩
      · exact .inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl (List.mem_append_right _ (kept_mem_outer hx'))
        · exact .inr ⟨g, hg, x', hx', rfl⟩

theorem weaker_trans {A B C : Env} (h1 : Weaker A B) (h2 : Weaker B C) : Weaker A C := by
  refine ⟨fun y vc hc => ?_, fun y va ha => ?_⟩
  · obtain ⟨vb, hb, t2, r2, d2⟩ := h2.1 y vc hc
    obtain ⟨va, ha, t1, r1, d1⟩ := h1.1 y vb hb
    exact ⟨va, ha, t2.trans t1, r2.trans r1, fun h => d1 (d2 h)⟩
  · obtain ⟨vb, hb, t1⟩ := h1.2 y va ha
    obtain ⟨vc, hc, t2⟩ := h2.2 y vb hb
    exact ⟨vc, hc, t2.trans t1⟩

/-- `joinAll` is weaker than each of the environments it joins. -/
theorem foldl_join_weaker {K : Kills} {Γ g0 : Env} : ∀ (rs : List (Option Env)) (acc o : Option Env),
    (∀ g, acc = some g → All2 (RV K) Γ g) → (∀ r ∈ rs, ∀ g, r = some g → All2 (RV K) Γ g) →
    rs.foldlM join acc = .ok o →
    ((∃ g, acc = some g ∧ Weaker g0 g) ∨ some g0 ∈ rs) → ∃ Γj, o = some Γj ∧ Weaker g0 Γj
  | [], acc, o, _, _, h, hw => by
      simp only [List.foldlM_nil, except_pure_eq_ok] at h; subst h
      rcases hw with ⟨g, rfl, hw⟩ | hm
      · exact ⟨g, rfl, hw⟩
      · cases hm
  | r :: rs, acc, o, ha, hr, h, hw => by
      simp only [List.foldlM_cons, except_bind_eq_ok] at h
      obtain ⟨acc', hj, hrest⟩ := h
      have ha' := join_ok hj ha (hr r (.head _))
      refine foldl_join_weaker rs acc' o ha' (fun r' hr' => hr r' (.tail _ hr')) hrest ?_
      rcases hw with ⟨g, rfl, hw⟩ | hm
      · obtain ⟨Γj, rfl, hw'⟩ := join_left_weaker hj (ha g rfl) (hr r (.head _))
        exact .inl ⟨Γj, rfl, weaker_trans hw hw'⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · obtain ⟨Γj, rfl, hw'⟩ := join_right_weaker hj ha (hr _ (.head _) g0 rfl)
          exact .inl ⟨Γj, rfl, hw'⟩
        · exact .inr hm

/-! ## `case` -/

/-- The scrutinee's abstract type is `Check`'s, or binds nothing. -/
theorem scrutTy_agree {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {env : List (String × Binding)}
    {scr : Expr} {T : Ty} (hinv : EInv pg st Γ env) (hp : fcC.prog = fcP.prog) (h : infer fcC Γ (scrArg scr) scr = .ok T) :
    scrutTy fcP st scr = T ∨ scrutTy fcP st scr = .integral := by
  unfold scrutTy
  dsimp only
  split
  · rename_i T' hT'
    exact .inl (infer_agree fcC { prog := fcP.prog, fn := fcP.fn } hp Γ (envOf st) hinv.tyAgree (scrArg scr) scr T T' h hT').symm
  · exact .inr rfl

/-- A `case` binder's payload keeps the closures of the scrutinee (#450). -/
theorem binder_cloTy {pg : Program} {T : Ty} {p : Pat} {v pv : Val} {x : String} {pb : Option (String × Ty)}
    {t' : Ty} (hv : CloTy pg T v) (hm : matchPat p v = some (some (x, pv))) (hpb : patBinder T p = .ok pb)
    (hpb' : pb = some (x, t')) : CloTy pg t' pv := by
  subst hpb'
  cases p with
  | tag tag y =>
      cases v with
      | tagged tag' w =>
          simp only [matchPat] at hm
          split at hm
          · simp only [Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            rename_i heq
            have heq : tag = tag' := by simpa using heq
            subst heq
            cases T with
            | union nm mems =>
                simp only [patBinder] at hpb
                split at hpb
                · rename_i t0 ht0
                  simp only [except_pure_eq_ok, Option.some.injEq, Prod.mk.injEq] at hpb
                  obtain ⟨-, rfl⟩ := hpb
                  exact hv.union_inv _ ht0
                · simp [fail, throw, throwThe, MonadExceptOf.throw] at hpb
            | named n g =>
                -- a recursive group's union member (#993)
                obtain ⟨nm, mems, hu⟩ := patBinder_named_ok hpb
                rw [patBinder_named hu] at hpb
                simp only [patBinder] at hpb
                split at hpb
                · rename_i t0 ht0
                  simp only [except_pure_eq_ok, Option.some.injEq, Prod.mk.injEq] at hpb
                  obtain ⟨-, rfl⟩ := hpb
                  exact (hv.named_inv hu).union_inv _ ht0
                · simp [fail, throw, throwThe, MonadExceptOf.throw] at hpb
            | _ => simp [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at hpb
          · cases hm
      | _ => simp [matchPat] at hm
  | some y =>
      cases v with
      | some w =>
          simp only [matchPat, Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          cases T with
          | opt t0 =>
              simp only [patBinder, except_pure_eq_ok, Option.some.injEq, Prod.mk.injEq] at hpb
              obtain ⟨-, rfl⟩ := hpb
              exact hv.opt_inv
          | _ => simp [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at hpb
      | _ => simp [matchPat] at hm
  | none => cases v <;> simp [matchPat] at hm
  | lit e o => cases v <;> simp [matchPat] at hm
  | other => simp [matchPat] at hm

/-- **A `case` binder is sound**: the payload is valid for `Check`'s binder type,
fits, and is admitted by the abstract binder. -/
theorem binder_ok {env : List (String × Binding)} {T tA : Ty} {p : Pat} {v pv : Val} {x : String} {va : AVal}
    (htA : tA = T ∨ tA = .integral) (hc : Conc va v) (hf : Fits v) (hv : ValTy env T v)
    (hm : matchPat p v = some (some (x, pv))) {pb : Option (String × Ty)} (hpb : patBinder T p = .ok pb) :
    ∃ t', pb = some (x, t') ∧ Fits pv ∧ ValTy env t' pv ∧
      ∀ y t'' a', binderVal tA va p = some (y, t'', a') → y = x ∧ t'' = t' ∧ Conc a' pv := by
  cases p with
  | tag tag y =>
      cases v with
      | tagged tag' w =>
          simp only [matchPat] at hm
          split at hm
          · rename_i heq
            have heq : tag = tag' := by simpa using heq
            subst heq
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            cases T with
            | union nm mems =>
                simp only [patBinder] at hpb
                split at hpb
                · rename_i t' ht'
                  simp only [except_pure_eq_ok] at hpb; subst hpb
                  refine ⟨t', rfl, by cases hf; assumption, hv.union_inv t' ht', ?_⟩
                  intro y' t'' a' hb
                  rcases htA with rfl | rfl
                  · simp only [binderVal, ht', Option.some.injEq, Prod.mk.injEq] at hb
                    obtain ⟨rfl, rfl, rfl⟩ := hb
                    refine ⟨rfl, rfl, ?_⟩
                    cases hc with
                    | top => exact .top _
                    | ofTy hh =>
                        cases hh with
                        | union hl hh' =>
                            simp only [hl]
                            exact topOf_conc_any hh' (by cases hf; assumption)
                        | namedUnion => exact .top _
                    | tagged _ ha => simp only [beq_self_eq_true, ↓reduceIte]; exact ha
                    | tags hm ha => exact tagsAt_conc hm ha
                  · simp [binderVal] at hb
                · simp [fail, throw, throwThe, MonadExceptOf.throw] at hpb
            | named n g =>
                -- a recursive group's union member (#993): the analysis binds the payload to
                -- nothing it knows (`binderVal` reads a union's members only)
                obtain ⟨nm, mems, hu⟩ := patBinder_named_ok hpb
                rw [patBinder_named hu] at hpb
                simp only [patBinder] at hpb
                split at hpb
                · rename_i t' ht'
                  simp only [except_pure_eq_ok] at hpb; subst hpb
                  refine ⟨t', rfl, by cases hf; assumption, (hv.named_inv hu).union_inv t' ht', ?_⟩
                  intro y' t'' a' hb
                  rcases htA with rfl | rfl
                  · simp only [binderVal, hu, ht', Option.some.injEq, Prod.mk.injEq] at hb
                    obtain ⟨rfl, rfl, rfl⟩ := hb
                    refine ⟨rfl, rfl, ?_⟩
                    cases hc with
                    | top => exact .top _
                    | ofTy hh =>
                        cases hh with
                        | union => exact .top _
                        | namedUnion hl hmt hh' =>
                            simp only [Ty.unfold_union_of hl, hmt]
                            exact topOf_conc_any hh' (by cases hf; assumption)
                    | tagged _ ha => simp only [beq_self_eq_true, ↓reduceIte]; exact ha
                    | tags hm ha => exact tagsAt_conc hm ha
                  · simp [binderVal] at hb
                · simp [fail, throw, throwThe, MonadExceptOf.throw] at hpb
            | _ => simp [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at hpb
          · cases hm
      | _ => simp [matchPat] at hm
  | some y =>
      cases v with
      | some w =>
          simp only [matchPat, Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          cases T with
          | opt t' =>
              simp only [patBinder, except_pure_eq_ok] at hpb; subst hpb
              refine ⟨t', rfl, by cases hf; assumption, hv.opt_inv, ?_⟩
              intro y' t'' a' hb
              rcases htA with rfl | rfl
              · simp only [binderVal, Option.some.injEq, Prod.mk.injEq] at hb
                obtain ⟨rfl, rfl, rfl⟩ := hb
                refine ⟨rfl, rfl, ?_⟩
                cases hc with
                | top => exact .top _
                | ofTy hh => exact .top _
                | some ha => exact ha
                | present ha => exact ha
              · simp [binderVal] at hb
          | _ => simp [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at hpb
      | _ => simp [matchPat] at hm
  | none => cases v <;> simp [matchPat] at hm
  | lit e o =>
      cases v with
      | lit e' o' => simp only [matchPat] at hm; split at hm <;> simp at hm
      | _ => simp [matchPat] at hm
  | other => simp [matchPat] at hm

theorem aarms_mem {fc : PCx} {st : AFState} {t : Ty} {v : AVal} :
    ∀ {arms : List (Pat × List Stmt)} {fs : List Flow} {p : Pat} {body : List Stmt},
    aarms fc st t v arms = .ok fs → (p, body) ∈ arms →
    ∃ f ∈ fs, ablock fc (match binderVal t v p with
      | some b => { b := b :: st.b, f := st.f } | none => st) body = .ok f
  | [], _, _, _, _, hm => by cases hm
  | (p', b') :: arms, fs, p, body, h, hm => by
      simp only [aarms, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨f0, hf0, fs', hfs', rfl⟩ := h
      rcases List.mem_cons.mp hm with he | hm
      · cases he; exact ⟨f0, .head _, hf0⟩
      · obtain ⟨f, hf, hb⟩ := aarms_mem hfs' hm; exact ⟨f, .tail _ hf, hb⟩

theorem checkArms_mem {fc : FnCx} {Γ : Env} {scr : Ty} {br : Role} :
    ∀ {arms : List (Pat × List Stmt)} {rs : List (Option Env)} {p : Pat} {body : List Stmt},
    checkArms fc Γ scr br arms = .ok rs → (p, body) ∈ arms →
    ∃ r ∈ rs, ∃ pb, patBinder scr p = .ok pb ∧
      ((pb = none ∧ checkBlock fc Γ body = .ok r) ∨
       ∃ x t' u1 u2, pb = some (x, t') ∧ fresh Γ x = .ok u1 ∧ checkPositionTy Γ s!"case binder {x}" t' = .ok u2 ∧
         (∀ src, br = .borrower src → t'.isIter = false) ∧
         checkBlock fc ((x, ⟨t', br, false⟩) :: Γ) body = .ok r)
  | [], _, _, _, _, hm => by cases hm
  | (p', b') :: arms, rs, p, body, h, hm => by
      simp only [checkArms, except_bind_eq_ok] at h
      obtain ⟨pb, hpb, h⟩ := h
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        split at h
        · rename_i x t'
          simp only [except_bind_eq_ok, except_pure_eq_ok] at h
          obtain ⟨u1, hf, u2, hpt, u3, hbr, _, rfl, r0, hr0, rs', _, rfl⟩ := h
          exact ⟨r0, .head _, _, hpb, .inr ⟨x, t', u1, u2, rfl, hf, hpt, binderRoleOk_ok hbr, hr0⟩⟩
        · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
          obtain ⟨_, rfl, r0, hr0, rs', _, rfl⟩ := h
          exact ⟨r0, .head _, _, hpb, .inl ⟨rfl, hr0⟩⟩
      · have : ∃ rs', checkArms fc Γ scr br arms = .ok rs' ∧ ∀ r ∈ rs', r ∈ rs := by
          split at h
          · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
            obtain ⟨_, _, _, _, _, _, _, rfl, r0, _, rs', hrs', rfl⟩ := h
            exact ⟨rs', hrs', fun r hr => .tail _ hr⟩
          · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
            obtain ⟨_, rfl, r0, _, rs', hrs', rfl⟩ := h
            exact ⟨rs', hrs', fun r hr => .tail _ hr⟩
        obtain ⟨rs', hrs', hsub⟩ := this
        obtain ⟨r, hr, rest⟩ := checkArms_mem hrs' hm
        exact ⟨r, hsub r hr, rest⟩

/-- An abstract binder known to be anything can be forgotten. -/
theorem SInv.drop_top {st : AState} {Γ : Env} {env : List (String × Binding)} {x : String} {t : Ty}
    (h : SInv pg ((x, t, .top) :: st) Γ env) (hx : st.lookup x = none) : SInv pg st Γ env := by
  have L : ∀ {y p}, st.lookup y = some p → ((x, t, AVal.top) :: st).lookup y = some p := by
    intro y p hy
    have : y ≠ x := fun e => by subst e; rw [hx] at hy; cases hy
    rw [lookup_cons_ne this]; exact hy
  refine ⟨h.r, fun y b w hb hw => ?_, fun y vi T a hl hd ha => h.agree y vi T a hl hd (L ha),
    fun y T a ha => h.stPos y T a (L ha), fun y b T T' a hb ht ha => h.tyEq y b T T' a hb ht (L ha),
    fun y hy => ?_⟩
  · have := h.covers y b w hb hw
    unfold AState.get at this ⊢
    by_cases hyx : y = x
    · subst hyx; rw [hx]; exact .top _
    · rw [lookup_cons_ne hyx] at this; exact this
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hy
    exact h.stΓ y (by rw [L hp]; rfl)

/-! ## Havoc points: a handler's entry, a loop's head -/

theorem lookup_havoc_ty {st : AState} {A : List String} {x : String} {t : Ty} {a : AVal}
    (h : (st.havoc A).lookup x = some (t, a)) : ∃ a0, st.lookup x = some (t, a0) := by
  rw [AState.lookup_havoc] at h
  obtain ⟨⟨t0, a0⟩, h0, he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a0, ?_⟩
  by_cases hc : A.contains x = true
  · simp only [hc, ↓reduceIte, Prod.mk.injEq] at he; rw [← he.1]; exact h0
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he; rw [← he.1]; exact h0

/-- **The invariant at a havoc point**: the entry state with `A` havocked, a
`Check` environment at least as dead as the entry's, a frame related to the
entry frame (only `A` changed), whose runtime facts hold. -/
theorem SInv.havocAt {st : AState} {Γ Γd : Env} {A : List String} {env0 env : List (String × Binding)}
    (hs : SInv pg st Γ env0) (hfr : All2 (VRel A) env0 env) (hw : Weaker Γ Γd)
    (hf : EnvFits env) (hnd : ND env)
    (hty : ∀ x b t v, env.lookup x = some b → b.ty = some t → b.val = some v → t.positionOk = true → HasTy t v)
    (hval : ∀ x vi b w, Γd.lookup x = some vi → vi.dead = false → env.lookup x = some b → b.val = some w →
      ValTy env vi.ty w)
    (hplain : ∀ x ∈ A, ∀ vi, Γ.lookup x = some vi → vi.typedB = true)
    (hclo : ∀ x vi b w, Γd.lookup x = some vi → env.lookup x = some b → b.val = some w →
      CloTy pg vi.ty w) :
    SInv pg (st.havoc A) Γd env := by
  have hnames : env.map Prod.fst = env0.map Prod.fst := hfr.vrel_names
  refine ⟨⟨hf, hnd, hty, ?plain, hval, ?posok, ?posList, ?posOwn, ?inEnv, ?clo⟩, covers_havoc hs hfr hf hty hplain, ?agree,
    ?stPos, ?tyEq, ?stΓ⟩
  · intro x vi b hl hr hb
    obtain ⟨vi0, hl0, ht, hro, _⟩ := hw.1 x vi hl
    obtain ⟨b0, hb0, _, hbt, _⟩ := All2.lookup_vrel hfr hb
    simp only at hbt
    rw [ht, hbt]; exact hs.r.plain x vi0 b0 hl0 (by first | exact (VarInfo.typedB_congr hro ht).trans hr | exact (VarInfo.typedB_congr hro ht).symm.trans hr) hb0
  · intro x vi hl
    obtain ⟨vi0, hl0, ht, _⟩ := hw.1 x vi hl
    rw [ht]; exact hs.r.posok x vi0 hl0
  · intro x vi xs hl hxs
    obtain ⟨vi0, hl0, ht, _⟩ := hw.1 x vi hl
    obtain ⟨vl, el, hxl, hel⟩ := hs.r.posList x vi0 xs hl0 (ht ▸ hxs)
    obtain ⟨vl', hl', ht'⟩ := hw.2 xs vl hxl
    exact ⟨vl', el, hl', by rw [ht', hel]⟩
  · exact hs.r.posOwn.back fun y vi' hl => by
      obtain ⟨vi0, hl0, ht, hro, _⟩ := hw.1 y vi' hl; exact ⟨vi0, hl0, ht, hro⟩
  · intro x hx
    obtain ⟨vi, hl⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨vi0, hl0, _⟩ := hw.1 x vi hl
    have := hs.r.inEnv x (by rw [hl0]; rfl)
    exact isSome_iff_mem.mpr (hnames ▸ isSome_iff_mem.mp this)
  · exact hclo
  · intro x vi t a hl hd ha
    obtain ⟨vi0, hl0, ht, _, hdd⟩ := hw.1 x vi hl
    obtain ⟨a0, ha0⟩ := lookup_havoc_ty ha
    rw [ht]; exact hs.agree x vi0 t a0 hl0 (hdd hd) ha0
  · intro x t a ha
    obtain ⟨a0, ha0⟩ := lookup_havoc_ty ha
    exact hs.stPos x t a0 ha0
  · intro x b t t' a hb ht ha
    obtain ⟨a0, ha0⟩ := lookup_havoc_ty ha
    obtain ⟨b0, hb0, _, hbt, _⟩ := All2.lookup_vrel hfr hb
    simp only at hbt
    exact hs.tyEq x b0 t t' a0 hb0 (hbt ▸ ht) ha0
  · intro x hx
    obtain ⟨⟨t, a⟩, ha⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨a0, ha0⟩ := lookup_havoc_ty ha
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (hs.stΓ x (by rw [ha0]; rfl))
    obtain ⟨vi', hl', _⟩ := hw.2 x vi0 hl0
    rw [hl']; rfl

theorem ownersUntouched_ok {Γ : Env} {b : List Stmt} {what : String} {u : Unit}
    (h : ownersUntouched Γ b what = .ok u) :
    ∀ x ∈ ownersTouched b, ∀ vi, Γ.lookup x = some vi → vi.role ≠ .withOwner := by
  intro x hx vi hl hr
  unfold ownersUntouched at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨_, hfor, _⟩ := h
  obtain ⟨r, hb⟩ := forIn_ok (by
      intro a r h
      revert h
      split
      · split
        · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        · simp [pure, Except.pure]; intro h; exact h.symm
      · simp [pure, Except.pure]; intro h; exact h.symm) hfor x hx
  revert hb
  rw [hl]
  simp only
  have : (vi.role == .withOwner) = true := by simp [hr]
  simp [this, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- **Liveness at a handler's entry or a loop's head.** `Γd` already killed
everything the block can kill: the positions of lists whose length it changes,
the names it lends, and (none of) the owners it touches. So a position live in
`Γd` is live wherever the block got to. -/
theorem live_transfer {Γ Γ' : Env} {b : List Stmt} {L1 : List String}
    (hext : Ext (Kof b).pan Γ Γ') (hnd' : NDE Γ')
    (hlent : ∀ y ∈ loanedIn b, ∀ vi0, Γ.lookup y = some vi0 → y ∈ L1)
    (howners : ∀ y ∈ ownersTouched b, ∀ vi0, Γ.lookup y = some vi0 → vi0.role ≠ .withOwner) :
    ∀ y vi, (killPositions (markDead Γ L1) (lengthChangedIn b)).lookup y = some vi → vi.dead = false →
      vi.ty.positionList?.isSome →
      ∃ vi', Γ'.lookup y = some vi' ∧ vi'.dead = false ∧ vi'.ty = vi.ty := by
  intro y vi hl hd hpl
  unfold killPositions at hl
  rw [lookup_markDead, lookup_markDead] at hl
  obtain ⟨vi1, hl1, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨vi0, hl0, rfl⟩ := Option.map_eq_some_iff.mp hl1
  -- `y` was not lent and not killed as a position
  have hnl : ¬ L1.contains y = true := by
    intro hc; simp only [hc, ↓reduceIte] at hd; split at hd <;> cases hd
  simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hd hpl ⊢
  have hnk : ¬ ((lengthChangedIn b).flatMap (positionsOf (markDead Γ L1))).contains y = true := by
    intro hc; simp only [hc, ↓reduceIte] at hd; cases hd
  simp only [hnk, Bool.false_eq_true, ↓reduceIte] at hd hpl ⊢
  obtain ⟨vi', hl', _, ht', _, hdead⟩ := hext.lookup hnd' hl0
  refine ⟨vi', hl', ?_, ht'⟩
  cases hv : vi'.dead
  · rfl
  · exfalso
    rcases hdead hv hd with ⟨xs, hxs, hm⟩ | hm | ⟨hm, hro⟩
    · simp only at hxs
      apply hnk
      simp only [List.contains_iff_mem, List.mem_flatMap]
      refine ⟨xs, hm, ?_⟩
      unfold positionsOf
      simp only [List.mem_filterMap]
      refine ⟨(y, vi0), ?_, by simp only [hxs, beq_self_eq_true, ↓reduceIte]⟩
      have : (markDead Γ L1).lookup y = some vi0 := by
        rw [lookup_markDead, hl0]; simp only [Option.map_some, hnl, Bool.false_eq_true, ↓reduceIte]
      exact List.lookup_mem' this
    · exact hnl (by simpa using hlent y hm vi0 hl0)
    · exact howners y hm vi0 hl0 hro

/-! ## `try` -/

theorem weaker_markDead (Γ : Env) (L : List String) : Weaker Γ (markDead Γ L) := by
  apply weaker_of_jrel
  unfold markDead
  induction Γ with
  | nil => exact .nil
  | cons p Γ ih =>
      obtain ⟨y, vi⟩ := p
      simp only [List.map_cons]
      refine .cons ?_ ih
      split
      · exact ⟨rfl, rfl, rfl, fun h => by cases h⟩
      · exact JRel.refl _

theorem kept_len_eq {β : Type} {l0 l1 l : List (String × β)} (h : l0.length = l1.length) :
    kept l0 l = kept l1 l := by unfold kept; rw [h]

theorem findHandler_spec {p : Panic} : ∀ {hs : List (Catch × String × List Stmt)} {c : Catch}
    {x : String} {b : List Stmt}, findHandler p hs = some (c, x, b) →
    (c, x, b) ∈ hs ∧ catches c p = true
  | [], _, _, _, h => by simp [findHandler] at h
  | hd :: hs, c, x, b, h => by
      unfold findHandler at h
      split at h
      · rename_i hc; cases h; exact ⟨.head _, hc⟩
      · obtain ⟨hm, hc⟩ := findHandler_spec h; exact ⟨.tail _ hm, hc⟩

abbrev handlerTy : Catch → Ty := Catch.binderTy

theorem catchBinderTy_ok {c : Catch} {t : Ty} (h : catchBinderTy c = .ok t) :
    t = c.binderTy ∧ catchBinderOk c = true := by
  cases c with
  | group g =>
      simp only [catchBinderTy] at h
      split at h
      · exact ⟨(Except.ok.inj h).symm, rfl⟩
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
  | typedPayload name fields | observed arm =>
      simp only [catchBinderTy] at h
      split at h
      · rename_i ok
        simp only [Bool.and_eq_true] at ok
        exact ⟨(Except.ok.inj h).symm, ok.1⟩
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
  | payload name => exact ⟨(Except.ok.inj h).symm, rfl⟩
  | others => exact ⟨(Except.ok.inj h).symm, rfl⟩

private theorem checkedView_conc {name : String} {fields : List (String × Ty)} {raw : Val}
    (hpos : (.record name fields : Ty).hasPosition = false) :
    Conc (topOf (.opt (.record name fields)))
      (match checkedPayload (.record name fields) raw with | some v => .some v | none => .none) := by
  cases hv : checkedPayload (.record name fields) raw with
  | none => simp only [topOf]; exact .none _
  | some v =>
      obtain ⟨⟨s, hs⟩, _, hfit⟩ := checkedPayload_some_full hv
      have hconf := conform_spec (.record name fields) raw {} {} rfl
      rw [hs] at hconf
      exact .some (topOf_conc_any (hconf.2.1 hpos) (fitsB_fits hfit))

theorem handlerPayload_conc {c : Catch} {p : Panic}
    (hpos : c.binderTy.hasPosition = false) (_hfit : Fits (handlerPayload c p)) :
    Conc (handlerAV c) (handlerPayload c p) := by
  cases c with
  | typedPayload name fields | observed arm =>
      simp only [handlerAV, Catch.binderTy, handlerPayload]
      exact checkedView_conc (by simpa [Catch.binderTy, Ty.hasPosition] using hpos)
  | group _ | payload _ | others => exact .top _

theorem handlerPayload_clo {pg : Program} {c : Catch} {p : Panic} :
    CloTy pg c.binderTy (handlerPayload c p) := by
  cases c <;> try exact .free rfl
  all_goals
    simp only [Catch.binderTy, handlerPayload]
    split
    · rename_i v hv; exact .some (valFits_cloTy (checkedPayload_some hv).2)
    · exact .none _

theorem ahandlers_mem {fc : PCx} {st : AFState} :
    ∀ {hs : List (Catch × String × List Stmt)} {fs : List Flow} {c : Catch} {x : String} {b : List Stmt},
    ahandlers fc st hs = .ok fs → (c, x, b) ∈ hs →
    ∃ f ∈ fs, ablock fc (.ofB ((x, handlerTy c, handlerAV c) :: st.b)) b = .ok f
  | [], _, _, _, _, _, hm => by cases hm
  | (c', x', b') :: hs, fs, c, x, b, h, hm => by
      simp only [ahandlers, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨f0, hf0, fs', hfs', rfl⟩ := h
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        refine ⟨f0, .head _, ?_⟩
        cases c' <;> exact hf0
      · obtain ⟨f, hf, hb⟩ := ahandlers_mem hfs' hm; exact ⟨f, .tail _ hf, hb⟩

theorem checkHandlers_mem {fc : FnCx} {Γ : Env} :
    ∀ {hs : List (Catch × String × List Stmt)} {rs : List (Option Env)} {c : Catch} {x : String} {b : List Stmt},
    checkHandlers fc Γ hs = .ok rs → (c, x, b) ∈ hs →
    ∃ r ∈ rs, ∃ u, fresh Γ x = .ok u ∧ catchBinderOk c = true ∧ checkBlock fc ((x, ⟨handlerTy c, .readOnly, !c.known⟩) :: Γ) b = .ok r
  | [], _, _, _, _, _, hm => by cases hm
  | (c', x', b') :: hs, rs, c, x, b, h, hm => by
      simp only [checkHandlers, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨u, hf, t, ht, r0, hr0, rs', hrs', rfl⟩ := h
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        obtain ⟨hty, hok⟩ := catchBinderTy_ok ht
        rw [hty] at hr0
        exact ⟨r0, .head _, u, hf, hok, hr0⟩
      · obtain ⟨r, hr, rest⟩ := checkHandlers_mem hrs' hm; exact ⟨r, .tail _ hr, rest⟩


/-! ## `while` -/

/-- A position live in `Γ1` that the block cannot kill stays live in `Γ'`. -/
theorem live_keep {Γ1 Γ' : Env} {b : List Stmt} (hext : Ext (Kof b) Γ1 Γ') (hnd' : NDE Γ') {y : String}
    {vi : VarInfo} (hl : Γ1.lookup y = some vi) (hd : vi.dead = false) (hpl : vi.ty.positionList?.isSome)
    (hlc : ∀ xs, vi.ty.positionList? = some xs → xs ∉ lengthChangedIn b) (hln : y ∉ tryLoanedIn b)
    (how : ¬ (y ∈ ownersTouched b ∧ vi.role = .withOwner)) :
    ∃ vi', Γ'.lookup y = some vi' ∧ vi'.dead = false ∧ vi'.ty = vi.ty := by
  obtain ⟨vi', hl', _, ht', _, hdead⟩ := hext.lookup hnd' hl
  refine ⟨vi', hl', ?_, ht'⟩
  cases hv : vi'.dead
  · rfl
  · exfalso
    rcases hdead hv hd with ⟨xs, hxs, hm⟩ | hm | hm
    · exact hlc xs hxs hm
    · exact hln hm
    · exact how hm

/-- The runtime invariant moves to an environment with the same bindings,
types and roles, whose live positions are live in the first. -/
theorem RInv.transfer {Γa Γb : Env} {env : List (String × Binding)} (h : RInv pg Γa env)
    (hb : ∀ y vi, Γb.lookup y = some vi → ∃ via, Γa.lookup y = some via ∧ via.ty = vi.ty ∧ via.role = vi.role ∧
      (vi.dead = false → vi.ty.positionList?.isSome → via.dead = false))
    (ha : ∀ y via, Γa.lookup y = some via → ∃ vi, Γb.lookup y = some vi ∧ vi.ty = via.ty) : RInv pg Γb env := by
  refine ⟨h.fits, h.nd, h.hasTy, ?_, ?_, ?_, ?_, ?_, ?_, fun x vi b w hl hb' hw => ?_⟩
  rotate_left 6
  · obtain ⟨via, hla, ht, _⟩ := hb x vi hl
    rw [← ht]; exact h.clo x via b w hla hb' hw
  · intro x vi b hl hr hb'
    obtain ⟨via, hla, ht, hro, _⟩ := hb x vi hl
    rw [← ht]; exact h.plain x via b hla (by first | exact (VarInfo.typedB_congr hro ht).trans hr | exact (VarInfo.typedB_congr hro ht).symm.trans hr) hb'
  · intro x vi b w hl hd hb' hw
    obtain ⟨via, hla, ht, _, hdd⟩ := hb x vi hl
    by_cases hpl : vi.ty.positionList?.isSome = true
    · rw [← ht]; exact h.valty x via b w hla (hdd hd hpl) hb' hw
    · have hok := h.posok x via hla
      rw [ht] at hok
      refine .free ?_
      unfold Ty.positionOk at hok
      split at hok
      · rename_i heq; exact absurd (by rw [heq]; rfl) hpl
      · rename_i heq; exact absurd (by rw [heq]; rfl) hpl
      · simpa using hok
  · intro x vi hl
    obtain ⟨via, hla, ht, _⟩ := hb x vi hl
    rw [← ht]; exact h.posok x via hla
  · intro x vi xs hl hxs
    obtain ⟨via, hla, ht, _⟩ := hb x vi hl
    obtain ⟨vl, el, hxl, hel⟩ := h.posList x via xs hla (ht ▸ hxs)
    obtain ⟨vl', hl', ht'⟩ := ha xs vl hxl
    exact ⟨vl', el, hl', by rw [ht', hel]⟩
  · exact h.posOwn.back fun y vi' hl => by
      obtain ⟨via, hla, ht, hro, _⟩ := hb y vi' hl; exact ⟨via, hla, ht.symm, hro.symm⟩
  · intro x hx
    obtain ⟨vi, hl⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨via, hla, _⟩ := hb x vi hl
    exact h.inEnv x (by rw [hla]; rfl)

theorem post_mono {α : Type} {Q Q' : α → St → Prop} {E E' : Signal → St → Prop} {p : Except Signal α × St}
    (hq : ∀ a s, Q a s → Q' a s) (he : ∀ e s, E e s → E' e s) (h : Post Q E p) : Post Q' E' p := by
  obtain ⟨r, s⟩ := p
  cases r
  · exact he _ _ h
  · exact hq _ _ h

/-- The invariant for a state shaped like one that had it: covering the new
frame, whose runtime facts hold and whose declared types are the old frame's. -/
theorem SInv.of_shape {hd x : AState} {Γ : Env} {envA envB : List (String × Binding)} {A : List String}
    (h : SInv pg hd Γ envA) (hs : AState.shape x = AState.shape hd) (hc : Covers x envB) (hr : RInv pg Γ envB)
    (hrel : All2 (VRel A) envA envB) : SInv pg x Γ envB := by
  have L : ∀ {y t a}, x.lookup y = some (t, a) → ∃ a0, hd.lookup y = some (t, a0) :=
    fun ha => AState.lookup_shape hs ha
  refine ⟨hr, hc, fun y vi t a hl hd' ha => ?_, fun y t a ha => ?_, fun y b t t' a hb ht ha => ?_, fun y hy => ?_⟩
  · obtain ⟨a0, h0⟩ := L ha; exact h.agree y vi t a0 hl hd' h0
  · obtain ⟨a0, h0⟩ := L ha; exact h.stPos y t a0 h0
  · obtain ⟨a0, h0⟩ := L ha
    obtain ⟨b0, hb0, _, hbt, _⟩ := All2.lookup_vrel hrel hb
    simp only at hbt
    exact h.tyEq y b0 t t' a0 hb0 (hbt ▸ ht) h0
  · obtain ⟨⟨t, a⟩, ha⟩ := Option.isSome_iff_exists.mp hy
    obtain ⟨a0, h0⟩ := L ha
    exact h.stΓ y (by rw [h0]; rfl)

/-- A fold of joins keeps a property one of its states has. -/
theorem fold_joinOpt_P {S : List (String × Ty)} {P : AState → Prop}
    (hP : ∀ a b, AState.shape a = S → AState.shape b = S → (P a → P (a.join b)) ∧ (P b → P (a.join b))) :
    ∀ (xs : List AState) (acc : Option AState), (∀ y, acc = some y → AState.shape y = S) →
      (∀ y ∈ xs, AState.shape y = S) → ((∃ y, acc = some y ∧ P y) ∨ ∃ y ∈ xs, P y) →
      ∃ y, xs.foldl (fun acc s => joinOpt acc (some s)) acc = some y ∧ P y
  | [], acc, _, _, h => by
      rcases h with h | ⟨_, hy, _⟩
      · exact h
      · cases hy
  | z :: xs, acc, ha, hxs, h => by
      refine fold_joinOpt_P hP xs _ (joinOpt_shape' ha fun y e => by cases e; exact hxs z (.head _))
        (fun y hy => hxs y (.tail _ hy)) ?_
      rcases h with ⟨y, rfl, hy⟩ | ⟨y, hy, hPy⟩
      · exact .inl ⟨_, rfl, (hP y z (ha y rfl) (hxs z (.head _))).1 hy⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · cases acc with
          | none => exact .inl ⟨y, rfl, hPy⟩
          | some a => exact .inl ⟨_, rfl, (hP a y (ha a rfl) (hxs y (.head _))).2 hPy⟩
        · exact .inr ⟨y, hy, hPy⟩

section invs
variable {cx : Ctx} {m : Nat}

/-- The facts of conditions (a `require`, a loop's invariants) hold where each evaluated to
`true` (finding #701). -/
theorem reqFacts_sound {cx : Ctx} {fc : PCx} {st : AState} {env : List (String × Binding)} (hcov : Covers st env)
    (hP : fc.prog = cx.prog) :
    ∀ cs : List Expr, (∀ c ∈ cs, Evals cx env c (.bool true)) → RelDom.FHolds cx.prog (reqFacts fc st cs) env
  | [], _ => RelDom.fholds_nil
  | c :: cs, h => by
      obtain ⟨m, s1, s2, he, hr⟩ := h c (.head _)
      have h1 : RelDom.FHolds cx.prog (condFactsC fc st c true) env := he ▸ RelDom.condFactsC_sound (he ▸ hcov) hr hP
      exact RelDom.fholds_append h1 (reqFacts_sound hcov hP cs (fun c' hc => h c' (.tail _ hc)))

/-- **Obligation 4 from the facts (finding #774).** A condition `provenF` proves never
evaluates to `false` in a frame the state covers and the facts hold of. -/
theorem provenF1_sound (ho : OracleFits cx) {fc : PCx} {fs : RelDom.Facts} {st : AState}
    {env : List (String × Binding)} {c : Expr} (hc : Covers st env) (hfit : EnvFits env)
    (hF : RelDom.FHolds cx.prog fs env) (hP : fc.prog = cx.prog) (hp : provenF1 fc fs st c = true) :
    ¬ Evals cx env c (.bool false) := by
  intro he
  unfold provenF1 at hp
  rcases Bool.or_eq_true_iff.mp hp with h | h
  · exact proven_sound ho hc hfit h he
  · obtain ⟨n, s1, s2, hs1, hrun⟩ := he
    subst hs1
    obtain ⟨ρ, hρ, hbx⟩ := RelDom.exists_agree (pg := cx.prog) hc
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨_, h | h⟩ := h
    · have hcf := RelDom.condFactsC_sound (fc := fc) hc hrun hP
      have hinf := RelDom.infeasibleWith_sound (hF ρ hρ) (hcf ρ hρ) hbx
      rw [hinf] at h
      exact Bool.false_ne_true h
    · unfold eqSplit at h
      split at h
      · rename_i l r
        simp only [Bool.and_eq_true] at h
        rw [hP] at h
        obtain ⟨_, _, va, vb, _, _, hA, hB, hne, hk⟩ := RelDom.eval_eqF hrun
        by_cases hlt : ∀ x y, RelDom.numOf va = some x → RelDom.numOf vb = some y → x - y ≤ -1
        · have hf := RelDom.fholds_of_factOK (RelDom.diffFact_fwd (k := -1) hc hA hB hlt)
          have := RelDom.infeasible_sound (RelDom.fholds_append hF hf ρ hρ) hbx
          rw [this] at h; exact Bool.false_ne_true h.1
        · have hgt : ∀ x y, RelDom.numOf va = some x → RelDom.numOf vb = some y → y - x ≤ -1 := by
            intro x y hx hy
            have hxy : x ≠ y := RelDom.num_ne hx hy hne hk
            by_cases hc' : y - x ≤ -1
            · exact hc'
            exfalso
            apply hlt
            intro x' y' hx' hy'
            rw [hx] at hx'; rw [hy] at hy'; cases hx'; cases hy'
            omega
          have hf := RelDom.fholds_of_factOK (RelDom.diffFact_swap (k := -1) hc hA hB hgt)
          have := RelDom.infeasible_sound (RelDom.fholds_append hF hf ρ hρ) hbx
          rw [this] at h; exact Bool.false_ne_true h.2
      · exact Bool.false_ne_true h

/-- **Obligation 4 from the facts, operand by operand (finding #995).** `a and b` is `false`
only when an operand is, `a or b` only when both are (R-09-SHORT-1), so a conjunction whose
operands `provenF` proves, or a disjunction one of whose operands it proves, never evaluates
to `false`. -/
theorem provenF_cases {fc : PCx} {fs : RelDom.Facts} {st : AState} {c : Expr}
    (h : provenF fc fs st c = true) : provenF1 fc fs st c = true ∨
      (∃ a b, c = .prim .and [a, b] ∧ provenF fc fs st a = true ∧ provenF fc fs st b = true) ∨
      (∃ a b, c = .prim .or [a, b] ∧ (provenF fc fs st a = true ∨ provenF fc fs st b = true)) := by
  rw [provenF.eq_def] at h
  split at h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · simp only [Bool.and_eq_true] at h
      exact .inr (.inl ⟨_, _, rfl, h.1, h.2⟩)
    · exact .inl h
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inr ⟨_, _, rfl, .inl h⟩)
    · exact .inr (.inr ⟨_, _, rfl, .inr h⟩)
  · exact .inl h

theorem provenF_sound' (ho : OracleFits cx) {fc : PCx} {fs : RelDom.Facts} {st : AState}
    {env : List (String × Binding)} (hc : Covers st env) (hfit : EnvFits env)
    (hF : RelDom.FHolds cx.prog fs env) (hP : fc.prog = cx.prog) :
    ∀ (n : Nat) (c : Expr), sizeOf c < n → provenF fc fs st c = true → ¬ Evals cx env c (.bool false)
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, hs, hp => by
    intro he
    rcases provenF_cases hp with h | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, rfl, h⟩
    · exact provenF1_sound ho hc hfit hF hP h he
    · rcases he.and with ⟨he, -⟩ | ⟨-, he⟩
      · exact provenF_sound' ho hc hfit hF hP n a (by simp at hs ⊢; omega) ha he
      · exact provenF_sound' ho hc hfit hF hP n b (by simp at hs ⊢; omega) hb he
    · rcases he.or with ⟨-, h'⟩ | ⟨ha, hb⟩
      · cases h'
      rcases h with h | h
      · exact provenF_sound' ho hc hfit hF hP n a (by simp at hs ⊢; omega) h ha
      · exact provenF_sound' ho hc hfit hF hP n b (by simp at hs ⊢; omega) h hb

theorem provenF_sound (ho : OracleFits cx) {fc : PCx} {fs : RelDom.Facts} {st : AState}
    {env : List (String × Binding)} {c : Expr} (hc : Covers st env) (hfit : EnvFits env)
    (hF : RelDom.FHolds cx.prog fs env) (hP : fc.prog = cx.prog) (hp : provenF fc fs st c = true) :
    ¬ Evals cx env c (.bool false) :=
  provenF_sound' ho hc hfit hF hP _ c (Nat.lt_succ_self _) hp

theorem provenFP_sound' (ho : OracleFits cx) {fc : PCx} {fs : RelDom.Facts} {st : AState}
    {env : List (String × Binding)} (hc : Covers st env) (hfit : EnvFits env)
    (hF : RelDom.FHolds cx.prog fs env) (hP : fc.prog = cx.prog) :
    ∀ (n : Nat) (c : Expr), sizeOf c < n → provenFP fc fs st c = true → ¬ Evals cx env c (.bool false)
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, hs, hp => by
    intro he
    rw [provenFP.eq_def] at hp
    split at hp
    · rename_i a b
      rcases Bool.or_eq_true_iff.mp hp with h | h
      · simp only [Bool.and_eq_true] at h
        rcases he.and with ⟨he, -⟩ | ⟨-, he⟩
        · exact provenFP_sound' ho hc hfit hF hP n a (by simp at hs ⊢; omega) h.1 he
        · exact provenFP_sound' ho hc hfit hF hP n b (by simp at hs ⊢; omega) h.2 he
      · exact provenF1_sound ho hc hfit hF hP h he
    · rename_i a b
      simp only [Bool.or_eq_true] at hp
      rcases hp with (h | h) | h
      · exact provenF1_sound ho hc hfit hF hP h he
      · rcases he.or with ⟨-, h'⟩ | ⟨ha, hb⟩
        · cases h'
        · exact provenFP_sound' ho hc hfit hF hP n a (by simp at hs ⊢; omega) h ha
      · rcases he.or with ⟨-, h'⟩ | ⟨ha, hb⟩
        · cases h'
        · exact provenFP_sound' ho hc hfit hF hP n b (by simp at hs ⊢; omega) h hb
    · rename_i f args
      rcases Bool.or_eq_true_iff.mp hp with h | h
      · exact provenF1_sound ho hc hfit hF hP h he
      · exact provenF_sound ho hc hfit hF hP h (expandC1_evals hP he)
    · exact provenF1_sound ho hc hfit hF hP hp he

theorem provenFP_sound (ho : OracleFits cx) {fc : PCx} {fs : RelDom.Facts} {st : AState}
    {env : List (String × Binding)} {c : Expr} (hc : Covers st env) (hfit : EnvFits env)
    (hF : RelDom.FHolds cx.prog fs env) (hP : fc.prog = cx.prog) (hp : provenFP fc fs st c = true) :
    ¬ Evals cx env c (.bool false) :=
  provenFP_sound' ho hc hfit hF hP _ c (Nat.lt_succ_self _) hp

theorem provenFm_sound' (ho : OracleFits cx) {fc : PCx} {mk : Expr → RelDom.Facts} {st : AState}
    {env : List (String × Binding)} (hc : Covers st env) (hfit : EnvFits env)
    (hF : ∀ c, RelDom.FHolds cx.prog (mk c) env) (hP : fc.prog = cx.prog) :
    ∀ (n : Nat) (c : Expr), sizeOf c < n → provenFm fc mk st c = true → ¬ Evals cx env c (.bool false)
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, hs, hp => by
    intro he
    rw [provenFm.eq_def] at hp
    split at hp
    · rename_i a b
      rcases Bool.or_eq_true_iff.mp hp with h | h
      · simp only [Bool.and_eq_true] at h
        rcases he.and with ⟨he, -⟩ | ⟨-, he⟩
        · exact provenFm_sound' ho hc hfit hF hP n a (by simp at hs ⊢; omega) h.1 he
        · exact provenFm_sound' ho hc hfit hF hP n b (by simp at hs ⊢; omega) h.2 he
      · exact provenF1_sound ho hc hfit (hF _) hP h he
    · rename_i a b
      simp only [Bool.or_eq_true] at hp
      rcases hp with (h | h) | h
      · exact provenF1_sound ho hc hfit (hF _) hP h he
      · rcases he.or with ⟨-, h'⟩ | ⟨ha, hb⟩
        · cases h'
        · exact provenFm_sound' ho hc hfit hF hP n a (by simp at hs ⊢; omega) h ha
      · rcases he.or with ⟨-, h'⟩ | ⟨ha, hb⟩
        · cases h'
        · exact provenFm_sound' ho hc hfit hF hP n b (by simp at hs ⊢; omega) h hb
    · exact provenF1_sound ho hc hfit (hF _) hP hp he

theorem provenFm_sound (ho : OracleFits cx) {fc : PCx} {mk : Expr → RelDom.Facts} {st : AState}
    {env : List (String × Binding)} {c : Expr} (hc : Covers st env) (hfit : EnvFits env)
    (hF : ∀ c, RelDom.FHolds cx.prog (mk c) env) (hP : fc.prog = cx.prog) (hp : provenFm fc mk st c = true) :
    ¬ Evals cx env c (.bool false) :=
  provenFm_sound' ho hc hfit hF hP _ c (Nat.lt_succ_self _) hp

theorem provenFPm_sound' (ho : OracleFits cx) {fc : PCx} {mk : Expr → RelDom.Facts} {st : AState}
    {env : List (String × Binding)} (hc : Covers st env) (hfit : EnvFits env)
    (hF : ∀ c, RelDom.FHolds cx.prog (mk c) env) (hP : fc.prog = cx.prog) :
    ∀ (n : Nat) (c : Expr), sizeOf c < n → provenFPm fc mk st c = true → ¬ Evals cx env c (.bool false)
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, hs, hp => by
    intro he
    rw [provenFPm.eq_def] at hp
    split at hp
    · rename_i a b
      rcases Bool.or_eq_true_iff.mp hp with h | h
      · simp only [Bool.and_eq_true] at h
        rcases he.and with ⟨he, -⟩ | ⟨-, he⟩
        · exact provenFPm_sound' ho hc hfit hF hP n a (by simp at hs ⊢; omega) h.1 he
        · exact provenFPm_sound' ho hc hfit hF hP n b (by simp at hs ⊢; omega) h.2 he
      · exact provenF1_sound ho hc hfit (hF _) hP h he
    · rename_i a b
      simp only [Bool.or_eq_true] at hp
      rcases hp with (h | h) | h
      · exact provenF1_sound ho hc hfit (hF _) hP h he
      · rcases he.or with ⟨-, h'⟩ | ⟨ha, hb⟩
        · cases h'
        · exact provenFPm_sound' ho hc hfit hF hP n a (by simp at hs ⊢; omega) h ha
      · rcases he.or with ⟨-, h'⟩ | ⟨ha, hb⟩
        · cases h'
        · exact provenFPm_sound' ho hc hfit hF hP n b (by simp at hs ⊢; omega) h hb
    · rename_i f args
      rcases Bool.or_eq_true_iff.mp hp with h | h
      · exact provenF1_sound ho hc hfit (hF _) hP h he
      · exact provenFm_sound ho hc hfit hF hP h (expandC1_evals hP he)
    · exact provenF1_sound ho hc hfit (hF _) hP hp he

theorem provenFPm_sound (ho : OracleFits cx) {fc : PCx} {mk : Expr → RelDom.Facts} {st : AState}
    {env : List (String × Binding)} {c : Expr} (hc : Covers st env) (hfit : EnvFits env)
    (hF : ∀ c, RelDom.FHolds cx.prog (mk c) env) (hP : fc.prog = cx.prog) (hp : provenFPm fc mk st c = true) :
    ¬ Evals cx env c (.bool false) :=
  provenFPm_sound' ho hc hfit hF hP _ c (Nat.lt_succ_self _) hp

/-- **The invariants at a loop head.** Evaluating them raises no logic panic
(none evaluates to `false` in the frame), leaves the frame alone,
and when they all hold the state `acheckAll` gives covers the frame, each having evaluated to `true` there. -/
theorem invs_ok (ho : OracleFits cx) (ihE : ExprOK cx m) {fcP : PCx} {fcC : FnCx} {Γd : Env}
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) :
    ∀ (invs : List Expr) (sti : AState) (s : St) (o : Option AState), SInv cx.prog sti Γd s.env →
      (∀ inv ∈ invs, ¬ Evals cx s.env inv (.bool false)) →
      (∀ inv ∈ invs, check fcC Γd false inv .boolean = .ok ()) → acheckAll fcP sti invs = .ok o →
      Post (fun _ s' => s'.env = s.env ∧ (∀ inv ∈ invs, Evals cx s.env inv (.bool true)) ∧
          ∃ head, o = some head ∧ SInv cx.prog head Γd s.env)
        (fun e s' => s'.env = s.env ∧ NoLogic e)
        ((ExceptT.run (forIn invs PUnit.unit fun inv _ => do
            match ← evalExpr cx m inv with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck "invariant is not Boolean"; pure (ForInStep.yield PUnit.unit))).run s)
  | [], sti, s, o, hs, _, _, ha => by
      simp only [acheckAll, except_pure_eq_ok] at ha; subst ha
      exact ⟨rfl, (fun _ h => nomatch h), sti, rfl, hs⟩
  | inv :: rest, sti, s, o, hs, hpr, hck, ha => by
      simp only [acheckAll, except_bind_eq_ok] at ha
      obtain ⟨a, hae, ha⟩ := ha
      rw [List.forIn_cons, bind_assoc]
      have hE := ihE (fcP.withF []) fcC sti Γd s inv a .boolean false hP hC hs.einv RelDom.fholds_nil hae (.inr (hck inv (.head _)))
      refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
      rotate_left
      · rw [h1] at hE; exact ⟨hE.1, hE.2⟩
      have hrun := h1
      rw [h1] at hE
      obtain ⟨e1, _, _, _⟩ := hE
      split
      · -- the invariant held: assume it
        rw [pure_bind]
        have hev : Evals cx s.env inv (.bool true) := ⟨m, s, s1, rfl, hrun⟩
        obtain ⟨st', hrf, hcov⟩ := refineX_sound ho hP _ inv true sti s.env (Nat.lt_succ_self _) hs.covers
          hs.r.fits hev
        rw [hrf] at ha
        have hsh := refine_shape _ _ true sti st' (Nat.lt_succ_self _) hrf
        have hs' : SInv cx.prog st' Γd s1.env := e1 ▸ hs.reshape' hsh hcov
        have := invs_ok ho ihE hP hC rest st' s1 o hs' (fun i hi => e1 ▸ hpr i (.tail _ hi))
          (fun i hi => hck i (.tail _ hi)) ha
        exact post_mono (fun _ _ ⟨he, hall, head, hh, hsh'⟩ => ⟨he.trans e1, fun i hi => by
            rcases List.mem_cons.mp hi with rfl | hi
            · exact hev
            · exact e1 ▸ hall i hi, head, hh, e1 ▸ hsh'⟩)
          (fun _ _ ⟨he, hn⟩ => ⟨he.trans e1, hn⟩) this
      · -- it failed: impossible, it was proven
        exact absurd ⟨m, s, s1, rfl, hrun⟩ (hpr inv (.head _))
      · exact ⟨e1, trivial⟩

end invs

section cond
variable {cx : Ctx} {n : Nat}

theorem stmt_cond {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {c : Expr} {t f : List Stmt}
    {fl : Flow} {r : Option Env} (ho : OracleFits cx) (ihE : ExprOK cx n) (ihB : BlockOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn)
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.cond c t f) = .ok fl) (hc : checkStmt fcC Γ (.cond c t f) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.cond c t f] fl r ((ExceptT.run (execStmt cx (n + 1) (.cond c t f))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨_, hcc, rt, hrt, rf, hrf, hj⟩ := hc
  obtain ⟨a, ft, ff, hac, ht1, ht2, hf1, hf2, rfl⟩ := astmt_cond_inv ha
  have hokt := branch_flowOK ht1 ht2
  have hokf := branch_flowOK hf1 hf2
  have hKt : KSub t (Kof [.cond c t f]) := KSub.of_flat (fun _ h => flat_cond_t h) (KSub.self _)
  have hKf : KSub f (Kof [.cond c t f]) := KSub.of_flat (fun _ h => flat_cond_f h) (KSub.self _)
  -- `Check`'s branch environments, restricted
  have rvt : ∀ g, rt = some g → All2 (RV (Kof t)) Γ (restrict Γ g) := fun g hg =>
    ext_restrict (checkBlock_ext (KSub.self t) hnd (hg ▸ hrt)).1
  have rvf : ∀ g, rf = some g → All2 (RV (Kof f)) Γ (restrict Γ g) := fun g hg =>
    ext_restrict (checkBlock_ext (KSub.self f) hnd (hg ▸ hrf)).1
  have : execStmt cx (n + 1) (.cond c t f) = (do
      match ← evalExpr cx n c with
      | .bool true => withScope (execBlock cx n t)
      | .bool false => withScope (execBlock cx n f)
      | _ => stuck "if condition is not Boolean") := by rw [execStmt]; rfl
  rw [this]
  have hE := ihE (fcP.withF st.f) fcC st.b Γ s c a .boolean false hP hC hs.einv hfh hac (.inr hcc)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd
  have hrun := h1
  rw [h1] at hE
  obtain ⟨e1, _, _, _⟩ := hE
  have hext_all : ∀ Γj, r = some Γj → Ext (Kof [.cond c t f]) Γ Γj ∧ NDE Γj := fun Γj hr =>
    check_ext (KSub.self _) hnd (hr ▸ hc0)
  have rvt' : ∀ g, rt.map (restrict Γ) = some g → All2 (RV (Kof t)) Γ g := fun g hg => by
    obtain ⟨g0, h0, rfl⟩ := Option.map_eq_some_iff.mp hg; exact rvt g0 h0
  have rvf' : ∀ g, rf.map (restrict Γ) = some g → All2 (RV (Kof f)) Γ g := fun g hg => by
    obtain ⟨g0, h0, rfl⟩ := Option.map_eq_some_iff.mp hg; exact rvf g0 h0
  have outer_shape : ∀ {fb} {x : AFState}, FlowOK st.b fb → fb.fall = some x →
      AState.shape (kept st.b x.b) = AState.shape st.b :=
    fun hok hx => (hok.1 _ hx).outer
  split
  · -- the condition held
    have hev : Evals cx s.env c (.bool true) := ⟨n, s, s1, rfl, hrun⟩
    obtain ⟨st', hrf, hcov⟩ := refineX_sound ho hP _ c true st.b s.env (Nat.lt_succ_self _) hs.covers hs.r.fits
      hev
    have hsh := refine_shape _ _ true st.b st' (Nat.lt_succ_self _) hrf
    have hs' : SInv cx.prog st' Γ s1.env := e1 ▸ hs.reshape' hsh hcov
    have hF : RelDom.FHolds cx.prog (st.f ++ condFactsC fcP st.b c true) s1.env := e1 ▸
      RelDom.fholds_append hfh (RelDom.condFactsC_sound hs.covers hrun hP)
    have hB := ihB fcP fcC { b := st', f := st.f ++ condFactsC fcP st.b c true } Γ s1 t ft rt hP hC hfn hs' hF hnd
      (ht1 st' (RelDom.refineF_of hrf (e1 ▸ hcov) hF)) hrt
    rw [withScope_run]
    generalize (ExceptT.run (execBlock cx n t)).run s1 = p at hB ⊢
    obtain ⟨q, s2⟩ := p
    show SPost cx.prog _ _ _ _ _ _ _ (q, { s2 with env := kept s1.env s2.env })
    rw [e1]
    refine cond_side (st := st) (st' := { b := st', f := st.f ++ condFactsC fcP st.b c true })
      (fl := Flow.condJoin st.b ft ff) hs e1 hsh hB hKt hext_all ?_ ?_ (fun x hx => by
        obtain ⟨x', hm, h1, h2⟩ := kept_mem_outerK (st := st.b) hx
        exact ⟨x', List.mem_append_left _ hm, h1, h2⟩)
      (fun x hx => by
        obtain ⟨x', hm, h1, h2⟩ := kept_mem_outerK (st := st.b) hx
        exact ⟨x', List.mem_append_left _ hm, h1, h2⟩)
    · intro x hx
      have hsx := outer_shape hokt hx
      have hxf : (ft.outerK st.b).fall = some (x.outerIn st.b) := by simp only [Flow.outerK, hx, Option.map_some]
      rw [show (Flow.condJoin st.b ft ff).fall = joinFall (ft.outerK st.b).fall (ff.outerK st.b).fall from rfl, hxf]
      cases hz : ff.fall with
      | none =>
          have hzf : (ff.outerK st.b).fall = none := by simp only [Flow.outerK, hz, Option.map_none]
          rw [hzf]
          exact ⟨x.outerIn st.b, rfl, fun _ h => h, fun _ _ h => h, hsx⟩
      | some z =>
          have hsz := outer_shape hokf hz
          have hzf : (ff.outerK st.b).fall = some (z.outerIn st.b) := by simp only [Flow.outerK, hz, Option.map_some]
          rw [hzf]
          refine ⟨{ b := AState.join (kept st.b x.b) (kept st.b z.b), f := RelDom.factsJoin (x.outerIn st.b).f (z.outerIn st.b).f },
              rfl, fun _ h => RelDom.fholds_factsJoin_left h,
            fun _ _ h => h.join_left (hsx.trans hsz.symm), ?_⟩
          show AState.shape (AState.join _ _) = _
          rw [AState.shape_join (hsx.trans hsz.symm)]; exact hsx
    · intro g hg
      subst hg
      exact join_left_weaker (by simpa using hj) (rvt g rfl) rvf'
  · -- the condition failed
    have hev : Evals cx s.env c (.bool false) := ⟨n, s, s1, rfl, hrun⟩
    obtain ⟨st', hrf', hcov⟩ := refineX_sound ho hP _ c false st.b s.env (Nat.lt_succ_self _) hs.covers hs.r.fits
      hev
    have hsh := refine_shape _ _ false st.b st' (Nat.lt_succ_self _) hrf'
    have hs' : SInv cx.prog st' Γ s1.env := e1 ▸ hs.reshape' hsh hcov
    have hF : RelDom.FHolds cx.prog (st.f ++ condFactsC fcP st.b c false) s1.env := e1 ▸
      RelDom.fholds_append hfh (RelDom.condFactsC_sound hs.covers hrun hP)
    have hB := ihB fcP fcC { b := st', f := st.f ++ condFactsC fcP st.b c false } Γ s1 f ff rf hP hC hfn hs' hF hnd
      (hf1 st' (RelDom.refineF_of hrf' (e1 ▸ hcov) hF)) hrf
    rw [withScope_run]
    generalize (ExceptT.run (execBlock cx n f)).run s1 = p at hB ⊢
    obtain ⟨q, s2⟩ := p
    show SPost cx.prog _ _ _ _ _ _ _ (q, { s2 with env := kept s1.env s2.env })
    rw [e1]
    refine cond_side (st := st) (st' := { b := st', f := st.f ++ condFactsC fcP st.b c false })
      (fl := Flow.condJoin st.b ft ff) hs e1 hsh hB hKf hext_all ?_ ?_ (fun x hx => by
        obtain ⟨x', hm, h1, h2⟩ := kept_mem_outerK (st := st.b) hx
        exact ⟨x', List.mem_append_right _ hm, h1, h2⟩)
      (fun x hx => by
        obtain ⟨x', hm, h1, h2⟩ := kept_mem_outerK (st := st.b) hx
        exact ⟨x', List.mem_append_right _ hm, h1, h2⟩)
    · intro x hx
      have hsx := outer_shape hokf hx
      have hxf : (ff.outerK st.b).fall = some (x.outerIn st.b) := by simp only [Flow.outerK, hx, Option.map_some]
      rw [show (Flow.condJoin st.b ft ff).fall = joinFall (ft.outerK st.b).fall (ff.outerK st.b).fall from rfl, hxf]
      cases hz : ft.fall with
      | none =>
          have hzf : (ft.outerK st.b).fall = none := by simp only [Flow.outerK, hz, Option.map_none]
          rw [hzf]
          exact ⟨x.outerIn st.b, rfl, fun _ h => h, fun _ _ h => h, hsx⟩
      | some z =>
          have hsz := outer_shape hokt hz
          have hzf : (ft.outerK st.b).fall = some (z.outerIn st.b) := by simp only [Flow.outerK, hz, Option.map_some]
          rw [hzf]
          refine ⟨{ b := AState.join (kept st.b z.b) (kept st.b x.b), f := RelDom.factsJoin (z.outerIn st.b).f (x.outerIn st.b).f },
              rfl, fun _ h => RelDom.fholds_factsJoin_right h,
            fun _ _ h => h.join_right (hsz.trans hsx.symm), ?_⟩
          show AState.shape (AState.join _ _) = _
          rw [AState.shape_join (hsz.trans hsx.symm)]; exact hsz
    · intro g hg
      subst hg
      exact join_right_weaker (by simpa using hj) rvt' (rvf g rfl)
  · exact spost_quiet (e := .stuck _) trivial e1 hs.r hnd

/-- Every alternative of a split return the analysis does not drop proves the `ensure`s from
its state and the facts the condition narrows (`retAlts`). -/
theorem retAlts_inv {fc : PCx} {fs : RelDom.Facts} {t : Ty} {b : Bool} :
    ∀ {alts : List AState}, retAlts fc fs t b alts = .ok () → ∀ s' ∈ alts,
      (fc.rel && RelDom.infeasible fs (RelDom.boxOf s')) = false →
      ∃ a', bindTo "return" t (.bool b) = .ok a' ∧ proveEnsures fc fs none s' (some a') = .ok ()
  | [], _, s', hm, _ => absurd hm (List.not_mem_nil)
  | s0 :: rest, h, s', hm, hinf => by
      unfold retAlts at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hinf] at h
        simp only [except_bind_eq_ok] at h
        obtain ⟨a', hb, u3, hp, _⟩ := h
        exact ⟨a', hb, by rw [hp]⟩
      · cases hc : (fc.rel && RelDom.infeasible fs (RelDom.boxOf s0))
        · rw [hc] at h
          simp only [except_bind_eq_ok] at h
          obtain ⟨a', hb, u3, hp, h2⟩ := h
          exact retAlts_inv h2 s' hm' hinf
        · rw [hc] at h
          exact retAlts_inv h s' hm' hinf

theorem conform_boolean_inv {v v' : Val} {s0 s1 : St}
    (h : (ExceptT.run (conform .boolean v)).run s0 = (.ok v', s1)) : ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | _ =>
    simp only [conform, stuck, throw, throwThe, MonadExceptOf.throw] at h
    all_goals (exfalso; have h2 := congrArg Prod.fst h; exact absurd h2 (by intro hh; cases hh))

theorem stmt_ret {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {e : Expr} {fl : Flow}
    {r : Option Env} (ho : OracleFits cx) (ihE : ExprOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog)
    (hfn : fcC.fn = fcP.fn) (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.ret e) = .ok fl)
    (hc : checkStmt fcC Γ (.ret e) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.ret e] fl r ((ExceptT.run (execStmt cx (n + 1) (.ret e))).run s) := by
  unfold checkStmt at hc
  split at hc
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at hc
  rename_i t ht
  simp only [except_bind_eq_ok] at hc
  obtain ⟨_, _, _, hce, _⟩ := hc
  rw [hfn] at ht
  have : execStmt cx (n + 1) (.ret e) = (do throw (.ret (← evalExpr cx n e))) := by rw [execStmt]
  by_cases hsp : retSplit t e = true
  · -- `return e` of a computed Boolean: the two sides of `if e return TRUE ... return FALSE`
    have htb : t = .boolean := by
      unfold retSplit at hsp
      split at hsp <;> (try split at hsp) <;> simp_all
    unfold astmt at ha
    simp only [except_bind_eq_ok, ht, hsp, ↓reduceIte] at ha
    obtain ⟨a, hae, u1, hb1, u2, hb2, _⟩ := ha
    have hbr : ∀ b, retAlts fcP (st.f ++ condFactsC fcP st.b e b) t b (refineAlts fcP.prog st.b e b) = .ok () := fun b => by
      cases b
      · unfold retBranch at hb2; rw [hb2]
      · unfold retBranch at hb1; rw [hb1]
    rw [this]
    have hE := ihE (fcP.withF st.f) fcC st.b Γ s e a t false hP hC hs.einv hfh hae (.inr hce)
    refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
    · have hrun1 := h1
      rw [h1] at hE
      obtain ⟨e1, hcv, hfv, _, hcl⟩ := hE
      by_cases hvb : ∃ b, v = .bool b
      · obtain ⟨b, rfl⟩ := hvb
        have hev : Evals cx s.env e (.bool b) := ⟨n, s, s1, rfl, hrun1⟩
        obtain ⟨st', hmem, hcov⟩ := refineAlts_sound ho hP _ e b st.b s.env (Nat.lt_succ_self _) hs.covers hs.r.fits hev
        have hsh := refineAlts_shape _ e b st.b (Nat.lt_succ_self _) st' hmem
        have hs' : SInv cx.prog st' Γ s1.env := e1 ▸ hs.reshape' hsh hcov
        have hF : RelDom.FHolds cx.prog (st.f ++ condFactsC fcP st.b e b) s1.env := e1 ▸
          RelDom.fholds_append hfh (RelDom.condFactsC_sound hs.covers hrun1 hP)
        have hinf : (fcP.rel && RelDom.infeasible (st.f ++ condFactsC fcP st.b e b) (RelDom.boxOf st')) = false := by
          obtain ⟨ρ, hρ, hbx⟩ := RelDom.exists_agree (pg := cx.prog) (e1 ▸ hcov)
          simp [RelDom.infeasible_sound (hF ρ hρ) hbx]
        obtain ⟨a', hb', hpe⟩ := retAlts_inv (hbr b) st' hmem hinf
        have hlen : st'.length = st.b.length := by
          have := congrArg List.length (names_of_shape hsh); simpa using this
        have hal : Aligned st.b s.env st' s1.env := aligned_same hlen hsh (by rw [e1])
        refine ⟨st', Γ, s1.env, [], .bool b, a', t, ⟨hs', hnd, Ext.refl _ Γ, hal⟩, rfl,
          by rw [e1]; exact Nat.le_refl _, by rw [e1]; simp [kept], ht, Conc.bool b, hfv, hb',
          fun _ _ _ _ => ⟨st.f ++ condFactsC fcP st.b e b, none, [], hF, knownRet_none, retLin_nil, .inl hpe⟩, hcl⟩
      · -- the value is no Boolean: binding it to the result type is stuck, which no `ensure` sees
        refine ⟨st.b, Γ, s1.env, [], .top, topOf t, t, by rw [e1]; exact atPoint_refl _ hs hnd, rfl,
          by rw [e1]; exact Nat.le_refl _, by rw [e1]; simp [kept], ht, Conc.top _, hfv, ?_,
          fun s0 v' s2 hcv' => (hvb (conform_boolean_inv (htb ▸ hcv'))).elim, hcl⟩
        subst htb; simp [bindTo, Ty.checked]
    · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd
  · have hsp' : retSplit t e = false := by simpa using hsp
    by_cases hrs : recSplit t e = true
    · -- `return T(f = x, …)` copying `Boolean` or enumeration fields (finding #1329): the unsplit
      -- value is bound, then each alternative of the values the copies take is proven
      unfold astmt at ha
      simp only [except_bind_eq_ok, ht, hsp', hrs, Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨a, hae, a0, hb0, u1, hb, _⟩ := ha
      rw [this]
      have hE := ihE (fcP.withF st.f) fcC st.b Γ s e a t false hP hC hs.einv hfh hae (.inr hce)
      refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
      · have hrun1 := h1
        rw [h1] at hE
        obtain ⟨e1, hcv, hfv, _, hcl⟩ := hE
        have hcv0 := RelDom.relMeetC_conc (fc := fcP) hfh hs.covers hrun1 hcv hP
        by_cases hgood : ∀ ca ∈ copyAtoms t e, ∃ w, Evals cx s.env ca.2 w ∧ HasTy ca.1 w
        · obtain ⟨st', hmem, hcov⟩ := recAlts_sound ho hs.covers hs.r.fits hgood
          have hsh := recAlts_shape st' hmem
          have hs'' : SInv cx.prog st' Γ s.env := hs.reshape' hsh hcov
          have hs' : SInv cx.prog st' Γ s1.env := e1 ▸ hs''
          have hinf : (fcP.rel && RelDom.infeasible st.f (RelDom.boxOf st')) = false := by
            obtain ⟨ρ, hρ, hbx⟩ := RelDom.exists_agree (pg := cx.prog) hcov
            simp [RelDom.infeasible_sound (hfh ρ hρ) hbx]
          obtain ⟨a1, hae1, w, hb1, hpe⟩ := retRecAlts_inv hb st' hmem hinf
          have hE' := ihE (fcP.withF st.f) fcC st' Γ s e a1 t false hP hC hs''.einv hfh hae1 (.inr hce)
          rw [hrun1] at hE'
          obtain ⟨e1', hcv', hfv', _, hcl'⟩ := hE'
          have hcvr := RelDom.relMeetC_conc (fc := fcP) hfh hcov hrun1 hcv' hP
          have hlen : st'.length = st.b.length := by
            have := congrArg List.length (names_of_shape hsh); simpa using this
          have hal : Aligned st.b s.env st' s1.env := aligned_same hlen hsh (by rw [e1])
          refine ⟨st', Γ, s1.env, [], relMeetC fcP st.f st' e a1, w, t, ⟨hs', hnd, Ext.refl _ Γ, hal⟩, rfl,
            by rw [e1]; exact Nat.le_refl _, by rw [e1]; simp [kept], ht, hcvr, hfv', hb1,
            fun cs v' cs' cf => ⟨st.f, retKnown fcP.prog t e, retFactsWith fcP.prog st' t e st.f,
              by rw [e1]; exact hfh, hP ▸ knownRet_ret hrun1,
              by rw [e1, hP]; exact retLin_retWith hcov hrun1 hfh,
              by rw [e1]; exact proveReturnEnsures_evidence hpe hrun1 ⟨cs, cs', cf⟩⟩, hcl'⟩
        · exact ⟨st.b, Γ, s1.env, [], _, a0, t, by rw [e1]; exact atPoint_refl _ hs hnd, rfl,
            by rw [e1]; exact Nat.le_refl _, by rw [e1]; simp [kept], ht, hcv0, hfv, hb0,
            fun s0 v' s2 hc => absurd (copyAtoms_good hrun1 hc) hgood, hcl⟩
      · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd
    have hrs' : recSplit t e = false := by simpa using hrs
    unfold astmt at ha
    simp only [except_bind_eq_ok, ht, hsp', hrs', Bool.false_eq_true, ↓reduceIte] at ha
    obtain ⟨a, hae, a', hb, _, hens, _⟩ := ha
    rw [this]
    have hE := ihE (fcP.withF st.f) fcC st.b Γ s e a t false hP hC hs.einv hfh hae (.inr hce)
    refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
    · have hrun1 := h1
      rw [h1] at hE
      obtain ⟨e1, hcv, hfv, _, hcl⟩ := hE
      have hcv := RelDom.relMeetC_conc (fc := fcP) hfh hs.covers hrun1 hcv hP
      exact ⟨st.b, Γ, s1.env, [], _, a', t, by rw [e1]; exact atPoint_refl _ hs hnd, rfl, by rw [e1]; exact Nat.le_refl _,
        by rw [e1]; simp [kept], ht, hcv, hfv, hb, fun cs v' cs' cf =>
          ⟨st.f, retKnown fcP.prog t e, retFactsWith fcP.prog st.b t e st.f, by rw [e1]; exact hfh,
          hP ▸ knownRet_ret hrun1, by rw [e1, hP]; exact retLin_retWith hs.covers hrun1 hfh,
          by rw [e1]; exact proveReturnEnsures_evidence hens hrun1 ⟨cs, cs', cf⟩⟩, hcl⟩
    · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd

/-- A `with` owns a value whose records release themselves (D6). -/
theorem checkWith_relTy {fc : FnCx} {Γ : Env} {h : String} {t : Ty} {e : Expr} {body : List Stmt}
    {r : Option Env} (hc : checkStmt fc Γ (.with h t e body) = .ok r) : relTyOk fc.prog t = true := by
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨u, hf, hc⟩ := hc
  split at hc
  rotate_left
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hc
  rename_i hh
  simp only [Bool.and_eq_true] at hh
  exact hh.2

/-- `release h` releases a value whose records release themselves (D6). -/
theorem checkRelease_relTy {fc : FnCx} {Γ : Env} {h : String} {r : Option Env}
    (hc : checkStmt fc Γ (.release h) = .ok r) : ∀ vi, Γ.lookup h = some vi → relTyOk fc.prog vi.ty = true := by
  intro vi' hl'
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨vi, hlv, hc⟩ := hc
  obtain ⟨hl, _⟩ := lookupVar_ok hlv
  rw [hl] at hl'; cases hl'
  split at hc
  rotate_left
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hc
  rename_i hrb
  simp only [Bool.and_eq_true] at hrb
  exact hrb.1.2

theorem stmt_release {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {h : String}
    {fl : Flow} {r : Option Env} (ihR : RelOK cx n) (hC : fcC.prog = cx.prog) (hs : SInv cx.prog st.b Γ s.env)
    (hnd : NDE Γ) (ha : astmt fcP st (.release h) = .ok fl)
    (hc : checkStmt fcC Γ (.release h) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.release h] fl r ((ExceptT.run (execStmt cx (n + 1) (.release h))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨vi, hlv, hc⟩ := hc
  split at hc
  rotate_left
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hc
  rename_i hrb
  have hro : vi.role = .withOwner := by simp only [Bool.and_eq_true, beq_iff_eq] at hrb; exact hrb.1.1.2
  have hrel : relTyOk cx.prog vi.ty = true := by simp only [Bool.and_eq_true] at hrb; rw [← hC]; exact hrb.1.2
  simp [pure, Except.pure] at hc
  subst hc
  obtain ⟨hl, _⟩ := lookupVar_ok hlv
  obtain ⟨hext, hnd'⟩ := check_ext (KSub.self _) hnd hc0
  simp only [astmt, except_pure_eq_ok] at ha; subst ha
  have : execStmt cx (n + 1) (.release h) = (do
      let b ← lookup h
      let some w := b.val | stuck s!"release of dead binding {h}"
      unless b.ty.any Ty.hasHandle do stuck s!"release of {h}, which holds no Releasable value"
      let q ← releaseAll (relStepOf cx (callRelease cx n)) (w.relUnits cx.prog)
      setVal h none
      if let some p := q then throw (.panic p)) := by rw [execStmt]; rfl
  rw [this]
  refine run_bind_cases (fun b s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · have hlk := lookup_post (x := h) s s rfl
    rw [h1] at hlk; obtain ⟨rfl, m, rfl⟩ := hlk; exact spost_quiet trivial rfl hs.r hnd
  have hlk := lookup_post (x := h) s s rfl
  rw [h1] at hlk
  obtain ⟨rfl, hb⟩ := hlk
  split
  · rename_i w hid
    dsimp only
    split
    rotate_left
    · refine run_bind_cases (fun u s2 h2 => ?_) (fun e2 s2 h2 => ?_)
      · simp only [stuck, run_throw] at h2; cases h2
      · simp only [stuck, run_throw] at h2; cases h2; exact spost_quiet (e := .stuck _) trivial rfl hs.r hnd
    have hU : ∀ u ∈ w.relUnits cx.prog, UnitOK7 cx.prog u :=
      relUnits_binding (pre := []) hs.r hb (hs.r.plain h vi b hl (by simp [VarInfo.typedB, Role.typedRole, hro]) hb) hid
        (hs.r.posok h vi hl) hrel
    refine run_bind_cases (fun q s2 h2 => ?_) (fun e2 s2 h2 => ?_)
    rotate_left
    · have := releaseAll_postG ihR (relStep_quiet cx n) s1.env _ hU s1 rfl
      rw [h2] at this; obtain ⟨he, hf⟩ := this
      exact spost_quiet (by rcases hf with rfl | ⟨m, rfl⟩ | rfl <;> trivial) he hs.r hnd
    have hr := releaseAll_postG ihR (relStep_quiet cx n) s1.env _ hU s1 rfl
    rw [h2] at hr
    obtain ⟨hr, hqc⟩ := hr
    refine run_bind_cases (fun u s3 h3 => ?_) (fun e3 s3 h3 => ?_)
    rotate_left
    · have := setVal_post (x := h) (o := none) s2 s2 rfl; rw [h3] at this; exact this.elim
    have he3 := setVal_post (x := h) (o := none) s2 s2 rfl
    rw [h3] at he3
    have hS : SInv cx.prog st.b (Γ.modify h fun vi => { vi with dead := true }) s3.env := by
      rw [he3, hr]; exact hs.kill hl hro hb
    have hal : Aligned st.b s1.env st.b s3.env := by
      rw [he3, hr]; exact aligned_same rfl rfl (by rw [updateEnv_fst])
    cases q with
    | none => exact ⟨.ofB st.b, _, rfl, rfl, RelDom.fholds_nil, ⟨hS, hnd', hext, hal⟩⟩
    | some p =>
        exact spost_quiet' (e := .panic p) (hqc p rfl) hS.r hnd' hext hal.2.2.2.1 hal.2.2.2.2
  · exact spost_quiet (e := .stuck _) trivial rfl hs.r hnd

theorem weaker_modify_dead {Γ : Env} {x : String} {vi : VarInfo} (hl : Γ.lookup x = some vi)
    (hd : vi.dead = true) : Weaker (Γ.modify x fun vi => { vi with dead := true }) Γ := by
  refine ⟨fun y vi' hy => ?_, fun y vi0 hy => ?_⟩
  · rw [lookup_modify]
    by_cases hyx : y = x
    · subst hyx; rw [hl] at hy; cases hy
      exact ⟨{ vi with dead := true }, by simp [hl], rfl, rfl, fun h => by rw [hd] at h; cases h⟩
    · exact ⟨vi', by simp [hyx, hy], rfl, rfl, fun h => h⟩
  · rw [lookup_modify] at hy
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte, hl, Option.map_some, Option.some.injEq] at hy; subst hy
      exact ⟨vi, hl, rfl⟩
    · simp only [hyx, ↓reduceIte] at hy; exact ⟨vi0, hy, rfl⟩

/-- **A move keeps the invariant** in `Check`'s view where the owners named are already dead: a
moved owner dies at run time; a plain binding named is copied (its type carries no handle). -/
theorem moveOne_t7 {st : AState} {Γ : Env} {x : String} {N : List String} (hx : TransitVar Γ x)
    (hdead : ∀ vi, Γ.lookup x = some vi → vi.role = .withOwner → vi.dead = true) :
    Hoare (fun s => SInv pg st Γ s.env ∧ s.env.map Prod.fst = N) (moveOne x)
      (fun _ s => SInv pg st Γ s.env ∧ s.env.map Prod.fst = N) (fun e _ => ∃ m, e = .stuck m) := by
  refine Hoare.intro fun s0 ⟨hs, hN⟩ => ?_
  unfold moveOne
  refine Hoare.bind' (Hoare.conseq (lookup_post (x := x) s0) (fun _ h => h) (fun _ _ h => h)
    (fun _ _ h => h.2)) fun b => ?_
  refine Hoare.intro fun s1 ⟨h1, hb⟩ => ?_
  subst h1
  split
  · rename_i hk
    refine Hoare.conseq (setVal_post (x := x) (o := none) s1) (fun _ h => h) (fun _ s he => ?_)
      (fun _ _ h => h.elim)
    obtain ⟨vi, hl, hr⟩ := hx
    rcases hr with hr | ⟨hp, hnh⟩
    · rw [he]
      exact ⟨(hs.kill hl hr hb).weaken (weaker_modify_dead hl (hdead vi hl hr)), by rw [updateEnv_fst]; exact hN⟩
    · exfalso
      have hbt := hs.r.plain x vi b hl (by simp [VarInfo.typedB, Role.typedRole, hp]) hb
      rw [hbt] at hk; simp [hnh] at hk
  · exact Hoare.pure' fun s h => by subst h; exact ⟨hs, hN⟩

theorem moveAll_t7 {st : AState} {Γ : Env} {N : List String} : ∀ {xs : List String}, (∀ x ∈ xs, TransitVar Γ x) →
    (∀ x ∈ xs, ∀ vi, Γ.lookup x = some vi → vi.role = .withOwner → vi.dead = true) →
    Hoare (fun s => SInv pg st Γ s.env ∧ s.env.map Prod.fst = N) (moveAll xs)
      (fun _ s => SInv pg st Γ s.env ∧ s.env.map Prod.fst = N) (fun e _ => ∃ m, e = .stuck m)
  | [], _, _ => by rw [moveAll]; exact Hoare.pure' fun _ h => h
  | x :: xs, h1, h2 => by
      rw [moveAll]
      exact Hoare.bind' (moveOne_t7 (h1 x (.head _)) (h2 x (.head _))) fun _ =>
        moveAll_t7 (fun y hy => h1 y (.tail _ hy)) (fun y hy => h2 y (.tail _ hy))

theorem restrict_markDead (Γ g : Env) (L : List String) : restrict (markDead Γ L) g = restrict Γ g := by
  simp [restrict, markDead]

/-- The owners a `with` initialiser names in transit position, in `Check`'s view after it: the
owners are dead, the plain bindings as they were. -/
theorem transit_markDead {Γ : Env} {t : Ty} {e : Expr} (htv : ∀ x ∈ withTransit t e, TransitVar Γ x) :
    (∀ x ∈ withTransit t e, TransitVar (markDead Γ (movedBy Γ t e)) x) ∧
      ∀ x ∈ withTransit t e, ∀ vi, (markDead Γ (movedBy Γ t e)).lookup x = some vi → vi.role = .withOwner →
        vi.dead = true := by
  refine ⟨fun x hx => ?_, fun x hx vi hl hr => ?_⟩
  · obtain ⟨vi, hl, hr⟩ := htv x hx
    refine ⟨_, by rw [lookup_markDead, hl]; rfl, ?_⟩
    split <;> exact hr
  · rw [lookup_markDead] at hl
    obtain ⟨vi0, hl0, he⟩ := Option.map_eq_some_iff.mp hl
    have hr0 : vi0.role = .withOwner := by rw [← he] at hr; split at hr <;> exact hr
    have hm : (movedBy Γ t e).contains x = true := by
      simp only [List.contains_iff_mem, movedBy, List.mem_filter, hx, true_and, hl0]
      simp [hr0]
    rw [← he, if_pos hm]

theorem kept_pre_append {β : Type} {l0 pre l : List (String × β)} (h : l0.length ≤ l.length) :
    kept l0 (pre ++ l) = kept l0 l := by
  unfold kept
  simp only [List.length_append]
  rw [show pre.length + l.length - l0.length = pre.length + (l.length - l0.length) by omega]
  exact List.drop_length_add_append (l.length - l0.length)

/-- A panic at a point of the block: the invariant of that point. -/
theorem spost_panic_at {fc : PCx} {st : AFState} {st'' : AState} {Γ Γ'' : Env} {env0 : List (String × Binding)}
    {b' : List Stmt} {fl' : Flow} {r' : Option Env} {s' : St} {p : Panic} (hn : NoLogic (.panic p))
    (ha : AtPoint pg st.b Γ env0 b' st'' Γ'' s'.env) : SPost pg fc st Γ env0 b' fl' r' (.error (.panic p), s') :=
  ⟨hn, Γ'', ha.1.r, ha.2.1, ha.2.2.1.toPan, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2⟩

/-- **A release panic through a scope** (R-15-WITH-13, R-15-WITH-14): when a block run in a scope
completes other than by an abort and its `with` then panics with `p`, the frame invariant that
completion guarantees, seen once the scope is left, is that of a panic. -/
theorem spost_scope_panic {fc : PCx} {st stb : AFState} {Γ Γb : Env} {env0 envb : List (String × Binding)}
    {b b' : List Stmt} {fl fl' : Flow} {r r' : Option Env} {q : Except Signal Unit} {s1 : St} {p : Panic}
    (h0 : SInv pg st.b Γ env0) (hbase : Aligned st.b env0 stb.b envb) (hΓb : Ext (Kof b') Γ Γb)
    (hK : KSub b (Kof b'))
    (hq : NotAbort q) (hn : NoLogic (.panic p)) (h : SPost pg fc stb Γb envb b fl r (q, s1)) :
    SPost pg fc st Γ env0 b' fl' r' (.error (.panic p), { s1 with env := kept env0 s1.env }) := by
  have pop := fun {st' Γ'} (ha : AtPoint pg stb.b Γb envb b st' Γ' s1.env) =>
    atPoint_pop h0 hbase hΓb hK ha
  have e0 := hbase.2.2.2.1
  have n0 := hbase.2.2.2.2
  rcases hq with rfl | ⟨v, rfl⟩ | rfl | rfl | ⟨p0, rfl⟩
  · obtain ⟨st', Γ', _, _, _, ha⟩ := h; exact spost_panic_at hn (pop ha)
  · obtain ⟨st', Γ', envr, pre, a, a', t, ha, he, hle, hk, -⟩ := h
    have ha' := ha.rebase hbase hΓb hK
    have hle' := Nat.le_trans e0 hle
    have hk' := kept_names_trans e0 hle n0 hk
    have hkr : kept env0 envr = kept env0 s1.env := by rw [he]; exact kept_pre_append hle'
    have hkn : (kept env0 envr).map Prod.fst = env0.map Prod.fst := by rw [hkr]; exact hk'
    refine ⟨hn, restrict Γ Γ', ?_, ha'.2.1.drop _, ⟨[], _, rfl, ext_restrict ha'.2.2.1.toPan⟩, ?_, ?_⟩
    · show RInv _ _ (kept env0 s1.env)
      rw [← hkr]; exact RInv.pop h0.r ha'.1.r hkn ha'.2.2.1.toPan ha'.2.1
    · show env0.length ≤ (kept env0 s1.env).length
      rw [kept_length hle']; exact Nat.le_refl _
    · show (kept env0 (kept env0 s1.env)).map Prod.fst = _
      unfold kept; rw [List.length_drop]
      simp only [show s1.env.length - (s1.env.length - env0.length) - env0.length = 0 by omega,
        List.drop_zero]
      exact hk'
  · obtain ⟨st', _, Γ', _, ha⟩ := h; exact spost_panic_at hn (pop ha)
  · obtain ⟨st', _, Γ', _, ha⟩ := h; exact spost_panic_at hn (pop ha)
  · obtain ⟨_, Γ', hr, hnd', hext, hle, hk⟩ := h
    have hle' := Nat.le_trans e0 hle
    have hk' := kept_names_trans e0 hle n0 hk
    have hext' : Ext (Kof b').pan Γ Γ' := hΓb.toPan.trans (Ext.monoP hK hext)
    refine ⟨hn, restrict Γ Γ', RInv.pop h0.r hr hk' hext' hnd', hnd'.drop _,
      ⟨[], _, rfl, ext_restrict hext'⟩, ?_, ?_⟩
    · show env0.length ≤ (kept env0 s1.env).length
      rw [kept_length hle']; exact Nat.le_refl _
    · show (kept env0 (kept env0 s1.env)).map Prod.fst = _
      unfold kept; rw [List.length_drop]
      simp only [show s1.env.length - (s1.env.length - env0.length) - env0.length = 0 by omega,
        List.drop_zero]
      exact hk'

/-- **The tail of a `with`-style scope for T7** (`with`, `mapTake`; R-15-WITH-8, R-15-WITH-13):
the owner `h : t` of `v` is declared over `Γm`, the body runs, and `h` is released on every exit
unless moved. -/
theorem with_tail7 {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ Γm : Env} {s s3 : St} {h : String} {t : Ty}
    {v : Val} {v' : AVal} {body : List Stmt} {S : Stmt} {fb : Flow} {rb : Option Env} (ihR : RelOK cx n)
    (ihB : BlockOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn)
    (hs : SInv cx.prog st.b Γ s.env) (hndm : NDE Γm) (hhΓ : Γm.lookup h = none)
    (hextm : Ext (Kof [S]) Γ Γm) (hKb : KSub body (Kof [S])) (hrestr : ∀ g, restrict Γm g = restrict Γ g)
    (hok : t.positionOk = true) (hrelT : relTyOk cx.prog t = true)
    (hb0 : Aligned st.b s.env st.b s3.env) (hlen3 : s3.env.length = s.env.length)
    (hs4 : s3.env.lookup h = none →
      SInv cx.prog ((h, t, v') :: st.b) ((h, ⟨t, .withOwner, false⟩) :: Γm) ((h, ⟨some t, some v⟩) :: s3.env))
    (hfb : ablock fcP (.ofB ((h, t, v') :: st.b)) body = .ok fb)
    (hrb : checkBlock fcC ((h, ⟨t, .withOwner, false⟩) :: Γm) body = .ok rb) :
    SPost cx.prog fcP st Γ s.env [S] (fb.outer st.b.length) (rb.map (restrict Γm))
      ((ExceptT.run (withScope do
        declare h (some t) v
        let r ← attempt (execBlock cx n body)
        withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r)).run s3) := by
  rw [withScope_run]
  refine run_bind_cases (P := fun p => SPost cx.prog fcP st Γ s.env [S] _ _
    (p.1, { p.2 with env := kept s3.env p.2.env })) (fun u s4 h4 => ?_) (fun e4 s4 h4 => ?_)
  rotate_left
  · have := declare_post (x := h) (ty := some t) (v := v) s3 s3 rfl
    rw [show (ExceptT.run (declare h (some t) v)).run s3 = (.error e4, s4) from h4] at this
    obtain ⟨rfl, m, rfl⟩ := this; trivial
  have hd := declare_post (x := h) (ty := some t) (v := v) s3 s3 rfl
  rw [show (ExceptT.run (declare h (some t) v)).run s3 = (.ok u, s4) from h4] at hd
  obtain ⟨hhe, he4⟩ := hd
  have hs4 : SInv cx.prog ((h, t, v') :: st.b) ((h, ⟨t, .withOwner, false⟩) :: Γm) s4.env := by
    rw [he4]; exact hs4 hhe
  have hB := ihB fcP fcC (.ofB ((h, t, v') :: st.b)) _ s4 body fb rb hP hC hfn hs4 RelDom.fholds_nil
    (hndm.cons_fresh hhΓ) hfb hrb
  refine run_bind_cases (P := fun p => SPost cx.prog fcP st Γ s.env [S] _ _
    (p.1, { p.2 with env := kept s3.env p.2.env })) (fun rr s5 h5 => ?_) (fun e5 s5 h5 => ?_)
  rotate_left
  · rw [attempt_run] at h5; cases h5
  rw [attempt_run] at h5
  have hrr : ((ExceptT.run (execBlock cx n body)).run s4).1 = rr := by
    have := congrArg Prod.fst h5; simp only at this; cases this; rfl
  have hs5 : ((ExceptT.run (execBlock cx n body)).run s4).2 = s5 := congrArg Prod.snd h5
  have hB' : SPost cx.prog fcP (.ofB ((h, t, v') :: st.b)) ((h, ⟨t, .withOwner, false⟩) :: Γm)
      s4.env body fb rb (rr, s5) := by
    rw [← hrr, ← hs5]; exact hB
  have hbase : Aligned st.b s.env ((h, t, v') :: st.b) s4.env := by
    rw [he4]; exact hb0.trans (aligned_cons _ _ rfl)
  have hkept : ∀ l : List (String × Binding), kept s3.env l = kept s.env l := fun l => kept_len_eq hlen3
  -- the owner keeps its type through the body, so what it holds at a normal exit is fit for T7
  have hF5 : Frame (assignedIn body) s4.env s5.env := by
    have hFr := (frameAt cx n).block (assignedIn body) body (fun _ h => h) s4.env s4 (Frame.refl _ hs4.r.nd)
    rw [← hs5]
    revert hFr
    generalize (ExceptT.run (execBlock cx n body)).run s4 = p
    obtain ⟨q, s'⟩ := p
    cases q <;> exact id
  rw [he4] at hF5
  have hU : (rr = .ok () ∨ (∃ v, rr = .error (.ret v)) ∨ rr = .error .exit ∨ rr = .error .next) →
      ∀ b w, s5.env.lookup h = some b → b.val = some w → ∀ u ∈ Val.relUnits cx.prog w, UnitOK7 cx.prog u := by
    intro hq b w hl hv
    obtain ⟨Γ', pre, hR⟩ := spost_rinv hB' hq
    exact relUnits_binding hR hl (frame_head_ty hF5 hl) hv hok hrelT
  refine run_hoare (P := fun p => SPost cx.prog fcP st Γ s.env [S] _ _
    (p.1, { p.2 with env := kept s3.env p.2.env }))
    (Hoare.pre (with_tailG ihR (relStep_quiet cx n) (h := h) rr s5 hU) fun _ hh => by rw [hh])
    ?_ ?_
  · intro u s6 ⟨he6, hq⟩
    subst hq
    have hB'' := spost_env (s'' := s6) he6 hB'
    show SPost cx.prog _ _ _ _ _ _ _ (.ok u, { s6 with env := kept s3.env s6.env })
    rw [hkept]
    exact spost_scope (stb := .ofB ((h, t, v') :: st.b)) hs hbase (Ext.cons _ hextm) hKb (fun x Γ' hx hr hat =>
        ⟨.ofB (kept st.b x.b), restrict Γ Γ', by show Option.map _ _ = _; rw [hx]; rfl,
          by simp [hr, hrestr], RelDom.fholds_nil, hat⟩)
      (fun x hx => kept_mem_outer hx) (fun x hx => kept_mem_outer hx) hB''
  · intro e6 s6 ⟨he6, hq⟩
    have hB'' := spost_env (s'' := s6) he6 hB'
    rcases hq with hq | hq | ⟨p, rfl, hna, hcl⟩
    · subst hq
      show SPost cx.prog _ _ _ _ _ _ _ (.error e6, { s6 with env := kept s3.env s6.env })
      rw [hkept]
      exact spost_scope (stb := .ofB ((h, t, v') :: st.b)) hs hbase (Ext.cons _ hextm) hKb (fun x Γ' hx hr hat =>
          ⟨.ofB (kept st.b x.b), restrict Γ Γ', by show Option.map _ _ = _; rw [hx]; rfl,
          by simp [hr, hrestr], RelDom.fholds_nil, hat⟩)
        (fun x hx => kept_mem_outer hx) (fun x hx => kept_mem_outer hx) hB''
    · rcases hq with rfl | ⟨m, rfl⟩ | rfl <;> trivial
    · show SPost _ _ _ _ _ _ _ _ (.error (.panic p), { s6 with env := kept s3.env s6.env })
      rw [hkept]
      have hn : NoLogic (.panic p) := by
        rcases hcl with hc | ⟨p0, rfl, hc⟩
        · exact hc
        · have h0 : NoLogic (.panic p0) := hB''.1
          simp only [NoLogic] at h0 ⊢; rw [hc]; exact h0
      exact spost_scope_panic (stb := .ofB ((h, t, v') :: st.b)) hs hbase (Ext.cons _ hextm) hKb hna hn hB''


theorem stmt_with {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {h : String} {t : Ty} {e : Expr}
    {body : List Stmt} {fl : Flow} {r : Option Env} (ihR : RelOK cx n)
    (ihW : WithOK cx n) (ihB : BlockOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn)
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.with h t e body) = .ok fl)
    (hc : checkStmt fcC Γ (.with h t e body) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.with h t e body] fl r ((ExceptT.run (execStmt cx (n + 1) (.with h t e body))).run s) := by
  have hrelT : relTyOk cx.prog t = true := hC ▸ checkWith_relTy hc
  obtain ⟨_, rb, hfr, _, hnp, hwi, hrb, rfl⟩ := checkWith_ok hc
  have hhΓ := fresh_ok hfr
  have hok : t.positionOk = true := positionOk_sub hnp
  unfold astmt at ha
  simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨a, hae, v', hbt, fb, hfb, rfl⟩ := ha
  have hKb : KSub body (Kof [.with h t e body]) := KSub.of_flat (fun _ h => flat_with h) (KSub.self _)
  -- `Check`'s view with the moved owners dead
  have hextm : Ext (Kof [.with h t e body]) Γ (markDead Γ (movedBy Γ t e)) :=
    ext_markOwners (Ext.refl _ Γ) hnd fun x hx => by
      obtain ⟨ht, hvi⟩ := mem_movedBy hx
      exact ⟨hvi, by simp [Kof, ownersTouched, flattenBlock, Stmt.flatten, ht]⟩
  have hsm : SInv cx.prog st.b (markDead Γ (movedBy Γ t e)) s.env := hs.weaken (weaker_markDead Γ _)
  obtain ⟨htvm, hdm⟩ := transit_markDead fun x hx => ((checkWithInit_transit hwi).1 x hx).var
  have : execStmt cx (n + 1) (.with h t e body) = (do
      let v ← conform t (← evalExpr cx n e)
      moveAll (withTransit t e)
      withScope do
        declare h (some t) v
        let r ← attempt (execBlock cx n body)
        withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r) := by simp only [execStmt]
  rw [this]
  obtain ⟨T', hE, hcT⟩ := ihW (fcP.withF st.f) fcC st.b Γ s e a t hP hC hs.einv hfh hae hwi
  refine run_bind_cases (fun v0 s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd
  rw [h1] at hE
  obtain ⟨e1, hcv, hfv, _, hclv⟩ := hE
  have hcf := conform_t7 s1 hok hcv hfv hbt
  refine run_bind_cases (fun v s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · have := hcf s1 rfl; rw [h2] at this; obtain ⟨rfl, hn⟩ := this; exact spost_quiet hn e1 hs.r hnd
  have hclw := conform_cloTy (hcT _ hclv) h2
  have hcf2 := hcf s1 rfl
  rw [h2] at hcf2
  obtain ⟨rfl, hbp, hfv2⟩ := hcf2
  obtain ⟨hca, hht⟩ := hbp (posBound_free hnp)
  have hmv := moveAll_t7 (st := st.b) (N := s.env.map Prod.fst) htvm hdm s2 ⟨e1 ▸ hsm, by rw [e1]⟩
  refine run_bind_cases (fun u s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · rw [h3] at hmv; obtain ⟨m, rfl⟩ := hmv; trivial
  rw [h3] at hmv
  obtain ⟨hs3, hn3⟩ := hmv
  have hlen3 : s3.env.length = s.env.length := by simpa using congrArg List.length hn3
  have hnpl : ∀ xs, t.positionList? = some xs → False := fun xs hxs => by
    rcases positionList_some hxs with rfl | rfl <;> simp [Ty.hasPosition] at hnp
  exact with_tail7 ihR ihB hP hC hfn hs (hnd.markDead _) (markDead_lookup_none hhΓ) hextm hKb
    (fun g => restrict_markDead Γ g _) hok hrelT (aligned_same rfl rfl hn3) hlen3
    (fun hhe => hs3.push (markDead_lookup_none hhΓ) hhe hok hca hfv2 (.free hnp) (fun xs hxs => (hnpl xs hxs).elim)
      (fun xs _ hxs => (hnpl xs hxs).elim) (fun _ h => by cases h; rfl) (fun _ => hht) (fun _ => rfl) hclw)
    hfb hrb

theorem matchPat_none {p : Pat} {v : Val} {t T : Ty} {va : AVal} (hm : matchPat p v = some none) :
    binderVal t va p = none ∧ ∀ pb, patBinder T p = .ok pb → pb = none := by
  cases p with
  | tag tag x => cases v <;> simp only [matchPat] at hm <;> (try split at hm) <;> simp at hm
  | some x => cases v <;> simp [matchPat] at hm
  | none =>
      refine ⟨rfl, fun pb h => ?_⟩
      cases T <;> simp [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at h
      · exact h.symm
  | lit e o =>
      refine ⟨rfl, fun pb h => ?_⟩
      cases T <;> simp only [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at h <;> (try cases h)
      split at h
      · simp [pure, Except.pure] at h; exact h.symm
      · cases h
  | other => simp [matchPat] at hm

theorem aligned_push_rt (st : AState) {env : List (String × Binding)} (q : String × Binding) :
    Aligned st env st (q :: env) := by
  refine ⟨Nat.le_refl _, by simp [kept], ?_, by simp, by simp [kept]⟩
  intro y hy; simp [pushed] at hy

theorem stmt_case {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {scr : Expr}
    {arms : List (Pat × List Stmt)} {fl : Flow} {r : Option Env} (ihE : ExprOK cx n) (ihB : BlockOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn)
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.case scr arms) = .ok fl)
    (hc : checkStmt fcC Γ (.case scr arms) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.case scr arms] fl r ((ExceptT.run (execStmt cx (n + 1) (.case scr arms))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨T, hT0, _, _, rs, hrs, hj⟩ := hc
  have hT := (caseScrut_ok hT0).1
  simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨va, hva, fs, hfs, rfl⟩ := ha
  have htA := scrutTy_agree (fcP := fcP) hs.einv (hC.trans hP.symm) hT
  have hext_all : ∀ Γj, r = some Γj → Ext (Kof [.case scr arms]) Γ Γj ∧ NDE Γj := fun Γj hr =>
    check_ext (KSub.self _) hnd (hr ▸ hc0)
  have hKarm : ∀ p b, (p, b) ∈ arms → KSub b (Kof [.case scr arms]) := fun p b hm =>
    KSub.of_flat (fun _ h => flat_arm hm h) (KSub.self _)
  have harmsExt := check_ext_all.2.2.2 fcC Γ T _ arms (Kof [.case scr arms]) hKarm hnd rs hrs
  have hfsok := (flow_ok_all fcP).2.2.2.1 st _ va arms fs hfs
  have : execStmt cx (n + 1) (.case scr arms) = (do
      let v ← evalExpr cx n scr
      match arms.findSome? (fun (p, body) => (matchPat p v).map (·, body)) with
      | some (bound, body) => withScope do
          if let some (x, pv) := bound then declare x none pv
          execBlock cx n body
      | none => stuck "case is not exhaustive") := by rw [execStmt]; rfl
  rw [this]
  have hE := ihE (fcP.withF st.f) fcC st.b Γ s scr va T (scrArg scr) hP hC hs.einv hfh hva (.inl hT)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd
  rw [h1] at hE
  obtain ⟨e1, hcv, hfv, hvt, hclv⟩ := hE
  split
  rotate_left
  · trivial
  rename_i bound body hfind
  obtain ⟨⟨p, b⟩, hpm, hpb⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hpb
  obtain ⟨bnd, hmatch, rfl, rfl⟩ := hpb
  obtain ⟨f, hf, hblk⟩ := aarms_mem hfs hpm
  obtain ⟨r0, hr0, pb, hpbT, hcases⟩ := checkArms_mem hrs hpm
  rw [withScope_run]
  -- the matched arm's block, run in its scope, seen by the `case`
  have finish : ∀ (stp : AState) (fp : RelDom.Facts) (Γa : Env) (s2 : St), SInv cx.prog stp Γa s2.env →
      RelDom.FHolds cx.prog fp s2.env → NDE Γa →
      Aligned st.b s.env stp s2.env → Ext (Kof [.case scr arms]) Γ Γa →
      ablock fcP { b := stp, f := fp } b = .ok f → checkBlock fcC Γa b = .ok r0 →
      SPost cx.prog fcP st Γ s.env [.case scr arms] (fs.foldl (fun acc f => acc.mergeK (f.outerK st.b)) Flow.stop) r
        (match (ExceptT.run (execBlock cx n b)).run s2 with
          | (q, s3) => (q, { s3 with env := kept s.env s3.env })) := by
    intro stp fp Γa s2 hs2 hfp hnda hal hΓa hab hcb
    have hB := ihB fcP fcC { b := stp, f := fp } Γa s2 b f r0 hP hC hfn hs2 hfp hnda hab hcb
    generalize (ExceptT.run (execBlock cx n b)).run s2 = q at hB ⊢
    obtain ⟨q, s3⟩ := q
    refine spost_scope_f (stb := { b := stp, f := fp }) hs hal hΓa (hKarm p b hpm) ?_
      (fun x hx => ⟨x.outerIn st.b, fold_next fs _ _ (.inr ⟨f, hf, x, hx, rfl⟩), rfl, fun _ h => h⟩)
      (fun x hx => ⟨x.outerIn st.b, fold_exits fs _ _ (.inr ⟨f, hf, x, hx, rfl⟩), rfl, fun _ h => h⟩) hB
    intro x Γ' hx hr hfx hpf hin hat
    obtain ⟨y, hy, hyf, hsy⟩ := fold_fall (P := fun y => SInv cx.prog y (restrict Γ Γ') (kept s.env s3.env))
      (H := fun fa => RelDom.FHolds cx.prog fa (kept s.env s3.env))
      (fun a b' ha hb => ⟨fun h => h.join_left (ha.trans hb.symm), fun h => h.join_right (ha.trans hb.symm)⟩)
      (fun a b' => ⟨fun h => RelDom.fholds_factsJoin_left h, fun h => RelDom.fholds_factsJoin_right h⟩)
      fs Flow.stop (FlowEq.stop st.b) hfsok (.inr ⟨f, hf, x, hx, hpf, hat.1⟩)
    have hshy : AState.shape y.b = AState.shape st.b := (foldl_mergeK fs _ (FlowEq.stop st.b) hfsok).1 y hy
    have hrs' : ∀ r' ∈ rs.map (·.map (restrict Γ)), ∀ g, r' = some g → All2 (RV (Kof [.case scr arms])) Γ g := by
      intro r' hr' g hg
      obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨g1, hg1, rfl⟩ := Option.map_eq_some_iff.mp hg
      exact ext_restrict (harmsExt r1 hr1 g1 hg1).1
    obtain ⟨Γj, hrj, hw⟩ := foldl_join_weaker (g0 := restrict Γ Γ') _ none r (fun _ h => by cases h) hrs' hj
      (.inr (by rw [hr] at hr0; exact List.mem_map_of_mem hr0))
    obtain ⟨hej, hnj⟩ := hext_all Γj hrj
    have hly : y.b.length = st.b.length := by simpa [AState.shape] using congrArg List.length hshy
    exact ⟨y, Γj, hy, hrj, hyf, hsy.weaken hw, hnj, hej,
      aligned_same hly hshy (by have := hat.2.2.2.2.2.2.2; rwa [kept_idem] at this)⟩
  cases bnd with
  | none =>
      obtain ⟨hbv, hpbn⟩ := matchPat_none (t := scrutTy fcP st.b scr) (T := T) (va := va) hmatch
      have hpb0 := hpbn pb hpbT
      have hcb : checkBlock fcC Γ b = .ok r0 := by
        rcases hcases with ⟨_, h⟩ | ⟨_, _, _, _, h, _⟩
        · exact h
        · rw [hpb0] at h; cases h
      rw [hbv] at hblk
      show SPost cx.prog _ _ _ _ _ _ _ (match (ExceptT.run (do pure (); execBlock cx n b)).run s1 with
        | (q, s3) => (q, { s3 with env := kept s1.env s3.env }))
      rw [e1]
      exact finish st.b st.f Γ s1 (e1 ▸ hs) (e1 ▸ hfh) hnd (by rw [e1]; exact aligned_refl _ _) (Ext.refl _ Γ) hblk hcb
  | some xp =>
      obtain ⟨x, pv⟩ := xp
      obtain ⟨t', hpbe, hfp, hvp, habs⟩ := binder_ok htA hcv hfv hvt hmatch hpbT
      obtain ⟨x', t'', u1, u2, hpb2, hfr, hpt, hbro, hcb⟩ : ∃ x' t'' u1 u2, pb = some (x', t'') ∧ fresh Γ x' = .ok u1 ∧
          checkPositionTy Γ s!"case binder {x'}" t'' = .ok u2 ∧
          (∀ src, caseRole (caseBorrow Γ scr) = .borrower src → t''.isIter = false) ∧
          checkBlock fcC ((x', ⟨t'', caseRole (caseBorrow Γ scr), false⟩) :: Γ) b = .ok r0 := by
        rcases hcases with ⟨h1, _⟩ | h
        · rw [hpbe] at h1; cases h1
        · exact h
      have hclp := binder_cloTy hclv hmatch hpbT hpbe
      rw [hpbe] at hpb2
      simp only [Option.some.injEq, Prod.mk.injEq] at hpb2
      obtain ⟨rfl, rfl⟩ := hpb2
      have hxΓ := fresh_ok hfr
      obtain ⟨hok', hpl'⟩ := checkPositionTy_ok hpt
      have hxst : st.b.lookup x = none := by
        cases hl : st.b.lookup x with
        | none => rfl
        | some q => have := hs.stΓ x (by rw [hl]; rfl); rw [hxΓ] at this; cases this
      show SPost cx.prog _ _ _ _ _ _ _ (match (ExceptT.run (do declare x none pv; execBlock cx n b)).run s1 with
        | (q, s3) => (q, { s3 with env := kept s1.env s3.env }))
      rw [e1]
      refine run_bind_cases (P := fun q => SPost cx.prog fcP st Γ s.env [.case scr arms] _ r
        (q.1, { q.2 with env := kept s.env q.2.env })) (fun u s2 h2 => ?_) (fun e2 s2 h2 => ?_)
      rotate_left
      · have := declare_post (x := x) (ty := none) (v := pv) s1 s1 rfl
        rw [show (ExceptT.run (declare x none pv)).run s1 = (.error e2, s2) from h2] at this
        obtain ⟨rfl, m, rfl⟩ := this; trivial
      have hd := declare_post (x := x) (ty := none) (v := pv) s1 s1 rfl
      rw [show (ExceptT.run (declare x none pv)).run s1 = (.ok u, s2) from h2] at hd
      obtain ⟨hxe, he2⟩ := hd
      -- the binder is untyped at run time (`declare x none`): read-only, or a non-iterator borrower
      have hnt : VarInfo.typedB ⟨t', caseRole (caseBorrow Γ scr), false⟩ = false := by
        cases hcbw : caseBorrow Γ scr with
        | none => rfl
        | some src =>
            have := hbro src (by rw [hcbw]; rfl)
            simp [VarInfo.typedB, caseRole, Role.typedRole, this]
      have hpush := (e1 ▸ hs).push (x := x) (t := t') (role := caseRole (caseBorrow Γ scr)) (d := false) (bty := none)
        (a := .top) hxΓ hxe hok'
        (.top _) hfp (e1 ▸ hvp) hpl' (checkPositionTy_own hpt) (fun _ h => by cases h) (fun h => by cases h)
        (fun h => by rw [hnt] at h; cases h) hclp
      have hnda := hnd.cons_fresh (vi := ⟨t', caseRole (caseBorrow Γ scr), false⟩) hxΓ
      have hΓa : Ext (Kof [.case scr arms]) Γ ((x, ⟨t', caseRole (caseBorrow Γ scr), false⟩) :: Γ) :=
        Ext.cons _ (Ext.refl _ Γ)
      cases hbv : binderVal (scrutTy fcP st.b scr) va p with
      | none =>
          rw [hbv] at hblk
          exact finish st.b st.f _ s2 (he2 ▸ hpush.drop_top hxst) (by rw [he2]; exact RelDom.fholds_push_fresh hxe (by rw [e1]; exact hfh)) hnda
            (by rw [he2, e1]; exact aligned_push_rt _ _) hΓa hblk hcb
      | some bv =>
          obtain ⟨y, t3, a'⟩ := bv
          obtain ⟨rfl, rfl, hca⟩ := habs y t3 a' hbv
          rw [hbv] at hblk
          have hpush' := (e1 ▸ hs).push (x := y) (t := t3) (role := caseRole (caseBorrow Γ scr)) (d := false)
            (bty := none) (a := a') hxΓ hxe hok'
            hca hfp (e1 ▸ hvp) hpl' (checkPositionTy_own hpt) (fun _ h => by cases h) (fun h => by cases h)
            (fun h => by rw [hnt] at h; cases h) hclp
          exact finish _ st.f _ s2 (he2 ▸ hpush') (by rw [he2]; exact RelDom.fholds_push_fresh hxe (by rw [e1]; exact hfh)) hnda (by rw [he2, e1]; exact aligned_cons _ _ rfl) hΓa hblk hcb

theorem restrict_lookup_of {K : Kills} {Γ Γ' : Env} (hext : Ext K Γ Γ') (hnd' : NDE Γ') {y : String} {vi vi' : VarInfo}
    (h0 : Γ.lookup y = some vi) (h : Γ'.lookup y = some vi') : (restrict Γ Γ').lookup y = some vi' := by
  have hm := ext_restrict hext
  have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := hm.rv_names
  have hy : y ∈ (restrict Γ Γ').map Prod.fst := hmn ▸ mem_names_of_lookup h0
  have hsplit : pushed Γ Γ' ++ restrict Γ Γ' = Γ' := pushed_kept Γ Γ'
  have hnp : y ∉ (pushed Γ Γ').map Prod.fst := by
    intro hp
    unfold NDE at hnd'
    rw [← hsplit, List.map_append] at hnd'
    exact (List.nodup_append.mp hnd').2.2 y hp y hy rfl
  rw [← hsplit, lookup_append_of_not_mem hnp] at h
  exact h

theorem stmt_try {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {body : List Stmt}
    {hs : List (Catch × String × List Stmt)} {fl : Flow} {r : Option Env} (ho : OracleFits cx)
    (ihB : BlockOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hfn : fcC.fn = fcP.fn)
    (hsi : SInv cx.prog st.b Γ s.env) (hfh0 : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ) (ha : astmt fcP st (.try body hs) = .ok fl)
    (hc : checkStmt fcC Γ (.try body hs) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.try body hs] fl r ((ExceptT.run (execStmt cx (n + 1) (.try body hs))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at hc
  obtain ⟨_, hown, rb, hrb, rh, hrh, rj, hj, rfl⟩ := hc
  simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨fb, hfb, fh, hfh, rfl⟩ := ha
  -- the shapes of the flows
  have hfbok := (flow_ok_all fcP).2.2.1 st body fb hfb
  have hfhok : ∀ f ∈ fh, FlowOK st.b f := fun f hf =>
    FlowOK.trans (SExt.same (havoc_shape' st.b _)) ((flow_ok_all fcP).2.1 _ hs fh hfh f hf)
  have hacc : FlowEq st.b (fb.outer st.b.length) := hfbok.outer
  -- `Check`'s environments
  have hKb : KSub body (Kof [.try body hs]) := KSub.of_flat (fun _ h => flat_try_b h) (KSub.self _)
  have hKh : ∀ c x b, (c, x, b) ∈ hs → KSub b (Kof [.try body hs]) := fun c x b hm =>
    KSub.of_flat (fun _ h => flat_try_h hm h) (KSub.self _)
  have hext_all : ∀ Γj, (rj.map fun Γ' => markDead Γ' (loanedIn body)) = some Γj →
      Ext (Kof [.try body hs]) Γ Γj ∧ NDE Γj := fun Γj hr => check_ext (KSub.self _) hnd (hr ▸ hc0)
  have hnm : NDE (markDead Γ (loanedIn body)) := hnd.map fun _ => by dsimp only; split <;> rfl
  have hΓh : Ext (Kof [.try body hs]) Γ (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) :=
    ext_killPositions (ext_markDead (Ext.refl _ Γ) fun x hx => tryLoaned_try hx) hnm hKb.1
  have hndh : NDE (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) := by
    unfold killPositions markDead; exact hnm.map fun _ => by dsimp only; split <;> rfl
  have hrhExt := check_ext_all.2.1 fcC _ hs (Kof [.try body hs]) hKh hndh rh hrh
  have hlist : ∀ r' ∈ (rb.map (restrict Γ)) :: rh.map (·.map (restrict Γ)), ∀ g, r' = some g →
      All2 (RV (Kof [.try body hs])) Γ g := by
    intro r' hr' g hg
    rcases List.mem_cons.mp hr' with rfl | hr'
    · obtain ⟨g1, hg1, rfl⟩ := Option.map_eq_some_iff.mp hg
      exact ext_restrict (Ext.mono hKb (checkBlock_ext (KSub.self body) hnd (hg1 ▸ hrb)).1)
    · obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨g1, hg1, rfl⟩ := Option.map_eq_some_iff.mp hg
      exact ext_restrict (hΓh.trans (hrhExt r1 hr1 g1 hg1).1)
  -- a branch's fall state, seen by the `try`
  have hfall_of : ∀ (g : Env) (e' : List (String × Binding)) (x0 : AFState),
      (∃ f ∈ fh, f.fall = some x0) ∨ (fb.fall = some x0) →
      some (restrict Γ g) ∈ (rb.map (restrict Γ)) :: rh.map (·.map (restrict Γ)) →
      AtPoint cx.prog st.b Γ s.env [.try body hs] (kept st.b x0.b) (restrict Γ g) (kept s.env e') →
      ∃ (y : AFState) (Γ'' : Env), (fh.foldl (fun acc f => acc.merge (f.outer st.b.length)) (fb.outer st.b.length)).fall = some y ∧
        (rj.map fun Γ' => markDead Γ' (loanedIn body)) = some Γ'' ∧
        RelDom.FHolds cx.prog y.f (kept s.env e') ∧ AtPoint cx.prog st.b Γ s.env [.try body hs] y.b Γ'' (kept s.env e') := by
    intro g e' x0 hwhere hmem hat
    obtain ⟨y, hy, hyf, hsy⟩ := fold_fall0 (P := fun y => SInv cx.prog y (restrict Γ g) (kept s.env e'))
      (fun a b' ha hb => ⟨fun h => h.join_left (ha.trans hb.symm), fun h => h.join_right (ha.trans hb.symm)⟩)
      fh _ hacc hfhok (by
        rcases hwhere with ⟨f, hf, hx⟩ | hx
        · exact .inr ⟨f, hf, x0, hx, hat.1⟩
        · exact .inl ⟨.ofB (kept st.b x0.b), by show Option.map _ _ = _; rw [hx]; rfl, rfl, hat.1⟩)
    have hshy : AState.shape y.b = AState.shape st.b := (foldl_merge fh _ hacc hfhok).1 y hy
    obtain ⟨Γj, hrj, hw⟩ := foldl_join_weaker (g0 := restrict Γ g) _ none rj (fun _ h => by cases h) hlist hj
      (.inr hmem)
    subst hrj
    obtain ⟨hej, hnj⟩ := hext_all _ rfl
    have hly : y.b.length = st.b.length := by simpa [AState.shape] using congrArg List.length hshy
    exact ⟨y, _, hy, rfl, by rw [hyf]; exact RelDom.fholds_nil, (hsy.weaken hw).weaken (weaker_markDead _ _), hnj, hej,
      aligned_same hly hshy (by have := hat.2.2.2.2.2.2.2; rwa [kept_idem] at this)⟩
  have : execStmt cx (n + 1) (.try body hs) = (do
      match ← attempt (withScope (execBlock cx n body)) with
      | .ok () => pure ()
      | .error (.panic p) =>
          match findHandler p hs with
          | some (c, x, hbody) => withScope do
              declare x none (handlerPayload c p)
              execBlock cx n hbody
          | none => throw (.panic p)
      | .error e => throw e) := by rw [execStmt]; rfl
  rw [this]
  have hB := ihB fcP fcC st Γ s body fb rb hP hC hfn hsi hfh0 hnd hfb hrb
  have hfr := (frameAt cx n).block (assignedIn body) body (fun _ h => h) s.env s (Frame.refl _ hsi.r.nd)
  have hfit := (fitsAt ho n).block body s hsi.r.fits
  -- the body's completion, seen by the `try` once its scope is left
  have hBpop : SPost cx.prog fcP st Γ s.env [.try body hs]
      (fh.foldl (fun acc f => acc.merge (f.outer st.b.length)) (fb.outer st.b.length))
      (rj.map fun Γ' => markDead Γ' (loanedIn body))
      (((ExceptT.run (execBlock cx n body)).run s).1,
        { ((ExceptT.run (execBlock cx n body)).run s).2 with
          env := kept s.env ((ExceptT.run (execBlock cx n body)).run s).2.env }) := by
    revert hB
    generalize (ExceptT.run (execBlock cx n body)).run s = p
    obtain ⟨q, sb⟩ := p
    intro hB
    exact spost_scope (stb := st) hsi (aligned_refl _ _) (Ext.refl _ Γ) hKb
      (fun x0 g hx hg hat => hfall_of g sb.env x0 (.inr hx) (by rw [hg]; exact .head _) hat)
      (fun x hx => fold_next0 fh _ _ (.inl (kept_mem_outer hx)))
      (fun x hx => fold_exits0 fh _ _ (.inl (kept_mem_outer hx))) hB
  refine run_bind_cases (fun q s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · rw [attempt_run] at h1; cases h1
  rw [attempt_run, withScope_run] at h1
  revert hB hfr hfit hBpop h1
  generalize (ExceptT.run (execBlock cx n body)).run s = p
  obtain ⟨qb, sb⟩ := p
  intro hB hfr hfit hBpop h1
  simp only [Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only at hBpop
  cases q with
  | ok u => exact hBpop
  | error e =>
      cases e with
      | panic p =>
          dsimp only
          split
          · rename_i c x hbody hfind
            obtain ⟨hnP, Γp', hrP, hndP, hextP, hleP, hkP⟩ := hB
            have hfr' : Frame (assignedIn body) s.env sb.env := hfr
            have hrel : All2 (VRel (assignedIn body)) s.env (kept s.env sb.env) := Frame.drop hfr'
            have hpf : Fits (handlerPayload c p) := handlerPayload_fits hfit.2
            have hrp := RInv.pop hsi.r hrP hkP hextP hndP
            -- the handler's entry: the entry state with what the body assigns havocked
            have hw : Weaker Γ (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) :=
              weaker_trans (weaker_markDead Γ _) (weaker_markDead _ _)
            have hval : ∀ y vi b w, (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)).lookup y =
                some vi → vi.dead = false → (kept s.env sb.env).lookup y = some b → b.val = some w →
                ValTy (kept s.env sb.env) vi.ty w := by
              intro y vi b w hl hd hb hwv
              by_cases hpl : vi.ty.positionList?.isSome = true
              · obtain ⟨vi', hl', hd', ht'⟩ := live_transfer (L1 := loanedIn body) hextP hndP
                  (fun y hy _ _ => hy) (ownersUntouched_ok (tryHead_owners hown)) y vi hl hd hpl
                obtain ⟨vi0, hl0, _⟩ := hw.1 y vi hl
                have := hrp.valty y vi' b w (restrict_lookup_of hextP hndP hl0 hl') hd' hb hwv
                rwa [ht'] at this
              · obtain ⟨vi0, hl0, ht0, _⟩ := hw.1 y vi hl
                have hok := hsi.r.posok y vi0 hl0
                rw [← ht0] at hok
                refine .free ?_
                unfold Ty.positionOk at hok
                split at hok
                · rename_i heq; exact absurd (by rw [heq]; rfl) hpl
                · rename_i heq; exact absurd (by rw [heq]; rfl) hpl
                · simpa using hok
            have hclo : ∀ y vi b w, (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)).lookup y =
                some vi → (kept s.env sb.env).lookup y = some b → b.val = some w → CloTy cx.prog vi.ty w := by
              intro y vi b w hl hb hwv
              obtain ⟨vi0, hl0, ht0, _⟩ := hw.1 y vi hl
              obtain ⟨vi', hl', _, ht', _⟩ := hextP.lookup hndP hl0
              have := hrp.clo y vi' b w (restrict_lookup_of hextP hndP hl0 hl') hb hwv
              rw [ht'] at this; rw [ht0]; exact this
            have hhav := hsi.havocAt hrel hw hrp.fits hrp.nd hrp.hasTy hval
              (fun y hy vi hl => checkBlock_assigned_typed hrb hnd hy hl) hclo
            obtain ⟨hmh, _⟩ := findHandler_spec hfind
            obtain ⟨f, hf, hblk⟩ := ahandlers_mem hfh hmh
            obtain ⟨rhb, hrhb, u0, hfrx, hview, hcbx⟩ := checkHandlers_mem hrh hmh
            have hxΓ := fresh_ok hfrx
            rw [withScope_run]
            refine run_bind_cases (P := fun q => SPost cx.prog fcP st Γ s.env [.try body hs] _ _
              (q.1, { q.2 with env := kept (kept s.env sb.env) q.2.env })) (fun u s2 h2 => ?_)
              (fun e2 s2 h2 => ?_)
            rotate_left
            · have := declare_post (x := x) (ty := none) (v := handlerPayload c p) { sb with env := kept s.env sb.env }
                _ rfl
              rw [show (ExceptT.run (declare x none (handlerPayload c p))).run { sb with env := kept s.env sb.env } =
                (.error e2, s2) from h2] at this
              obtain ⟨rfl, m, rfl⟩ := this; trivial
            have hd := declare_post (x := x) (ty := none) (v := handlerPayload c p) { sb with env := kept s.env sb.env } _ rfl
            rw [show (ExceptT.run (declare x none (handlerPayload c p))).run { sb with env := kept s.env sb.env } =
              (.ok u, s2) from h2] at hd
            obtain ⟨hxe, he2⟩ := hd
            simp only [catchBinderOk, Bool.and_eq_true, Bool.not_eq_true'] at hview
            have hhfree : (handlerTy c).hasPosition = false := hview.1
            have hhok : (handlerTy c).positionOk = true := positionOk_sub hhfree
            have hpush := hhav.push (x := x) (t := handlerTy c) (role := .readOnly) (d := !c.known) (bty := none) (a := handlerAV c) hxΓ hxe
              hhok (handlerPayload_conc hhfree hpf) hpf (.free hhfree) (fun xs hxs => by cases c <;> cases hxs)
              (fun xs _ hxs => by cases c <;> cases hxs) (fun _ h => by cases h)
              (fun h => by cases h) (fun h => by simp [VarInfo.typedB, Role.typedRole] at h) handlerPayload_clo
            have hBh := ihB fcP fcC (.ofB ((x, handlerTy c, handlerAV c) :: st.b.havoc (assignedIn body))) _ s2 hbody f rhb hP hC hfn
              (he2 ▸ hpush) RelDom.fholds_nil (hndh.cons_fresh hxΓ) hblk hcbx
            have hlen : (kept s.env sb.env).length = s.env.length := kept_length hleP
            rw [kept_len_eq (l := (ExceptT.run (execBlock cx n hbody)).run s2 |>.2.env) hlen]
            revert hBh
            generalize (ExceptT.run (execBlock cx n hbody)).run s2 = q
            obtain ⟨qh, s3⟩ := q
            intro hBh
            have hbase : Aligned st.b s.env ((x, handlerTy c, handlerAV c) :: st.b.havoc (assignedIn body)) s2.env := by
              rw [he2]
              exact (aligned_same (by simp [AState.havoc]) (havoc_shape' st.b _) hkP).trans (aligned_cons _ _ rfl)
            exact spost_scope (stb := .ofB ((x, handlerTy c, handlerAV c) :: st.b.havoc (assignedIn body))) hsi hbase (Ext.cons _ hΓh) (hKh c x hbody hmh)
              (fun x0 g hx hg hat => hfall_of g s3.env x0 (.inl ⟨f, hf, hx⟩)
                (List.mem_cons_of_mem _ (by rw [hg] at hrhb; exact List.mem_map_of_mem hrhb)) hat)
              (fun y hy => fold_next0 fh _ _ (.inr ⟨f, hf, y, hy, rfl⟩))
              (fun y hy => fold_exits0 fh _ _ (.inr ⟨f, hf, y, hy, rfl⟩)) hBh
          · exact hBpop
      | _ => exact hBpop

end cond

end Core
