/-
Featherweight Brava — a callee's `ensure` at every occurrence of its call atom (finding #814
item 3, R-11-ENSURE-1, R-00-VERIFY-5).

A condition that evaluated evaluated each call atom of its facts (`condF_ret`): the call of a
pure function on the frame's values of its arguments returned (`CallRet`). A call returns only
after every `ensure` evaluated to `true` in the frame where `result` holds the returned value
(`callFn_ens`), so a fact of an `ensure` over `result` alone holds with `result` read as the
number the call returns, which is the one the atom reads (`CallAgree`). `condFactsC` therefore
adds those facts (`Proof.atomEns`, `Proof.callEns`), and `condFactsC_sound` proves them.
-/
import Featherweight.PredSound

namespace Core

open Core.Proof Core.Proof.RelDom

theorem ens_loop {cx : Ctx} {k : Nat} {F : Expr → PUnit → M (ForInStep PUnit)}
    (hF : ∀ c u s s' r, (ExceptT.run (F c u)).run s = (.ok r, s') →
      r = ForInStep.yield PUnit.unit ∧ s'.env = s.env ∧
        (ExceptT.run (evalExpr cx k c)).run s = (.ok (.bool true), s')) :
    ∀ (cs : List Expr) (s s' : St) (u : PUnit), (ExceptT.run (forIn cs PUnit.unit F)).run s = (.ok u, s') →
      s'.env = s.env ∧ ∀ c ∈ cs, ∃ sa sb, sa.env = s.env ∧
        (ExceptT.run (evalExpr cx k c)).run sa = (.ok (.bool true), sb)
  | [], s, s', u, h => by
      simp only [List.forIn_nil] at h
      cases h
      exact ⟨rfl, fun _ h => by cases h⟩
  | c :: cs, s, s', u, h => by
      rw [List.forIn_cons] at h
      obtain ⟨r, s1, h1, h2⟩ := bind_ok h
      obtain ⟨rfl, he1, hev⟩ := hF c _ s s1 r h1
      simp only at h2
      obtain ⟨he, hall⟩ := ens_loop hF cs s1 s' u h2
      refine ⟨he.trans he1, fun c' hc' => ?_⟩
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨s, s1, rfl, hev⟩
      · obtain ⟨sa, sb, hsa, hr⟩ := hall c' hc'
        exact ⟨sa, sb, hsa.trans he1, hr⟩

theorem numAV_avalOf {w : Val} {m : Int} (h : RelDom.numOf w = some m) : numAV (avalOf w) = true := by
  cases w <;> simp [RelDom.numOf] at h <;> simp [avalOf, numAV, Itv.pt]

/-! ## The abstract state of a callee's frame at its return -/

mutual
/-- A placeholder abstraction of a dead name of type `t`, of the type's shape: a record of its
fields', a length for a list or string, a number otherwise (only guarding reads it). -/
def dAV : Ty → AVal
  | .record _ fts => .record (dAVs fts)
  | .list _ => .coll (.pt 0) .top
  | _ => .num (.pt 0)
def dAVs : List (String × Ty) → List (String × AVal)
  | [] => []
  | (f, t) :: fts => (f, dAV t) :: dAVs fts
end

theorem dAV_numRen {t : Ty} (h : t.numRen = true) : dAV t = .num (.pt 0) := by
  cases t <;> simp_all [Ty.numRen, dAV]

theorem dAVs_lookup : ∀ (fts : List (String × Ty)) (f : String) (t : Ty), fts.lookup f = some t →
    (dAVs fts).lookup f = some (dAV t)
  | [], _, _, h => by simp at h
  | (g, u) :: fts, f, t, h => by
      unfold dAVs
      by_cases hf : f = g
      · subst hf; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h ⊢; rw [h]
      · have hb : (f == g) = false := beq_false_of_ne hf
        simp only [List.lookup_cons, hb] at h ⊢
        exact dAVs_lookup fts f t h

/-- The placeholder holds a length at every path where its type holds a list or string. -/
theorem dAV_path : ∀ (fs : List String) (t t' : Ty), t.atPath fs = some t' → t'.lenRen = true →
    numAV (fieldAV (fs.foldl fieldAV (dAV t)) countF) = true
  | [], t, t', h, hl => by
      simp only [Ty.atPath, Option.some.injEq] at h; subst h
      cases t <;> simp_all [Ty.lenRen, dAV, fieldAV, numAV, Itv.pt]
  | f :: fs, t, t', h, hl => by
      cases t with
      | record name fts =>
          simp only [Ty.atPath] at h
          split at h
          · rename_i u hu
            simp only [List.foldl_cons]
            have : fieldAV (dAV (.record name fts)) f = dAV u := by
              simp only [dAV, fieldAV, dAVs_lookup fts f u hu, Option.getD_some]
            rw [this]
            exact dAV_path fs u t' h hl
          · cases h
      | _ => simp [Ty.atPath] at h

/-- The placeholder holds a number at every path where its type holds one (finding #856). -/
theorem dAV_numPath : ∀ (fs : List String) (t t' : Ty), t.atPath fs = some t' → t'.numRen = true →
    numAV (fs.foldl fieldAV (dAV t)) = true
  | [], t, t', h, hn => by
      simp only [Ty.atPath, Option.some.injEq] at h; subst h
      simp [dAV_numRen hn, numAV, Itv.pt]
  | f :: fs, t, t', h, hn => by
      cases t with
      | record name fts =>
          simp only [Ty.atPath] at h
          split at h
          · rename_i u hu
            simp only [List.foldl_cons]
            have : fieldAV (dAV (.record name fts)) f = dAV u := by
              simp only [dAV, fieldAV, dAVs_lookup fts f u hu, Option.getD_some]
            rw [this]
            exact dAV_numPath fs u t' h hn
          · cases h
      | _ => simp [Ty.atPath] at h

/-- The abstract state the facts of the callee's `ensure` are guarded in: each renamed name
with the abstraction of its value at the return (or a placeholder of its type, when dead). -/
def ensSt (σ : List (String × String × Ty)) (env : List (String × Binding)) : AState :=
  σ.map fun e => (e.1, e.2.2, match (env.lookup e.1).bind (·.val) with
    | some w => avalOf w
    | none => dAV e.2.2)

/-- What `ensSt` gives a name: the abstraction of its value when the renaming names it. -/
def ensAV (t : Ty) : Option Val → AVal
  | some w => avalOf w
  | none => dAV t

theorem ensSt_get (env : List (String × Binding)) (p : String) : ∀ σ : List (String × String × Ty),
    (ensSt σ env).get p = match σ.lookup p with
      | some (_, t) => ensAV t ((env.lookup p).bind (·.val))
      | none => .top
  | [] => rfl
  | (k, y, t) :: σ => by
      have ih := ensSt_get env p σ
      unfold ensSt at ih ⊢
      unfold AState.get at ih ⊢
      simp only [List.map_cons, List.lookup_cons]
      by_cases h : p = k
      · subst h; simp [ensAV]
      · have hb : (p == k) = false := beq_false_of_ne h
        simp only [hb]
        exact ih

theorem ensSt_covers (σ : List (String × String × Ty)) (env : List (String × Binding)) :
    Covers (ensSt σ env) env := by
  intro z b w hb hw
  rw [ensSt_get]
  split
  · rw [hb]; simp only [Option.bind_some, hw, ensAV]; exact conc_avalOf w
  · exact .top w

/-! ## A returned call ran its `ensure` -/

/-- A call that returns `v` evaluated every `ensure` to `true` in a frame where `result` holds `v`. -/
theorem callFn_ens {cx : Ctx} {n : Nat} {fn : Fn} {vs : List Val} {s t : St} {v : Val} {r : List Val}
    {ty : Ty} (hres : fn.result = some ty)
    (h : (ExceptT.run (callFn cx n fn vs)).run s = (.ok (some v, r), t)) :
    ∃ env : List (String × Binding), (env.lookup "result").bind (·.val) = some v ∧
      ∀ c ∈ fn.ensure, ∃ k sa sb, sa.env = env ∧ (ExceptT.run (evalExpr cx k c)).run sa = (.ok (.bool true), sb) := by
  cases n with
  | zero => unfold callFn at h; cases h
  | succ j =>
  replace h := callFn_inner_ok h
  rw [frameCall_run] at h
  split at h
  · cases h
  have hA := congrArg Prod.fst h
  simp only at hA
  obtain ⟨s5, hq⟩ := PureCall.fst_ok_run hA
  unfold callInner at hq
  obtain ⟨_, s6, _, h1⟩ := bind_ok hq
  obtain ⟨_, s7, _, h2⟩ := bind_ok h1
  obtain ⟨ex, s8, _, h3⟩ := bind_ok h2
  cases ex with
  | ok u =>
      simp only [hres] at h3
      first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0)
  | error sg =>
    cases sg with
    | ret u =>
        simp only [hres] at h3
        obtain ⟨w, s10, _, hm2⟩ := bind_ok h3
        obtain ⟨_, s11, _, hm3⟩ := bind_ok hm2
        try simp only [pure_bind] at hm3
        obtain ⟨_, s12, hd, h5⟩ := bind_ok hm3
        obtain ⟨_, he12⟩ := declare_run hd
        obtain ⟨_, s13, hens, h6⟩ := bind_ok h5
        obtain ⟨-, hensT⟩ := ens_loop (k := j) (fun c u sa sb r h => by
          try dsimp only at h
          obtain ⟨w, s', h1, h2⟩ := bind_ok h
          split at h2
          · cases h2; have he := (eval_env cx j).1 c sa; rw [h1] at he; exact ⟨rfl, he, h1⟩
          · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0
          · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0) _ _ _ _ hens
        obtain ⟨fins, s14, _, h7⟩ := bind_ok h6
        cases h7
        refine ⟨s12.env, by rw [he12]; simp, fun c hc => ?_⟩
        obtain ⟨sa, sb, h1, h2⟩ := hensT c hc
        exact ⟨j, sa, sb, h1, h2⟩
    | _ => first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0) | (simp only [hres] at h3; cases h3)

/-! ## The call atoms of an evaluated condition returned -/

/-- The call atom `a` is a pure call on the frame's values of its arguments that returned. -/
def CallRet (pg : Program) (env : List (String × Binding)) (a : Atom) : Prop :=
  ∃ f ys vs m, a = (f, callF :: ys) ∧ (PureCall.pureSet pg).contains f = true ∧
    argVals pg env ys = some vs ∧ CallVal pg f vs m

/-- Every call atom of `l` returned. -/
def LinRet (pg : Program) (env : List (String × Binding)) (l : Lin) : Prop :=
  ∀ q ∈ l.ts, isCallA q.1 = true → CallRet pg env q.1

theorem linRet_add {pg : Program} {env : List (String × Binding)} {a b : Lin}
    (ha : LinRet pg env a) (hb : LinRet pg env b) : LinRet pg env (a.add b) := fun q hq hc => by
  rcases List.mem_append.mp hq with hq | hq
  · exact ha q hq hc
  · exact hb q hq hc

theorem linRet_scale {pg : Program} {env : List (String × Binding)} {k : Int} {a : Lin}
    (ha : LinRet pg env a) : LinRet pg env (a.scale k) := fun q hq hc => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact ha p hp hc

theorem linRet_const {pg : Program} {env : List (String × Binding)} {k : Int} :
    LinRet pg env (.const k) := fun q hq => by simp [Lin.const] at hq

theorem linRet_nocall {pg : Program} {env : List (String × Binding)} {a : Atom} (h : isCallA a = false) :
    LinRet pg env (.atom a) := fun q hq hc => by
  simp only [Lin.atom, List.mem_singleton] at hq
  subst hq; rw [h] at hc; cases hc

/-- A linear expression that evaluated evaluated each of its call atoms. -/
theorem lin_ret {cx : Ctx} : ∀ (n : Nat) (e : Expr) (l : Lin) (s s' : St) (v : Val),
    linOf cx.prog e = some l → (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s') →
    LinRet cx.prog s.env l := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro e l s s' v hl h
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  unfold linOf at hl
  split at hl
  · -- literal
    cases hl; exact linRet_const
  · -- a + b
    rename_i a b
    cases ha : linOf cx.prog a <;> cases hb : linOf cx.prog b <;> simp [ha, hb, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
    have r1 := ih (j + 1) (by omega) a _ s s2 va ha hA
    have r2 := ih j (by omega) b _ _ _ vb hb hB
    rw [env_of_eval hA] at r2
    exact linRet_add r1 r2
  · -- a - b
    rename_i a b
    cases ha : linOf cx.prog a <;> cases hb : linOf cx.prog b <;> simp [ha, hb, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
    have r1 := ih (j + 1) (by omega) a _ s s2 va ha hA
    have r2 := ih j (by omega) b _ _ _ vb hb hB
    rw [env_of_eval hA] at r2
    exact linRet_add r1 (linRet_scale r2)
  · -- -a
    rename_i a
    cases ha : linOf cx.prog a <;> simp [ha, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    exact linRet_scale (ih k (by omega) a _ _ _ va ha hA)
  · -- k * a
    rename_i c a
    cases ha : linOf cx.prog a <;> simp [ha, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
    have r := ih j (by omega) a _ _ _ vb ha hB
    rw [env_of_eval hA] at r
    exact linRet_scale r
  · -- a * k
    rename_i a c hne
    cases ha : linOf cx.prog a <;> simp [ha, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    exact linRet_scale (ih k (by omega) a _ _ _ va ha hA)
  · -- a variable
    cases hl; exact linRet_nocall rfl
  · -- a field path
    rename_i r f
    cases hx : atomOf (.field r f) with
    | none => simp [hx] at hl
    | some a =>
      simp [hx] at hl
      subst hl
      exact linRet_nocall (atomOf_not_call _ a hx)
  · -- a length `count(p)`
    rename_i r
    cases hx : atomOf (.prim .count [r]) with
    | none => simp [hx] at hl
    | some a =>
      simp [hx] at hl
      subst hl
      exact linRet_nocall (atomOf_not_call _ a hx)
  · -- a power `2 ** p` (finding #996)
    rename_i r
    cases hx : atomOf (.prim .ipow [.val (.int 2), r]) with
    | none => simp [hx] at hl
    | some a =>
      simp [hx] at hl
      subst hl
      exact linRet_nocall (atomOf_not_call _ a hx)
  · -- a call atom
    rename_i f args
    cases hca : callAtom cx.prog f args with
    | none => simp [hca] at hl
    | some a =>
    simp only [hca, Option.map_some, Option.some.injEq] at hl
    subst hl
    unfold callAtom at hca
    split at hca
    · rename_i hpn
      simp only [Bool.and_eq_true] at hpn
      obtain ⟨⟨hpure, hnum⟩, hall⟩ := hpn
      cases hys : args.mapM argV with
      | none => simp [hys] at hca
      | some ys =>
      simp only [hys, Option.map_some, Option.some.injEq] at hca
      subst hca
      obtain ⟨fn, k, vs, t, fin, hfind, hav, hcall⟩ := eval_call_argV hall hys h
      cases hr : fn.result with
      | none => simp [resNum, hfind, hr] at hnum
      | some ty =>
      replace hnum : ty.numRen = true := by simpa [resNum, hfind, hr] using hnum
      obtain ⟨m, hm⟩ := callFn_num hr hnum hcall
      intro q hq _
      simp only [Lin.atom, List.mem_singleton] at hq
      subst hq
      exact ⟨f, ys, vs, m, rfl, hpure, hav, cx, fn, k, t, fin, s', v, rfl, hfind, hcall, atomNum_of_num hm⟩
    · simp at hca
  · -- a product of two atoms (finding #875): no call atom
    rename_i a b _ _
    cases ha : atomOf a with
    | none => simp [ha] at hl
    | some x =>
    cases hb : atomOf b with
    | none => simp [ha, hb] at hl
    | some y =>
    simp only [ha, hb] at hl
    split at hl
    · cases hl
    rename_i hk
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hk
    cases hl
    exact linRet_nocall (mulDec_some (mulDec_mulA ha hb hk.1 hk.2)).1
  · -- a proof-mode opaque term (finding #910) never evaluates
    exact (evalExpr_opaque_ok h).elim
  · simp at hl

theorem diffFact_ret {cx : Ctx} {s s1 s2 : St} {k1 k2 : Nat} {l r : Expr} {va vb : Val} {k : Int}
    (hl : (ExceptT.run (evalExpr cx k1 l)).run s = (.ok va, s1))
    (hr : (ExceptT.run (evalExpr cx k2 r)).run s1 = (.ok vb, s2)) :
    (∀ f ∈ diffFact cx.prog l r k, LinRet cx.prog s.env f) ∧
      ∀ f ∈ diffFact cx.prog r l k, LinRet cx.prog s.env f := by
  have e1 := env_of_eval hl
  constructor <;> intro f hf <;> unfold diffFact at hf <;>
    cases ha : linOf cx.prog l <;> cases hb : linOf cx.prog r <;> simp [ha, hb] at hf <;> subst hf
  · have r1 := lin_ret _ _ _ _ _ _ ha hl
    have r2 := lin_ret _ _ _ _ _ _ hb hr
    rw [e1] at r2
    exact linRet_add (linRet_add r1 (linRet_scale r2)) linRet_const
  · have r1 := lin_ret _ _ _ _ _ _ ha hl
    have r2 := lin_ret _ _ _ _ _ _ hb hr
    rw [e1] at r2
    exact linRet_add (linRet_add r2 (linRet_scale r1)) linRet_const

/-- A condition evaluated to `b` evaluated every call atom of its facts. -/
theorem condF_ret {cx : Ctx} (c : Expr) (b : Bool) :
    ∀ (n : Nat) (s s' : St), (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool b), s') →
        ∀ f ∈ condF cx.prog c b, LinRet cx.prog s.env f := by
  fun_induction condF cx.prog c b with
  | case1 l r =>
      intro n s s' h
      obtain ⟨_, _, va, vb, s1, s2, o, hA, hB, _⟩ := eval_cmp (.inl rfl) h
      exact (diffFact_ret hA hB).1
  | case2 l r =>
      intro n s s' h
      obtain ⟨_, _, va, vb, s1, s2, o, hA, hB, _⟩ := eval_cmp (.inl rfl) h
      exact (diffFact_ret hA hB).2
  | case3 l r =>
      intro n s s' h
      obtain ⟨_, _, va, vb, s1, s2, o, hA, hB, _⟩ := eval_cmp (.inr rfl) h
      exact (diffFact_ret hA hB).1
  | case4 l r =>
      intro n s s' h
      obtain ⟨_, _, va, vb, s1, s2, o, hA, hB, _⟩ := eval_cmp (.inr rfl) h
      exact (diffFact_ret hA hB).2
  | case5 p q ihp ihq =>
      intro n s s' h f hf
      obtain ⟨k, s1, h1, s2, h2⟩ := eval_andor (.inl ⟨rfl, rfl⟩) h
      rcases List.mem_append.mp hf with hf | hf
      · exact ihp k s s1 h1 f hf
      · have := ihq k s1 s2 h2 f hf
        rwa [env_of_eval h1] at this
  | case6 p q ihp ihq =>
      intro n s s' h f hf
      obtain ⟨k, s1, h1, s2, h2⟩ := eval_andor (.inr ⟨rfl, rfl⟩) h
      rcases List.mem_append.mp hf with hf | hf
      · exact ihp k s s1 h1 f hf
      · have := ihq k s1 s2 h2 f hf
        rwa [env_of_eval h1] at this
  | case7 p b ih =>
      intro n s s' h f hf
      obtain ⟨k, s1, h1⟩ := eval_not h
      exact ih k s s1 h1 f hf
  | case8 l r =>
      intro n s s' h f hf
      obtain ⟨_, _, va, s1, s2, hA, hB⟩ := eval_eqT h
      rcases List.mem_append.mp hf with hf | hf
      · exact (diffFact_ret hA hB).1 f hf
      · exact (diffFact_ret hA hB).2 f hf
  | case9 g args b a hca =>
      intro n s s' h f hf q hq _
      unfold callAtomB at hca
      split at hca
      · rename_i hpb
        simp only [Bool.and_eq_true] at hpb
        cases hys : args.mapM argV with
        | none => simp [hys] at hca
        | some ys =>
        simp only [hys, Option.map_some, Option.some.injEq] at hca
        subst hca
        obtain ⟨fn, k, vs, t, fin, hfind, hav, hcall⟩ := eval_call_argV hpb.2 hys h
        have hret : CallRet cx.prog s.env (g, callF :: ys) :=
          ⟨g, ys, vs, if b then 1 else 0, rfl, hpb.1.1, hav, cx, fn, k, t, fin, s', .bool b, rfl, hfind, hcall, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;>
          (simp [Lin.sub, Lin.add, Lin.scale, Lin.atom, Lin.const] at hq; rcases hq with ⟨rfl, _⟩ <;> exact hret)
      · cases hca
  | case10 => intro _ _ _ _ f hf; simp at hf
  | case11 => intro _ _ _ _ f hf; simp at hf

/-! ### Pure calls evaluated at analysis time (finding #814 (b)(ii), (b)(iii)) -/

/-- A run of `runRet` is a call that returns its value. -/
theorem runRet_spec {pg : Program} {g : String} {vs : List Val} {v : Val} (h : runRet pg g vs = some v) :
    ∃ fn r t, pg.fns.find? (·.name == g) = some fn ∧
      (ExceptT.run (callFn ⟨pg, noGateways⟩ evalFuel fn vs)).run { stack := evalFuel } = (.ok (some v, r), t) := by
  unfold runRet at h
  split at h
  · rename_i fn hfn
    split at h
    · rename_i v' r t hr
      cases h
      exact ⟨fn, r, t, hfn, hr⟩
    · cases h
  · cases h

theorem runRet_retVal {pg : Program} {g : String} {vs : List Val} {v : Val} (h : runRet pg g vs = some v) :
    RetVal pg g vs v := by
  obtain ⟨fn, r, t, hf, hr⟩ := runRet_spec h
  exact ⟨⟨pg, noGateways⟩, fn, evalFuel, { stack := evalFuel }, r, t, rfl, hf, hr⟩

theorem valNum_eq (v : Val) : valNum v = atomNum v := by
  cases v <;> rfl

/-- A key evaluated at analysis time reads the same value off a frame that agrees with `σ`. -/
theorem argEval_dec {pg : Program} {σ : List (String × Val)} {env : List (String × Binding)}
    (hσ : ∀ x w, σ.lookup x = some w → (env.lookup x).bind (·.val) = some w) {y : String} {u : Val}
    (h : argEval pg σ y = some u) : argDec pg env y = some u := by
  unfold argEval at h
  unfold argDec
  cases hp : argPathDec y with
  | some path =>
    obtain ⟨x, fs⟩ := path
    simp only [hp] at h ⊢
    cases hv : σ.lookup x with
    | none => simp [hv] at h
    | some w => simpa [hv, hσ x w hv] using h
  | none =>
    simp only [hp] at h ⊢
    by_cases hk : isKey y = true
    · rw [if_pos hk] at h ⊢
      unfold RelDom.keyVal
      generalize y.toList = l at h ⊢
      split at h
      · split at h
        · rename_i hp
          exact callRet_spec hp (runRet_retVal h)
        · cases h
      · exact h
      · cases h
    · rw [if_neg hk] at h ⊢
      exact hσ y u h

theorem argEval_mapM {pg : Program} {σ : List (String × Val)} {env : List (String × Binding)}
    (hσ : ∀ x w, σ.lookup x = some w → (env.lookup x).bind (·.val) = some w) :
    ∀ {ys : List String} {vs : List Val}, ys.mapM (argEval pg σ) = some vs → argVals pg env ys = some vs
  | [], vs, h => by simp at h; subst h; rfl
  | y :: ys, vs, h => by
      unfold argVals
      simp only [List.mapM_cons] at h ⊢
      cases hy : argEval pg σ y with
      | none => simp [hy] at h
      | some u =>
        cases hys : ys.mapM (argEval pg σ) with
        | none => simp [hy, hys] at h
        | some us =>
          simp [hy, hys] at h
          subst h
          have h2 := argEval_mapM hσ hys
          unfold argVals at h2
          simp [argEval_dec hσ hy, h2]

/-- An evaluated call atom reads its number under a valuation that agrees with a frame where
the variables of `σ` hold their values. -/
theorem callNum_holds {pg : Program} {σ : List (String × Val)} {env : List (String × Binding)}
    (hσ : ∀ x w, σ.lookup x = some w → (env.lookup x).bind (·.val) = some w) {ρ : Atom → Int}
    (hρ : PathAgree pg ρ env) {a : Atom} {m : Int} (hm : callNum pg σ a = some m) : ρ a = m := by
  unfold callNum at hm
  split at hm
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hca, hpure⟩ := hc
    split at hm
    · rename_i vs hvs
      cases hv : runRet pg a.1 vs with
      | none => rw [hv] at hm; cases hm
      | some v =>
      rw [hv] at hm
      simp only [Option.bind_some] at hm
      obtain ⟨fn, r, t, hf, hr⟩ := runRet_spec hv
      have hcv : CallVal pg a.1 vs m :=
        ⟨⟨pg, noGateways⟩, fn, evalFuel, { stack := evalFuel }, r, t, v, rfl, hf, hr, by rw [← valNum_eq]; exact hm⟩
      obtain ⟨x, l⟩ := a
      cases l with
      | nil => simp [isCallA] at hca
      | cons c l =>
      have hcF : c = callF := by simpa [isCallA] using hca
      subst hcF
      exact hρ.2.1 x l vs m hpure (argEval_mapM hσ hvs) hcv
    · cases hm
  · cases hm

theorem eqLin_holds {ρ : Atom → Int} {l : Lin} (h : l.eval ρ = 0) : Holds ρ (eqLin l) := by
  intro g hg
  simp only [eqLin, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · omega
  · rw [Lin.eval_scale, h]; omega

theorem callVals_holds {pg : Program} {σ : List (String × Val)} {env : List (String × Binding)}
    (hσ : ∀ x w, σ.lookup x = some w → (env.lookup x).bind (·.val) = some w) {ρ : Atom → Int}
    (hρ : PathAgree pg ρ env) (fs : Facts) : Holds ρ (callVals pg σ fs) := by
  have hks : ∀ am ∈ callNums pg σ fs, ρ am.1 = am.2 := by
    intro am ham
    obtain ⟨f, _, ham⟩ := List.mem_flatMap.mp ham
    obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp ham
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact callNum_holds hσ hρ hm
  intro g hg
  simp only [callVals] at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨am, ham, hg⟩ := List.mem_flatMap.mp hg
    refine eqLin_holds ?_ g hg
    rw [Lin.eval_sub, Lin.eval_atom, Lin.eval_const, hks am ham]; omega
  · obtain ⟨am, ham, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨bk, hbk, hg⟩ := List.mem_flatMap.mp hg
    refine eqLin_holds ?_ g hg
    rw [Lin.eval_sub, Lin.eval_sub, Lin.eval_atom, Lin.eval_atom, Lin.eval_const, hks am ham, hks bk hbk]; omega

theorem callVals_fholds {pg : Program} {σ : List (String × Val)} {env : List (String × Binding)}
    (hσ : ∀ x w, σ.lookup x = some w → (env.lookup x).bind (·.val) = some w) (fs : Facts) :
    FHolds pg (callVals pg σ fs) env := fun _ hρ => callVals_holds hσ hρ fs

/-- `kv` is the value `return` binds to the result type `t` from the returned value `v`, when
it is known at analysis time (`retKnown`). -/
def KnownRet (t : Ty) (v : Val) (kv : Option Val) : Prop :=
  ∀ w, kv = some w → ∀ s v' s', (ExceptT.run (conform t v)).run s = (.ok v', s') → v' = w

/-- The value `retKnown` gives `return e` is the one binding the returned value to `t` gives: `e`
is a pure call on keys, whose run at analysis time is a run of the call on the values the keys
read (`argEval_mapM`), so it returns the same value (`retVal_det`); binding reads no state
(`conform_const`). -/
theorem knownRet_none {t : Ty} {v : Val} : KnownRet t v none := fun _ h => nomatch h

theorem knownRet_ret {cx : Ctx} {n : Nat} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1)) : KnownRet t v (retKnown cx.prog t e) := by
  intro w hw s0 v' s0' hc
  unfold retKnown at hw
  split at hw
  · rename_i g args
    split at hw
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hpg, hall⟩ := hcond
      split at hw
      · rename_i ys hys
        split at hw
        · split at hw
          · rename_i vs hvs
            split at hw
            · rename_i w0 hw0
              split at hw
              · rename_i w' s' hcw
                cases hw
                obtain ⟨fn, k, vs', t', fin, hf, hav, hcall⟩ := eval_call_argV hall hys h
                have hav2 : argVals cx.prog s.env ys = some vs := argEval_mapM (σ := []) (by simp) hvs
                rw [hav2] at hav; cases hav
                have hrv : RetVal cx.prog g vs v := ⟨cx, fn, k, t', fin, s1, rfl, hf, hcall⟩
                have := retVal_det hpg hrv (runRet_retVal hw0); subst this
                obtain ⟨r, hr⟩ := conform_const t v
                rw [hr] at hc
                rw [hr] at hcw
                cases hc; cases hcw; rfl
              · cases hw
            · cases hw
          · cases hw
        · cases hw
      · cases hw
    · cases hw
  · cases hw

/-- `rf` holds with `result` bound beside `env` to the value `return` binds to `t` from `v`. -/
def RetLin (pg : Program) (t : Ty) (v : Val) (rf : Facts) (env : List (String × Binding)) : Prop :=
  ∀ s v' s', (ExceptT.run (conform t v)).run s = (.ok v', s') →
    FHolds pg rf (("result", ⟨none, some v'⟩) :: env)

theorem retLin_nil {pg : Program} {t : Ty} {v : Val} {env : List (String × Binding)} :
    RetLin pg t v [] env := fun _ _ _ _ => fholds_nil

/-- Evidence for a conformed return. For a retained invariant, its affected
    clauses were checked and each retained path has its source value. -/
def ReturnEnsuresEvidence (fc : PCx) (t : Ty) (v : Val) (env : List (String × Binding))
    (fs : Facts) (kv : Option Val) (st : AState) (a : AVal) (rf : Facts) : Prop :=
  proveEnsures fc fs kv st (some a) rf = .ok () ∨
    ∃ returned plan, returnInvariantPlan fc t returned = some plan ∧
      proveEnsuresFor fc (plan.affected ++ plan.others) fs kv st (some a) rf = .ok () ∧
      (∃ source, (env.lookup plan.param.name).bind (·.val) = some source) ∧
      ∀ f ∈ plan.copied, pathValA (("result", ⟨none, some v⟩) :: env) ("result", [f]) =
        pathValA env (plan.param.name, [f])

theorem knownRet_end {pg : Program} {fc : PCx} {envr : List (String × Binding)} {t : Ty} {v v' : Val}
    {st' : AState} {a' : AVal} {s s' : St} (h : ∀ s0 v' s1, (ExceptT.run (conform t v)).run s0 = (.ok v', s1) →
      ∃ fs kv rf, FHolds pg fs envr ∧ KnownRet t v kv ∧
        RetLin pg t v rf envr ∧ ReturnEnsuresEvidence fc t v' envr fs kv st' a' rf)
    (hc : (ExceptT.run (conform t v)).run s = (.ok v', s')) :
    ∃ fs kv rf, FHolds pg fs envr ∧ (∀ w, kv = some w → v' = w) ∧
      FHolds pg rf (("result", ⟨none, some v'⟩) :: envr) ∧ ReturnEnsuresEvidence fc t v' envr fs kv st' a' rf := by
  obtain ⟨fs, kv, rf, hF, hk, hR, hp⟩ := h s v' s' hc
  exact ⟨fs, kv, rf, hF, fun w hw => hk w hw s v' s' hc, hR s v' s' hc, hp⟩

/-- Binding a value to a type that keeps numbers (`Ty.numRen`) gives the value itself. -/
theorem conform_numRen_id {t : Ty} {u w : Val} {s1 s2 : St} (ht : t.numRen = true)
    (h : (ExceptT.run (conform t u)).run s1 = (.ok w, s2)) : w = u := by
  cases t <;> simp [Ty.numRen] at ht <;> cases u <;> unfold conform at h <;>
    (try split at h) <;> (try split at h) <;>
    simp_all [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run, raise, stuck,
      throw, throwThe, MonadExceptOf.throw]
  all_goals (first | (cases h; rfl) | (cases h))

/-- An atom that does not mention `x` has factors that do not (finding #875). -/
theorem mentionsA_factors {x : String} {a a1 a2 : Atom} (hd : mulDec a = some (a1, a2))
    (h : mentionsA x a = false) : mentionsA x a1 = false ∧ mentionsA x a2 = false := by
  obtain ⟨-, hc1, hc2, hm1, hm2, e1, e2⟩ := mulDec_some hd
  have hmu : isMulA a = true := by simp [isMulA, hd]
  have hx1 : a.1 ≠ x := mentionsA_fst h
  have hx2 : x ∉ a.2 := by intro hm; simp [mentionsA, hmu, hm] at h
  have hn1 : isMulA a1 = false := by simp [isMulA, hm1]
  have hn2 : isMulA a2 = false := by simp [isMulA, hm2]
  constructor
  · simp [mentionsA, hc1, hn1, e1, hx1]
  · have : a2.1 ≠ x := fun e => hx2 (e ▸ e2)
    simp [mentionsA, hc2, hn2, this]

/-- A valuation agreeing with a frame extended by `y` agrees with the frame on the atoms not
mentioning `y`: on the others it is taken from a valuation agreeing with the frame, and its
products are the products of its factors. -/
theorem agree_tail {pg : Program} {ρ ρ0 : Atom → Int} {env : List (String × Binding)} {y : String}
    {B : Binding} (hρ : PathAgree pg ρ ((y, B) :: env)) (h0 : PathAgree pg ρ0 env) :
    ∃ ρ', PathAgree pg ρ' env ∧ ∀ a, mentionsA y a = false → ρ' a = ρ a := by
  let c : Atom → Int := fun a => if mentionsA y a then ρ0 a else ρ a
  have hc : ∀ a, mentionsA y a = false → c a = ρ a := fun a ha => by simp [c, ha]
  have hvc : VarAgree c env ∧ CallAgree pg c env := by
    refine ⟨fun p a w m hp hpv hm => ?_, fun f ys vs k hpure hav hcv => ?_⟩
    · by_cases hma : mentionsA y a = true
      · simp only [c, hma, if_true]; exact h0.1 p a w m hp hpv hm
      · simp only [c, hma]
        have hne : a.1 ≠ y := by intro e; apply hma; simp [mentionsA, e]
        refine hρ.1 p a w m hp ?_ hm
        rw [pathVal_atom _ p a hp] at hpv ⊢
        obtain ⟨a1, a2⟩ := a
        simpa only [pathValA, List.lookup_cons, beq_false_of_ne hne] using hpv
    · by_cases hma : mentionsA y (f, callF :: ys) = true
      · simp only [c, hma, if_true]; exact h0.2.1 f ys vs k hpure hav hcv
      · simp only [c, hma]
        have hnc : ∀ z ∈ ys, argBase z ≠ y := by
          intro z hz
          exact mentionsA_args (a := (f, callF :: ys)) (by simpa using hma) (by simp [isCallA]) hz
        refine hρ.2.1 f ys vs k hpure ?_ hcv
        rw [← argVals_congr (pg := pg) (env' := (y, B) :: env) (fun z hz => lookup_cons_ne (hnc z hz))]
        exact hav
  refine ⟨withMuls c, withMuls_agree hvc.1 hvc.2, fun a ha => ?_⟩
  cases hd : mulDec a with
  | none => rw [withMuls_none hd]; exact hc a ha
  | some pr =>
    obtain ⟨a1, a2⟩ := pr
    obtain ⟨h1, h2⟩ := mentionsA_factors hd ha
    simp only [withMuls, hd, hc a1 h1, hc a2 h2]
    exact (hρ.2.2 a a1 a2 hd).symm

/-- The facts `retFacts` gives `return e` hold with `result` bound to the returned value: `e`
is linear over numbers and does not mention `result` (`agree_tail`), and binding the value to
a type that keeps numbers keeps it (`conform_numRen_id`). -/
theorem retLin_retNum {cx : Ctx} {n : Nat} {st : AState} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    (hcov : Covers st s.env) (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1)) :
    RetLin cx.prog t v (retFactsNum cx.prog st t e) s.env := by
  intro s0 v' s0' hc
  unfold retFactsNum
  split
  · rename_i ht
    split
    · rename_i l hl
      split
      · rename_i hg
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
        obtain ⟨hg, hm⟩ := hg
        have hw := conform_numRen_id ht hc
        subst hw
        have hgl : ∀ p ∈ l.ts, (isCallA p.1 || numA st p.1) = true := by
          simpa [guarded, List.all_eq_true] using hg
        obtain ⟨_, x, hx, ex⟩ := lin_val hcov hl h hgl
        intro ρ hρ
        obtain ⟨ρ0, hρ0, _⟩ := exists_agree (pg := cx.prog) hcov
        obtain ⟨ρ', hρ', hun⟩ := agree_tail hρ hρ0
        have hlx : l.eval ρ = x :=
          (eval_unmentioned (ρ := ρ) (ρ' := ρ') hun hm).symm.trans (ex _ hρ')
        have hr : ρ ("result", []) = x :=
          hρ.1 (.var "result") ("result", []) _ x rfl (by simp [pathVal]) hx
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> simp only [Lin.eval_sub, Lin.eval_atom, hlx, hr] <;> omega
      · intro _ _ f hf; simp at hf
    · intro _ _ f hf; simp at hf
  · intro _ _ f hf; simp at hf


end Core
