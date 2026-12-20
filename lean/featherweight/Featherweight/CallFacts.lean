/-
Featherweight Brava — a call's `ensure` at the binding of its result (findings #804, #756).

`callFacts` (Proof.lean) gives, at `x = f(y1, …, yn)` (a declaration or an assignment of a call
whose result has a numeric type), the facts of the callee's `ensure`, each taken true, renamed to
the caller: `result` to `x`, and each parameter whose argument is a caller variable `yi` and that
the callee's body neither assigns nor lends to `yi` (its number, or its length `count`).
`callFacts_sound`: whenever the call yields a value, the renamed facts hold of the frame in which
`x` holds it. The argument is the evaluation alone: the callee binds each parameter to its
argument (`bp_vals`), its body keeps every binding it does not assign or lend (`frameAt`), and
the call returns only after every `ensure` evaluated to `true` in the frame where `result` holds
the returned value (`ens_loop`), so the facts of each `ensure` hold there (`condF_ok`) and,
renamed, of the caller's frame (`renFacts_holds'`).
-/
import Featherweight.StmtT7

namespace Core

open Core.Proof Core.Proof.RelDom


private theorem retainedArgName_some {x y : String} {e : Expr}
    (h : retainedArgName x e = some y) : Proof.exprVar e = some y ∧ y ≠ x := by
  cases he : Proof.exprVar e with
  | none => simp [retainedArgName, he] at h
  | some z =>
    by_cases hz : z = x
    · simp [retainedArgName, he, hz] at h
    · have hy : z = y := by simpa [retainedArgName, he, hz] using h
      subst y
      exact ⟨rfl, hz⟩

private theorem retainedArgNames_no_self (x : String) (args : List Expr) :
    (args.map (retainedArgName x)).contains (some x) = false := by
  cases h : (args.map (retainedArgName x)).contains (some x)
  · rfl
  · obtain ⟨e, _, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    exact False.elim ((retainedArgName_some he).2 rfl)

private theorem retainedArgNames_source {x y : String} {args : List Expr} {i : Nat}
    (h : (args.map (retainedArgName x))[i]? = some (some y)) :
    (args.map Proof.exprVar)[i]? = some (some y) := by
  simp only [List.getElem?_map] at h ⊢
  cases he : args[i]? with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.map_some, Option.some.injEq] at h ⊢
    exact (retainedArgName_some h).1

/-- **A call's `ensure` at the binding of its result is sound** (findings #804, #756). A call
that yields `v0`: in a frame where `x` holds it (a number: `v = v0`) and every other name is as
before the call, the callee's `ensure` facts renamed by `callFacts` hold. -/
theorem callFacts_sound {cx : Ctx} {x : String} {e : Expr} {n : Nat} {s s1 : St} {v0 v : Val}
    {env' : List (String × Binding)}
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hvv : ∀ m, RelDom.numOf v0 = some m → v = v0) :
    FHolds cx.prog (callFacts cx.prog x e) env' := by
  cases e with
  | call f args => ?_
  | _ => exact fholds_nil
  simp only [callFacts]
  split
  · rename_i fn hfind
    split
    · rename_i t hres
      split
      · rename_i hc
        have htn : t.numRen = true := by simpa using hc
        have hnx := retainedArgNames_no_self x args
        -- the run of the call
        cases n with
        | zero => rw [evalExpr] at hrun; cases hrun
        | succ m =>
        rw [evalExpr] at hrun
        obtain ⟨fn', s2, hf, h⟩ := bind_ok hrun
        unfold findFn at hf
        rw [hfind] at hf
        cases hf
        split at h
        · obtain ⟨_, _, h0, _⟩ := bind_ok h
          cases h0
        obtain ⟨vs, s3, hargs, h⟩ := bind_ok h
        try dsimp only at h
        have hargv := evalArgs_vars m args _ s3 vs hargs
        obtain ⟨rp, s4, hcall, h⟩ := bind_ok h
        try dsimp only at h
        obtain ⟨r, fin⟩ := rp
        try simp only at h
        split at h
        · rename_i v'
          cases h
          cases m with
          | zero => rw [callFn] at hcall; cases hcall
          | succ j =>
          replace hcall := callFn_inner_ok hcall
          rw [frameCall_run] at hcall
          split at hcall
          · cases hcall
          have hA := congrArg Prod.fst hcall
          try simp only at hA
          obtain ⟨s5, hq⟩ := fst_ok hA
          unfold callInner at hq
          -- the parameters
          obtain ⟨_, s6, hbp, h1⟩ := bind_ok hq
          rw [bindParams_eq'] at hbp
          obtain ⟨_, s6', hfor, hpu⟩ := bind_ok hbp
          cases hpu
          obtain ⟨hnd6, -, hpar⟩ := bp_vals (fn.params.zip vs) _ _ _ (by simp [ND]) hfor
          have hpv : ParamVals fn vs s6.env := by
            intro i q va hq hva
            exact hpar (q, va) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hq, hva⟩))
          -- `require`
          obtain ⟨_, s7, hrq, h2⟩ := bind_ok h1
          have he7 := (ens_loop (k := j) (fun c u sa sb r h => by
            try dsimp only at h
            obtain ⟨w, s', h1, h2⟩ := bind_ok h
            split at h2
            · cases h2; have he := (eval_env cx j).1 c sa; rw [h1] at he; exact ⟨rfl, he, h1⟩
            · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0
            · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0) _ _ _ _ hrq).1
          -- the body
          obtain ⟨ex, s8, hat, h3⟩ := bind_ok h2
          rw [attempt_run'] at hat
          have hbody : (ExceptT.run (execBlock cx j fn.body)).run s7 = (ex, s8) := by
            have h1' := congrArg Prod.fst hat
            have h2' := congrArg Prod.snd hat
            simp only at h1' h2'
            injection h1' with h1'
            exact Prod.ext h1' h2'
          have hFr : Frame (assignedIn fn.body) s6.env s8.env := by
            have := (frameAt cx j).block (assignedIn fn.body) fn.body (fun _ h => h) s6.env s7
              (by show Frame _ s6.env s7.env; rw [he7]; exact Frame.refl _ hnd6)
            rw [hbody] at this
            cases ex <;> exact this
          -- the result
          cases ex with
          | ok u =>
              simp only [hres] at h3
              first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0)
          | error sg =>
            cases sg with
            | ret u =>
                simp only [hres] at h3
                obtain ⟨v'', s10, hcf, hm2⟩ := bind_ok h3
                have hs10 := stpres_ok (conform_st t u) hcf
                rw [hs10] at hm2
                obtain ⟨_, s11, hcp, hm3⟩ := bind_ok hm2
                have hs11 := stpres_ok (checkPos_stp t v'') hcp
                rw [hs11] at hm3
                have hconf : ConfOK t u v'' := ⟨_, _, hcf⟩
                try simp only [pure_bind] at hm3
                obtain ⟨_, s12, hd, h5⟩ := bind_ok hm3
                obtain ⟨hrn, he12⟩ := declare_run hd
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
                -- the facts
                exact ens_facts_hold (.inl htn) hnx hl hx hvv
                  (fun i y h => hargv i y (retainedArgNames_source h)) hpv hFr hconf
                  (fun c hc => by
                    obtain ⟨sa, sb, h1, h2⟩ := hensT c hc
                    exact ⟨sa, sb, h1.trans he12, h2⟩)
            | _ => first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0) | (simp only [hres] at h3; cases h3)
        · cases h
      · exact fholds_nil
    · exact fholds_nil
  · exact fholds_nil

/-- A call's `ensure` at the binding of a list result held identically (finding #996). -/
theorem lenCallFacts_sound {cx : Ctx} {x : String} {tx : Ty} {e : Expr} {n : Nat} {s s1 : St} {v0 v : Val}
    {env' : List (String × Binding)}
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hconfX : ConfOK tx v0 v) :
    FHolds cx.prog (lenCallFacts cx.prog x tx e) env' := by
  cases e with
  | call f args => ?_
  | _ => exact fholds_nil
  simp only [lenCallFacts]
  split
  · rename_i fn hfind
    split
    · rename_i t hres
      split
      · rename_i hc
        obtain ⟨hlt, hcx⟩ : (t.lenRen = true ∨ (t.confId = true ∧ t.numRen = false)) ∧
            tx.confId = true := by simpa using hc
        have hnx := retainedArgNames_no_self x args
        have hv0 : v = v0 := conf_id hcx hconfX
        -- the run of the call
        cases n with
        | zero => rw [evalExpr] at hrun; cases hrun
        | succ m =>
        rw [evalExpr] at hrun
        obtain ⟨fn', s2, hf, h⟩ := bind_ok hrun
        unfold findFn at hf
        rw [hfind] at hf
        cases hf
        split at h
        · obtain ⟨_, _, h0, _⟩ := bind_ok h
          cases h0
        obtain ⟨vs, s3, hargs, h⟩ := bind_ok h
        try dsimp only at h
        have hargv := evalArgs_vars m args _ s3 vs hargs
        obtain ⟨rp, s4, hcall, h⟩ := bind_ok h
        try dsimp only at h
        obtain ⟨r, fin⟩ := rp
        try simp only at h
        split at h
        · rename_i v'
          cases h
          cases m with
          | zero => rw [callFn] at hcall; cases hcall
          | succ j =>
          replace hcall := callFn_inner_ok hcall
          rw [frameCall_run] at hcall
          split at hcall
          · cases hcall
          have hA := congrArg Prod.fst hcall
          try simp only at hA
          obtain ⟨s5, hq⟩ := fst_ok hA
          unfold callInner at hq
          -- the parameters
          obtain ⟨_, s6, hbp, h1⟩ := bind_ok hq
          rw [bindParams_eq'] at hbp
          obtain ⟨_, s6', hfor, hpu⟩ := bind_ok hbp
          cases hpu
          obtain ⟨hnd6, -, hpar⟩ := bp_vals (fn.params.zip vs) _ _ _ (by simp [ND]) hfor
          have hpv : ParamVals fn vs s6.env := by
            intro i q va hq hva
            exact hpar (q, va) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hq, hva⟩))
          -- `require`
          obtain ⟨_, s7, hrq, h2⟩ := bind_ok h1
          have he7 := (ens_loop (k := j) (fun c u sa sb r h => by
            try dsimp only at h
            obtain ⟨w, s', h1, h2⟩ := bind_ok h
            split at h2
            · cases h2; have he := (eval_env cx j).1 c sa; rw [h1] at he; exact ⟨rfl, he, h1⟩
            · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0
            · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0) _ _ _ _ hrq).1
          -- the body
          obtain ⟨ex, s8, hat, h3⟩ := bind_ok h2
          rw [attempt_run'] at hat
          have hbody : (ExceptT.run (execBlock cx j fn.body)).run s7 = (ex, s8) := by
            have h1' := congrArg Prod.fst hat
            have h2' := congrArg Prod.snd hat
            simp only at h1' h2'
            injection h1' with h1'
            exact Prod.ext h1' h2'
          have hFr : Frame (assignedIn fn.body) s6.env s8.env := by
            have := (frameAt cx j).block (assignedIn fn.body) fn.body (fun _ h => h) s6.env s7
              (by show Frame _ s6.env s7.env; rw [he7]; exact Frame.refl _ hnd6)
            rw [hbody] at this
            cases ex <;> exact this
          -- the result
          cases ex with
          | ok u =>
              simp only [hres] at h3
              first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0)
          | error sg =>
            cases sg with
            | ret u =>
                simp only [hres] at h3
                obtain ⟨v'', s10, hcf, hm2⟩ := bind_ok h3
                have hs10 := stpres_ok (conform_st t u) hcf
                rw [hs10] at hm2
                obtain ⟨_, s11, hcp, hm3⟩ := bind_ok hm2
                have hs11 := stpres_ok (checkPos_stp t v'') hcp
                rw [hs11] at hm3
                have hconf : ConfOK t u v'' := ⟨_, _, hcf⟩
                try simp only [pure_bind] at hm3
                obtain ⟨_, s12, hd, h5⟩ := bind_ok hm3
                obtain ⟨hrn, he12⟩ := declare_run hd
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
                -- the facts
                exact ens_facts_hold (.inr (hlt.imp (fun h => ⟨h, hv0⟩) (fun h => ⟨h.1, hv0⟩))) hnx hl hx (fun _ _ => hv0)
                  (fun i y h => hargv i y (retainedArgNames_source h)) hpv hFr hconf
                  (fun c hc => by
                    obtain ⟨sa, sb, h1, h2⟩ := hensT c hc
                    exact ⟨sa, sb, h1.trans he12, h2⟩)
            | _ => first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0) | (simp only [hres] at h3; cases h3)
        · cases h
      · exact fholds_nil
    · exact fholds_nil
  · exact fholds_nil

namespace Proof.RelDom

/-- After `x` is bound to the value of `e` (a declaration of a fresh `x`, an assignment to `x`),
the facts `eqFactsC` adds and those `kill` keeps hold (`fholds_eq`, `callFacts_sound`). -/
theorem eqFactsC_sound {cx : Ctx} {fc : PCx} {st : AState} {fs : Facts} {x : String} {e : Expr} {a : AVal}
    {n : Nat} {s s1 : St} {v0 v : Val} {env' : List (String × Binding)} (hcov : Covers st s.env)
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hca : Conc a v0) (hvv : ∀ m, numOf v0 = some m → v = v0)
    (hf : FHolds cx.prog fs s.env) (hP : fc.prog = cx.prog) : FHolds cx.prog (eqFactsC fc x e a ++ kill x fs) env' := by
  unfold eqFactsC
  split
  · have h1 := fholds_eq hcov hl hx hrun hca hvv hf
    have h2 := callFacts_sound (cx := cx) hl hx hrun hvv
    intro ρ hρ g hg
    rw [hP] at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact h1 ρ hρ g (List.mem_append_left _ hg)
      · exact h2 ρ hρ g hg
    · exact h1 ρ hρ g (List.mem_append_right _ hg)
  · exact fholds_append fholds_nil (fholds_kill hcov hl hf)

/-- After binding `x` of a list or string type to the variable `y`, `count(x) = count(y)`: the
binding keeps the length (`conf_len`, finding #996). -/
theorem fholds_lenEq {cx : Ctx} {x : String} {t : Ty} {e : Expr} {n : Nat} {s s1 : St} {v0 v : Val}
    {env' : List (String × Binding)}
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hconf : ConfOK t v0 v) :
    FHolds cx.prog (lenEqFacts x t e) env' := by
  cases e with
  | var y =>
    show FHolds cx.prog (if (t.lenRen && y != x) = true then
        [(Lin.atom (x, [countF])).sub (Lin.atom (y, [countF])),
          Lin.scale (-1) ((Lin.atom (x, [countF])).sub (Lin.atom (y, [countF])))] else []) env'
    by_cases hc : (t.lenRen && y != x) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨ht, hyx⟩ := hc
      cases n with
      | zero => rw [evalExpr] at hrun; cases hrun
      | succ m =>
      rw [evalExpr] at hrun
      obtain ⟨_, hy⟩ := readVar_okv hrun
      have hconf' : ConfOK t v0 v := hconf
      have hlen := conf_len ht hconf'
      obtain ⟨L, hL⟩ : ∃ L, stepV (some v) countF = some (.int L) := by
        obtain ⟨ls, rfl⟩ := conf_lenshape ht hconf'
        exact ⟨ls.length, by simp [stepV]⟩
      intro ρ hρ
      have h1 : ρ (x, [countF]) = L :=
        hρ.1 (.prim .count [.var x]) (x, [countF]) (.int L) L rfl
          (by simp only [pathVal]; rw [hx]; exact hL) rfl
      have h2 : ρ (y, [countF]) = L :=
        hρ.1 (.prim .count [.var y]) (y, [countF]) (.int L) L rfl
          (by simp only [pathVal]; rw [hl y hyx, hy, ← hlen]; exact hL) rfl
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp [Lin.eval_sub, Lin.eval_atom, h1, h2]
      · simp [Lin.eval_scale, Lin.eval_sub, Lin.eval_atom, h1, h2]
    · rw [if_neg hc]; exact fholds_nil
  | _ => exact fholds_nil

/-- `append(y, w)` evaluates to `y`'s list one element longer (the twin of
`StmtProof.eval_append_length`, which comes after this file). -/
theorem eval_append_len0 {cx : Ctx} {m : Nat} {y : String} {w : Expr} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx m (.prim .append [.var y, w]))).run s = (.ok v, s')) :
    ∃ b vs vs', s.env.lookup y = some b ∧ b.val = some (.list vs) ∧ v = .list vs' ∧
      vs'.length = vs.length + 1 := by
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr_prim (by decide) (by decide)] at h
      obtain ⟨vs, s3, hargs, hp⟩ := bind_ok h
      obtain ⟨va, vw, rfl, ⟨_, _, s1, s2, he, hrun⟩, _⟩ := two_args hargs
      obtain ⟨b, hb, hbv⟩ := eval_var_lookup hrun
      rw [he] at hb
      cases va with
      | list xs =>
          simp only [evalPrim, grown, run_pure, run_throw, stuck, raise] at hp
          split at hp
          · cases hp; exact ⟨b, xs, _, hb, hbv, rfl, by simp⟩
          · cases hp
      | _ => simp only [evalPrim, run_pure, run_throw, stuck, raise] at hp <;> cases hp

/-- After `result` is bound to `append(y, w)` of a list or string type, `count(result) = count(y) + 1`
(finding #1357): `append` lengthens by one (`eval_append_len0`) and binding keeps the length
(`conf_len`). -/
theorem fholds_appLen {cx : Ctx} {t : Ty} {y : String} {w : Expr} {n : Nat} {s s1 : St} {v0 v : Val}
    {env' : List (String × Binding)}
    (hl : ∀ z, z ≠ "result" → env'.lookup z = s.env.lookup z)
    (hx : (env'.lookup "result").bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n (.prim .append [.var y, w]))).run s = (.ok v0, s1))
    (hconf : ConfOK t v0 v) (ht : t.lenRen = true) (hyx : y ≠ "result") :
    FHolds cx.prog
      [((Lin.atom ("result", [countF])).sub (Lin.atom (y, [countF]))).add (Lin.const (-1)),
       (((Lin.atom ("result", [countF])).sub (Lin.atom (y, [countF]))).scale (-1)).add (Lin.const 1)] env' := by
  obtain ⟨b, vs, vs', hb, hbv, rfl, hlen⟩ := eval_append_len0 hrun
  have hlc := conf_len ht hconf
  have hL2 : stepV (some v) countF = some (.int (vs'.length : Int)) := by
    rw [hlc]; simp [stepV]
  intro ρ hρ
  have h1 : ρ ("result", [countF]) = (vs'.length : Int) :=
    hρ.1 (.prim .count [.var "result"]) ("result", [countF]) (.int (vs'.length : Int)) (vs'.length : Int) rfl
      (by simp only [pathVal]; rw [hx]; exact hL2) rfl
  have h2 : ρ (y, [countF]) = (vs.length : Int) :=
    hρ.1 (.prim .count [.var y]) (y, [countF]) (.int (vs.length : Int)) (vs.length : Int) rfl
      (by simp only [pathVal]; rw [hl y hyx, hb]; simp [hbv, stepV]) rfl
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_atom, Lin.eval_const, h1, h2]; omega
  · simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_sub, Lin.eval_atom, Lin.eval_const, h1, h2]; omega

/-- Sums of two facts that hold hold (`elimSteps`). -/
theorem fholds_elimStep1 {pg : Program} {ds fs : Facts} {env : List (String × Binding)}
    (hd : FHolds pg ds env) (hf : FHolds pg fs env) : FHolds pg (elimStep1 ds fs) env := by
  intro ρ hρ g hg
  unfold elimStep1 at hg
  obtain ⟨d, hdm, hm⟩ := List.mem_flatMap.mp hg
  obtain ⟨f, hfm, he⟩ := List.mem_filterMap.mp hm
  exact elimPair_sound he (hd ρ hρ d hdm) (hf ρ hρ f hfm)

theorem fholds_elimSteps {pg : Program} {ds fs : Facts} {env : List (String × Binding)}
    (hd : FHolds pg ds env) (hf : FHolds pg fs env) : FHolds pg (elimSteps ds fs) env := by
  have h1 := fholds_elimStep1 hd hf
  have h2 := fholds_elimStep1 h1 hf
  intro ρ hρ g hg
  unfold elimSteps at hg
  have hg' := List.mem_of_mem_take hg
  rcases List.mem_append.mp hg' with h | h
  · exact h1 ρ hρ g h
  · exact h2 ρ hρ g h

end Proof.RelDom

/-- Each field a record expression names is evaluated, from a state with the same bindings, to the
value the record holds under that name (the first of it, finding #995). -/
theorem evalFields_lookup {cx : Ctx} : ∀ (k : Nat) (fes : List (String × Expr)) (s s' : St)
    (fvs : List (String × Val)), (ExceptT.run (evalFields cx k fes)).run s = (.ok fvs, s') →
    ∀ f e, fes.lookup f = some e → ∃ j s2 s3 u, (ExceptT.run (evalExpr cx j e)).run s2 = (.ok u, s3) ∧
      s2.env = s.env ∧ fvs.lookup f = some u
  | 0, _, s, s', fvs, h => by unfold evalFields at h; cases h
  | _ + 1, [], s, s', fvs, _ => by intro f e he; simp at he
  | k + 1, (g, e0) :: fes, s, s', fvs, h => by
      rw [evalFields] at h
      obtain ⟨u0, s2, h0, h⟩ := bind_ok h
      obtain ⟨fvs', s3, h1, h⟩ := bind_ok h
      cases h
      have e2 : s2.env = s.env := RelDom.env_of_eval h0
      intro f e he
      by_cases hfg : f = g
      · subst hfg
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at he
        subst he
        exact ⟨k, s, s2, u0, h0, rfl, by simp⟩
      · have hb : (f == g) = false := by simpa using hfg
        simp only [List.lookup_cons, hb] at he
        obtain ⟨j, s4, s5, u, hu, henv, hl⟩ := evalFields_lookup k fes s2 _ fvs' h1 f e he
        exact ⟨j, s4, s5, u, hu, henv.trans e2, by simp [List.lookup_cons, hb, hl]⟩

theorem atomOf_foldl (P : List String) (hP : ∀ f ∈ P, okStep f = true) :
    ∀ (e : Expr) (a : Atom), atomOf e = some a →
      atomOf (P.foldl (fun e f => .field e f) e) = some (a.1, a.2 ++ P) := by
  induction P with
  | nil => intro e a h; simp [h]
  | cons f P ih =>
      intro e a h
      have hf : okStep f = true := hP f (List.mem_cons_self ..)
      simp only [okStep, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
      have h1 : atomOf (.field e f) = some (a.1, a.2 ++ [f]) := by
        simp [atomOf, h, hf.1.1.1, hf.1.1.2, hf.1.2, hf.2]
      have := ih (fun g hg => hP g (List.mem_cons_of_mem _ hg)) _ _ h1
      simpa [List.append_assoc] using this

/-- Evaluation and conformance identify the value of a constructed field. -/
theorem retField_eval {cx : Ctx} (depth : Nat) :
    ∀ {n : Nat} {t : Ty} {e : Expr} {s s1 s0 s0' : St} {v v' : Val}
      {path : List String} {tf : Ty} {field : Expr},
      (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1) →
      (ExceptT.run (conform t v)).run s0 = (.ok v', s0') →
      (path, tf, field) ∈ retFieldsAt depth t e → tf.confId = true →
      (∀ f ∈ path, okStep f = true) ∧
        ∃ k s2 s3 u, (ExceptT.run (evalExpr cx k field)).run s2 = (.ok u, s3) ∧
          s2.env = s.env ∧ path.foldl stepV (some v') = some u := by
  induction depth with
  | zero => intro n t e s s1 s0 s0' v v' path tf field he hc hm hi; simp [retFieldsAt] at hm
  | succ depth ih =>
    intro n t e s s1 s0 s0' v v' path tf field he hc hm hid
    unfold retFieldsAt at hm
    split at hm
    · rename_i k tn fts nm fes hk
      cases hk
      cases n with
      | zero => rw [evalExpr] at he; cases he
      | succ n =>
        rw [evalExpr] at he
        obtain ⟨fvs, se, hfe, he⟩ := bind_ok he
        cases he
        unfold conform at hc
        split at hc
        · simp only [map_eq_pure_bind] at hc
          obtain ⟨fvs', sc, hcf, hc⟩ := bind_ok hc
          cases hc
          simp only [List.mem_flatMap] at hm
          obtain ⟨ft, _, hm⟩ := hm
          by_cases hf : okStep ft.1 = true
          · cases ht : fts.lookup ft.1 with
            | none => simp [hf, ht] at hm
            | some t0 =>
              cases hx : fes.lookup ft.1 with
              | none => simp [hf, ht, hx] at hm
              | some e0 =>
                simp only [hf, Bool.not_true, Bool.false_eq_true, if_false, ht, hx, List.mem_cons, List.mem_map] at hm
                obtain ⟨j, s4, s5, u, hu, henv, hfu⟩ := evalFields_lookup n fes s _ fvs hfe _ _ hx
                obtain ⟨v0, w0, hv0, hw0, cs, cs', hconf⟩ :=
                  conformFields_lookup fts fvs fvs' _ _ ft.1 _ hcf ht
                rw [hfu] at hv0
                cases hv0
                rcases hm with hm | ⟨⟨q, tq, eq⟩, hq, hm⟩
                · cases hm
                  exact ⟨by simpa, j, s4, s5, u, hu, henv,
                    by simp [stepV, hw0, conform_id tf u w0 cs cs' hid hconf]⟩
                · cases hm
                  obtain ⟨hqk, n', s6, s7, z, hz, hn, hzp⟩ := ih hu hconf hq hid
                  refine ⟨?_, n', s6, s7, z, hz, hn.trans henv, ?_⟩
                  · intro f hm
                    rcases List.mem_cons.mp hm with rfl | hqf
                    · exact hf
                    · exact hqk f hqf
                  · simpa [stepV, hw0] using hzp
          · simp [hf] at hm
        · cases hc
    · simp at hm

/-- Relations of constructed record fields hold with `result` bound to the
conformed return value. -/
theorem retLin_retRec {cx : Ctx} {n : Nat} {st : AState} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    (hcov : Covers st s.env) (he : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1)) :
    RetLin cx.prog t v (retFactsRec cx.prog st t e) s.env := by
  intro s0 v' s0' hc ρ hρ g hg
  simp only [retFactsRec, List.mem_flatMap] at hg
  obtain ⟨⟨path, tf, field⟩, hm, hg⟩ := hg
  cases hl : linOf cx.prog field with
  | none => simp [hl] at hg
  | some l =>
    simp only [hl] at hg
    split at hg
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨⟨hci, hguard⟩, hnom⟩ := hcond
      obtain ⟨hpath, j, s2, s3, u, hu, henv, hproj⟩ := retField_eval 2 he hc hm hci
      have hgl : ∀ p ∈ l.ts, (isCallA p.1 || numA st p.1) = true := by
        simpa [guarded, List.all_eq_true] using hguard
      obtain ⟨_, x, hx, ex⟩ := lin_val (henv ▸ hcov) hl hu hgl
      obtain ⟨ρ0, hρ0, _⟩ := exists_agree (pg := cx.prog) hcov
      obtain ⟨ρ', hρ', hun⟩ := agree_tail hρ hρ0
      have hlx : l.eval ρ = x :=
        (eval_unmentioned (ρ := ρ) (ρ' := ρ') hun hnom).symm.trans (ex _ (henv ▸ hρ'))
      let pr : Expr := path.foldl Expr.field (.var "result")
      have hat : atomOf pr = some ("result", path) := by
        simpa [pr] using atomOf_foldl path hpath (.var "result") ("result", []) (by simp [atomOf])
      have hpv : RelDom.pathVal (("result", ⟨none, some v'⟩) :: s.env) pr = some u := by
        rw [pathVal_atom _ _ _ hat]
        simpa [pathValA] using hproj
      have hr : ρ ("result", path) = x := hρ.1 _ _ u x hat hpv hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp only [Lin.eval_sub, Lin.eval_atom, hlx, hr] <;> omega
    · simp at hg

theorem splitMul_none (P : List String) (h : ∀ f ∈ P, f ≠ mulF) : splitMul P = none := by
  induction P with
  | nil => rfl
  | cons f P ih =>
      have : f ≠ mulF := h f (List.mem_cons_self ..)
      simp [splitMul, this, ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]

theorem evals_pathOf {cx : Ctx} {env : List (String × Binding)} :
    ∀ (e : Expr) (x : String) (Q : List String) (u : Val), pathOf e = some (x, Q) → Evals cx env e u →
      pathValA env (x, Q) = some u
  | .var y, x, Q, u, h, he => by
      simp only [pathOf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨b, hb, hbv⟩ := Evals.var he
      simp [pathValA, hb, hbv]
  | .field r f, x, Q, u, h, he => by
      cases hr : pathOf r with
      | none => simp [pathOf, hr] at h
      | some xq =>
        simp only [pathOf, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨nm, fvs, hr', hl⟩ := Evals.field he
        have ih := evals_pathOf r xq.1 xq.2 _ hr hr'
        simp only [pathValA, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
        rw [ih]; simp [stepV, hl]
  | .val _, _, _, _, h, _ => by simp [pathOf] at h
  | .prim .. , _, _, _, h, _ => by simp [pathOf] at h
  | .record .., _, _, _, h, _ => by simp [pathOf] at h
  | .inject .., _, _, _, h, _ => by simp [pathOf] at h
  | .call .., _, _, _, h, _ => by simp [pathOf] at h


theorem retLin_retNest {cx : Ctx} {n : Nat} {st : AState} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    (hcov : Covers st s.env) (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1)) :
    RetLin cx.prog t v (retFactsNest st t e) s.env := by
  intro s0 v' s0' hc
  unfold retFactsNest
  split
  · rename_i nm fes
    split
    · rename_i tn fts
      cases n with
      | zero => rw [evalExpr] at h; cases h
      | succ n =>
      rw [evalExpr] at h
      obtain ⟨fvs, s2, hfe, h⟩ := bind_ok h
      cases h
      unfold conform at hc
      split at hc
      · simp only [map_eq_pure_bind] at hc
        obtain ⟨fvs', s3, hcf, hc⟩ := bind_ok hc
        cases hc
        intro ρ hρ g hg
        simp only [List.mem_flatMap] at hg
        obtain ⟨ft, -, hg⟩ := hg
        split at hg
        · rename_i gnm gs src hlt hle
          split at hg
          · rename_i x Q hpo
            simp only [List.mem_flatMap] at hg
            obtain ⟨P, -, hg⟩ := hg
            split at hg
            · rename_i t' hat
              split at hg
              · rename_i hcond
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hcond
                obtain ⟨⟨⟨⟨⟨hx, hft⟩, hct⟩, hP⟩, hQ⟩, hn⟩ := hcond
                have hP' : ∀ g ∈ P, okStep g = true := hP
                have hQ' : ∀ g ∈ Q, okStep g = true := hQ
                obtain ⟨j, s4, s5, u, hu, henv, hfu⟩ := evalFields_lookup n fes s _ fvs hfe _ _ hle
                obtain ⟨v0, w0, hv0, hw0, cs, cs', hconf⟩ :=
                  conformFields_lookup fts fvs fvs' _ _ ft.1 _ hcf hlt
                rw [hfu] at hv0
                have huv : v0 = u := (Option.some.inj hv0).symm
                subst huv
                obtain ⟨v1, w1, hv1, hw1, s6, s7, hc1⟩ :=
                  conf_path P (.record gnm gs) t' v0 w0 ⟨cs, cs', hconf⟩ hat
                have hw : w1 = v1 := conform_id t' v1 w1 s6 s7 hct hc1
                subst hw
                -- the source path
                have hsrc : pathValA s.env (x, Q) = some v0 :=
                  evals_pathOf src x Q v0 hpo ⟨j, s4, s5, henv, hu⟩
                have hpa : pathValA s.env (x, Q ++ P) = some w1 := by
                  simp only [pathValA, List.foldl_append] at hsrc ⊢
                  rw [hsrc]; exact hv1
                have hpr : pathValA (("result", ⟨none, some (.record tn fvs')⟩) :: s.env) ("result", ft.1 :: P)
                    = some w1 := by
                  simp only [pathValA, List.lookup_cons, beq_self_eq_true, Option.bind_some,
                    List.foldl_cons]
                  simp [stepV, hw0, hw1]
                have hnc : ∀ g ∈ Q ++ P, g ≠ callF ∧ g ≠ mulF := by
                  intro g hg
                  have hg' : okStep g = true := by
                    rcases List.mem_append.mp hg with h1 | h1
                    · exact hQ' g h1
                    · exact hP' g h1
                  simp only [okStep, Bool.and_eq_true, bne_iff_ne, ne_eq] at hg'
                  exact ⟨hg'.1.1.1, hg'.1.1.2⟩
                have hcall : isCallA (x, Q ++ P) = false := by
                  simp only [isCallA]
                  cases hQP : Q ++ P with
                  | nil => rfl
                  | cons g R =>
                      have := (hnc g (by rw [hQP]; exact List.mem_cons_self ..)).1
                      simpa using this
                have hmul : mulDec (x, Q ++ P) = none := by
                  simp [mulDec, splitMul_none _ (fun g hg => (hnc g hg).2)]
                have hna : NumAtoms s.env (Lin.atom (x, Q ++ P)) :=
                  numAtoms_of_guarded hcov (l := Lin.atom (x, Q ++ P)) (by
                    intro p hp
                    simp only [Lin.atom, List.mem_singleton] at hp
                    subst hp
                    simpa using Or.inr hn)
                have hnum : NumPath s.env (x, Q ++ P) :=
                  numAtom_plain hmul (hna ((x, Q ++ P), 1) (by simp [Lin.atom]) hcall)
                obtain ⟨m, hm⟩ := hnum w1 hpa
                have hftk : okStep ft.1 = true := hft
                have ey : atomOf ((Q ++ P).foldl (fun e f => .field e f) (.var x)) = some (x, Q ++ P) := by
                  have hQP : ∀ g ∈ Q ++ P, okStep g = true := by
                    intro g hg
                    rcases List.mem_append.mp hg with h1 | h1
                    · exact hQ' g h1
                    · exact hP' g h1
                  simpa using atomOf_foldl (Q ++ P) hQP (.var x) (x, []) (by simp [atomOf])
                have er : atomOf ((ft.1 :: P).foldl (fun e f => .field e f) (.var "result")) =
                    some ("result", ft.1 :: P) := by
                  have hQP : ∀ g ∈ ft.1 :: P, okStep g = true := by
                    intro g hg
                    rcases List.mem_cons.mp hg with h1 | h1
                    · rw [h1]; exact hftk
                    · exact hP' g h1
                  simpa using atomOf_foldl (ft.1 :: P) hQP (.var "result") ("result", []) (by simp [atomOf])
                have r1 : ρ (x, Q ++ P) = m := by
                  refine hρ.1 _ _ w1 m ey ?_ hm
                  rw [pathVal_atom _ _ _ ey]
                  have hxr : x ≠ "result" := by simpa using hx
                  simp only [pathValA, List.lookup_cons, beq_false_of_ne hxr] at hpa ⊢
                  exact hpa
                have r2 : ρ ("result", ft.1 :: P) = m := by
                  refine hρ.1 _ _ w1 m er ?_ hm
                  rw [pathVal_atom _ _ _ er]; exact hpr
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl <;> simp only [Lin.eval_sub, Lin.eval_atom, r1, r2] <;> omega
              · simp at hg
            · simp at hg
          · simp at hg
        · simp at hg
      · cases hc
    · intro _ _ f hf; simp at hf
  · intro _ _ f hf; simp at hf


/-- The facts `retFactsQuot` gives `return quotient(y, c)` hold with `result` bound to the returned
value: binding keeps the number (`conform_numRen_id`), and the bounds of the Euclidean quotient are
those of a declaration `x = quotient(y, c)` (`fholds_quot`, finding #909). -/
theorem retLin_retQuot {cx : Ctx} {n : Nat} {st : AState} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    (hcov : Covers st s.env) (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1)) :
    RetLin cx.prog t v (retFactsQuot cx.prog t e) s.env := by
  intro s0 v' s0' hc
  unfold retFactsQuot
  split
  · rename_i ht
    have hw := conform_numRen_id ht hc
    exact RelDom.fholds_quot (cx := cx) hcov (fun z hz => RelDom.lookup_cons_ne hz) (by simp) h
      (fun _ _ => hw)
  · exact RelDom.fholds_nil

/-- The facts `retFacts` gives `return e` hold with `result` bound to the returned value: a
number's (`retLin_retNum`), a list's length (`fholds_lenEq`, finding #996) and the `ensure` of
the call `e` (`lenCallFacts_sound`, finding #1353). -/
theorem retLin_ret {cx : Ctx} {n : Nat} {st : AState} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    (hcov : Covers st s.env) (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1)) :
    RetLin cx.prog t v (retFacts cx.prog st t e) s.env := by
  intro s0 v' s0' hc
  unfold retFacts
  refine RelDom.fholds_append (RelDom.fholds_append (RelDom.fholds_append (RelDom.fholds_append
    (RelDom.fholds_append (retLin_retNum hcov h s0 v' s0' hc) (retLin_retQuot hcov h s0 v' s0' hc)) ?_)
    (retLin_retRec hcov h s0 v' s0' hc))
    (retLin_retNest hcov h s0 v' s0' hc))
    (lenCallFacts_sound (cx := cx) (x := "result") (fun z hz => RelDom.lookup_cons_ne hz) (by simp) h ⟨s0, s0', hc⟩)
  unfold retFactsLen
  split
  · split
    · exact RelDom.fholds_nil
    · exact RelDom.fholds_lenEq (cx := cx) (fun z hz => RelDom.lookup_cons_ne hz) (by simp) h ⟨s0, s0', hc⟩
  · split
    · exact RelDom.fholds_nil
    · split
      · rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        exact RelDom.fholds_appLen (cx := cx) (fun z hz => RelDom.lookup_cons_ne hz) (by simp) h ⟨s0, s0', hc⟩
          hcond.1 hcond.2
      · exact RelDom.fholds_nil
  · exact RelDom.fholds_nil

/-- An unchanged projected group gives the same number at each of its numeric
paths before and after the binding. -/
theorem projectAtom_sound {cx : Ctx} {s s1 : St} {n : Nat} {x y field : String} {t : Ty}
    {v0 v : Val} {env' : List (String × Binding)} {ρ : Atom → Int}
    (hxy : x ≠ y) (ht : t.confId = true)
    (hl : ∀ z, z ≠ x → env'.lookup z = s.env.lookup z)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (he : (ExceptT.run (evalExpr cx n (.field (.var y) field))).run s = (.ok v0, s1))
    (hc : ConfOK t v0 v) (hρ : PathAgree cx.prog ρ env') (a : Atom) :
    ρ (projectAtom x y field t a) = ρ a := by
  obtain ⟨z, q⟩ := a
  cases q with
  | nil => rfl
  | cons g path =>
    simp only [projectAtom]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_eq_true] at h
      obtain ⟨⟨⟨hz, hg'⟩, hg, hp⟩, hnum⟩ := h
      subst z
      subst g
      cases hty : t.atPath path with
      | none => simp [hty] at hnum
      | some tf =>
        simp only [hty, Option.map_some, Option.some.injEq] at hnum
        obtain ⟨u, u', hu, hu', hcf⟩ := conf_path path t tf v0 v hc hty
        have heq : v = v0 := conf_id ht hc
        have hv : path.foldl stepV (some v) = some u := heq.symm ▸ hu
        have huu : u' = u := Option.some.inj (hu'.symm.trans hv)
        obtain ⟨m, hm⟩ := conf_numeric hnum hcf
        rw [huu] at hm
        have hy : pathValA s.env (y, field :: []) = some v0 :=
          evals_pathOf (.field (.var y) field) y [field] v0 rfl ⟨n, s, s1, rfl, he⟩
        have hsrc : pathValA env' (y, field :: path) = some u := by
          simp only [pathValA, List.foldl_cons, List.foldl_nil] at hy ⊢
          rw [hl y hxy.symm, hy]
          exact hu
        have hdst : pathValA env' (x, path) = some u := by simp only [pathValA, hx]; exact hv
        have hpsrc : ∀ j ∈ field :: path, okStep j = true := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hg
          · exact hp j hj
        have hsa : atomOf ((field :: path).foldl Expr.field (.var y)) = some (y, field :: path) := by
          simpa using atomOf_foldl (field :: path) hpsrc (.var y) (y, []) (by simp [atomOf])
        have hda : atomOf (path.foldl Expr.field (.var x)) = some (x, path) := by
          simpa using atomOf_foldl path hp (.var x) (x, []) (by simp [atomOf])
        exact (hρ.1 _ _ u m hda (by rwa [pathVal_atom _ _ _ hda]) hm).trans
          (hρ.1 _ _ u m hsa (by rwa [pathVal_atom _ _ _ hsa]) hm).symm
    · rfl

theorem sumT_project (ρ : Atom → Int) (project : Atom → Atom)
    (h : ∀ a, ρ (project a) = ρ a) : ∀ ts : Terms,
    sumT ρ (ts.map fun z => (project z.1, z.2)) = sumT ρ ts
  | [] => rfl
  | (a, k) :: ts => by simp [sumT, h, sumT_project ρ project h ts]

theorem projectionFacts_sound {cx : Ctx} {s s1 : St} {n : Nat} {x : String} {t : Ty} {e : Expr}
    {v0 v : Val} {env' : List (String × Binding)} {fs : Facts}
    (hl : ∀ z, z ≠ x → env'.lookup z = s.env.lookup z)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (he : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hc : ConfOK t v0 v) (hF : FHolds cx.prog fs env') :
    FHolds cx.prog (projectionFacts x t e fs) env' := by
  intro ρ hρ f hf
  unfold projectionFacts at hf
  split at hf
  · rename_i tn fts e' field ht' he'
    cases ht'
    cases he'
    split at hf
    · rename_i hp
      simp only [Bool.and_eq_true, bne_iff_ne] at hp
      obtain ⟨g, hg, hgf⟩ := List.mem_filterMap.mp hf
      split at hgf
      · cases hgf
        have hh := projectAtom_sound (cx := cx) hp.2 hp.1 hl hx he hc hρ
        have h0 := hF ρ hρ g hg
        simpa only [Lin.eval, sumT_project ρ _ hh] using h0
      · simp at hgf
    · simp at hf
  · simp at hf

/-- **The facts after a binding hold** (`bindFacts`, finding #996): those of `eqFactsC` and
`kill` (`eqFactsC_sound`), the length of a list copy (`fholds_lenEq`), and the sums of a
defining fact with a kept one (`fholds_elimSteps`). -/
theorem bindFacts_sound {cx : Ctx} {fc : PCx} {st : AState} {fs : Facts} {x : String} {t : Ty} {e : Expr}
    {a : AVal} {n : Nat} {s s1 s2 : St} {v0 v : Val} {env' : List (String × Binding)} (hcov : Covers st s.env)
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hconf : (ExceptT.run (conform t v0)).run s1 = (.ok v, s2))
    (hca : Conc a v0) (hvv : ∀ m, RelDom.numOf v0 = some m → v = v0)
    (hf : FHolds cx.prog fs s.env) (hP : fc.prog = cx.prog) : FHolds cx.prog (bindFacts fc x t e a fs) env' := by
  have hE := RelDom.eqFactsC_sound (fc := fc) hcov hl hx hrun hca hvv hf hP
  unfold bindFacts
  split
  · rename_i hr
    unfold eqFactsC at hE
    rw [if_pos hr] at hE
    rw [hP] at hE ⊢
    have hEq : FHolds cx.prog (RelDom.eqFacts cx.prog x e a) env' := fun ρ h g hg =>
      hE ρ h g (List.mem_append_left _ (List.mem_append_left _ hg))
    have hC : FHolds cx.prog (callFacts cx.prog x e) env' := fun ρ h g hg =>
      hE ρ h g (List.mem_append_left _ (List.mem_append_right _ hg))
    have hK : FHolds cx.prog (RelDom.kill x fs) env' := fun ρ h g hg => hE ρ h g (List.mem_append_right _ hg)
    have hL := RelDom.fholds_lenEq (cx := cx) hl hx hrun ⟨_, _, hconf⟩
    have hLC := lenCallFacts_sound (cx := cx) hl hx hrun ⟨_, _, hconf⟩
    have hEC : FHolds cx.prog (RelDom.eqFacts cx.prog x e a ++ callFacts cx.prog x e) env' :=
      RelDom.fholds_append hEq hC
    have hP' : FHolds cx.prog (pivEq e (RelDom.eqFacts cx.prog x e a ++ callFacts cx.prog x e)) env' := by
      unfold pivEq
      split
      · exact hEC
      · exact hEC
      · exact hEC
      · intro ρ _ g hg
        simp at hg
    have hS := RelDom.fholds_elimSteps
      (RelDom.fholds_append (RelDom.fholds_append hP' hL) hLC) hK
    intro ρ h g hg
    have hProj := projectionFacts_sound (cx := cx) hl hx hrun ⟨_, _, hconf⟩ hK
    simp only [List.mem_append] at hg
    rcases hg with (((((h1 | h1) | h1) | h1) | h1) | h1) | h1
    · exact hEq ρ h g h1
    · exact hC ρ h g h1
    · exact hL ρ h g h1
    · exact hLC ρ h g h1
    · exact hS ρ h g h1
    · exact hProj ρ h g h1
    · exact hK ρ h g h1
  · exact RelDom.fholds_kill hcov hl hf

/-- Both path readers find the same value at the head field of the copy. -/
theorem copied_field_value_views {cx : Ctx} {src dst : String} {t : Ty} {e : Expr} {n : Nat} {s s2 : St} {v0 v : Val}
    {env' : List (String × Binding)}
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s2)) (hconf : ConfOK t v0 v)
    (hx : (env'.lookup dst).bind (·.val) = some v) :
    ∀ g ∈ copiedFields src t e,
      ∃ u, stepV ((env'.lookup dst).bind (·.val)) g = some u ∧
        stepV ((s.env.lookup src).bind (·.val)) g = some u ∧
        argFieldVal ((env'.lookup dst).bind (·.val)) g = some u ∧
        argFieldVal ((s.env.lookup src).bind (·.val)) g = some u := by
  intro g hg
  unfold copiedFields at hg
  split at hg
  · rename_i tn fts nm fes
    by_cases hct : (Ty.record tn fts).confId = true
    · rw [if_pos hct] at hg
      simp only [List.mem_filter] at hg
      obtain ⟨_, hlk⟩ := hg
      cases hl : fes.lookup g with
      | none => simp [hl] at hlk
      | some e0 =>
        rw [hl] at hlk
        cases e0 with
        | field r g' =>
          cases r with
          | var y =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hlk
            obtain ⟨⟨⟨⟨⟨hy, hgg⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hlk
            have hgg' : g' = g := hgg
            have hl : fes.lookup g = some (.field (.var y) g) := by rw [hl, hgg']
            have hy' : y = src := hy
            subst hy'
            have hv : v = v0 := conf_id hct hconf
            subst hv
            cases n with
            | zero => rw [evalExpr] at hrun; cases hrun
            | succ n =>
              rw [evalExpr] at hrun
              obtain ⟨fvs, s1, hfe, h⟩ := bind_ok hrun
              have h' : v = .record nm fvs := by
                have := congrArg Prod.fst h
                simp only [pure, ExceptT.pure, ExceptT.run, StateT.pure, StateT.run] at this
                exact (Except.ok.inj this).symm
              obtain ⟨j, s3, s4, u, hev, he3, hfu⟩ := evalFields_lookup n fes s s1 fvs hfe g
                (.field (.var y) g) hl
              obtain ⟨-, hp⟩ := RelDom.path_eval (cx := cx) j (.field (.var y) g) (y, [g]) s3 s4 u
                (by simp [RelDom.atomOf, h1, h2, h3, h4]) hev
              rw [he3] at hp
              have hL : RelDom.stepV ((env'.lookup dst).bind (·.val)) g = some u := by
                rw [hx, h']; simp [RelDom.stepV, hfu]
              have hR : RelDom.stepV ((s.env.lookup y).bind (·.val)) g = some u := by
                simpa [RelDom.pathVal] using hp
              obtain ⟨-, hField⟩ := evalExpr_argPath (cx := cx) (.field (.var y) g) (by rfl) hev
              rw [he3] at hField
              have hFieldL : argFieldVal ((env'.lookup dst).bind (·.val)) g = some u := by
                rw [hx, h']; simp [argFieldVal, hfu]
              have hFieldR : argFieldVal ((s.env.lookup y).bind (·.val)) g = some u := by
                simpa using hField
              exact ⟨u, hL, hR, hFieldL, hFieldR⟩
          | _ => simp at hlk
        | _ => simp at hlk
    · rw [if_neg hct] at hg; simp at hg
  · simp at hg

/-- Both path readers agree on the head field of the copied record. -/
theorem copied_field_views {cx : Ctx} {src dst : String} {t : Ty} {e : Expr} {n : Nat} {s s2 : St} {v0 v : Val}
    {env' : List (String × Binding)}
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s2)) (hconf : ConfOK t v0 v)
    (hx : (env'.lookup dst).bind (·.val) = some v) :
    ∀ g ∈ copiedFields src t e,
      (stepV ((env'.lookup dst).bind (·.val)) g = stepV ((s.env.lookup src).bind (·.val)) g) ∧
      (argFieldVal ((env'.lookup dst).bind (·.val)) g = argFieldVal ((s.env.lookup src).bind (·.val)) g) := by
  intro g hg
  obtain ⟨_, left, right, argLeft, argRight⟩ := copied_field_value_views hrun hconf hx g hg
  exact ⟨left.trans right.symm, argLeft.trans argRight.symm⟩

open RelDom in
/-- Rebasing an argument preserves its value when its base or projected value was copied. -/
theorem arg_after_return_copy (pg : Program) (env : List (String × Binding)) (src : String)
    (v : Val) (y : String) (hn : argBase y ≠ "result")
    (hplain : y = src → argPathDec y = none → isKey src = false ∧ (env.lookup src).bind (·.val) = some v)
    (hpath : ∀ fs, argPathDec y = some (src, fs) →
      fs.foldl argFieldVal (some v) = fs.foldl argFieldVal ((env.lookup src).bind (·.val))) :
    argDec pg (("result", ⟨none, some v⟩) :: env) (copyArgKey src "result" y) = argDec pg env y := by
  have hstay := (argDec_congr (pg := pg) (y := y)
    (lookup_cons_ne (b := ⟨none, some v⟩) (env := env) hn)).symm
  cases hp : argPathDec y with
  | none =>
    by_cases hs : y = src
    · subst y
      obtain ⟨hk, hv⟩ := hplain rfl hp
      have hc : copyArgKey src "result" src = "result" := by simp [copyArgKey, hp]
      rw [hc, argDec_var _ _ hk, argDec_var _ _ (show isKey "result" = false by rfl)]
      simpa [List.lookup] using hv.symm
    · simpa [copyArgKey, hp, hs] using hstay
  | some path =>
    obtain ⟨x, fs⟩ := path
    by_cases hs : x = src
    · subst x
      cases hk : argPath "result" fs with
      | none => simpa [copyArgKey, hp, hk] using hstay
      | some z =>
        have hz := argPath_spec hk
        simpa [copyArgKey, hp, hk, argDec, hz, List.lookup] using hpath fs hp
    · simpa [copyArgKey, hp, hs] using hstay

open RelDom in
private theorem argVals_after_copy {pg : Program} {env env' : List (String × Binding)}
    {src : String} {ys : List String}
    (h : ∀ y ∈ ys, argDec pg env' (copyArgKey src "result" y) = argDec pg env y) :
    argVals pg env' (ys.map (copyArgKey src "result")) = argVals pg env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, argVals, List.mapM_cons] at ih ⊢
    rw [h y (List.mem_cons_self ..), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

open RelDom in
private theorem holds_copied_calls {pg : Program} {st : AState} {env env' : List (String × Binding)}
    {fs : Facts} {g : Lin} {src : String} (hc : Covers st env) (hf : FHolds pg fs env)
    (hg : g ∈ fs) (hcall : ∀ a ∈ g.ts, isCallA a.1 = true)
    (hargs : ∀ a ∈ g.ts,
      argVals pg env' (a.1.2.tail.map (copyArgKey src "result")) = argVals pg env a.1.2.tail)
    {ρ : Atom → Int} (hρ : PathAgree pg ρ env') :
    (⟨g.c, g.ts.map (fun a => (copyCallArg src "result" a.1, a.2))⟩ : Lin).eval ρ ≤ 0 := by
  obtain ⟨ρ0, hρ0, _⟩ := exists_agree (pg := pg) hc
  let q := fun a => if isCallA a then ρ (copyCallArg src "result" a) else ρ0 a
  have hq : VarAgree q env := by
    intro p a w m ha hw hn
    simpa [q, atomOf_not_call p a ha] using hρ0.1 p a w m ha hw hn
  have hread : ∀ a ∈ g.ts, withCalls pg env q a.1 = ρ (copyCallArg src "result" a.1) := by
    intro a ha
    have hac := hcall a ha
    unfold withCalls
    simp only [hac, if_true]
    cases hv : callV pg a.1.1 (argVals pg env a.1.2.tail) with
    | none => simp [q, hac]
    | some m =>
      obtain ⟨vs, hvs, hp, hm⟩ := callV_some hv
      simp only [Option.getD_some, copyCallArg, hac, if_true]
      exact (hρ.2.1 _ _ vs m hp ((hargs a ha).trans hvs) hm).symm
  have hh := hf _ (withCalls_agree hq) g hg
  have hsum := sumT_congr (ρ := fun a => ρ (copyCallArg src "result" a))
    (ρ' := withCalls pg env q) g.ts hread
  have hm : ∀ ts : Terms,
      sumT ρ (ts.map (fun a => (copyCallArg src "result" a.1, a.2))) =
      sumT (fun a => ρ (copyCallArg src "result" a)) ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons a ts ih => simpa [sumT] using congrArg (fun n => a.2 * ρ (copyCallArg src "result" a.1) + n) ih
  simpa only [Lin.eval, hm, hsum] using hh

open RelDom in
private theorem unmentioned_call_arg {g : Lin} {x y : String} {a : Atom × Int}
    (h : g.mentions x = false) (ha : a ∈ g.ts) (hc : isCallA a.1 = true) (hy : y ∈ a.1.2.tail) :
    argBase y ≠ x := by
  have hm : mentionsA x a.1 = false := by
    cases hm : mentionsA x a.1 with
    | false => rfl
    | true =>
      have hg : g.mentions x = true := List.any_eq_true.mpr ⟨a, ha, hm⟩
      simp [h] at hg
  exact mentionsA_args hm hc hy

open RelDom in
theorem retLin_identity {cx : Ctx} {n : Nat} {st : AState} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    {fs : Facts} (hc : Covers st s.env) (he : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1))
    (hf : FHolds cx.prog fs s.env) : RetLin cx.prog t v (retIdentityFacts t e fs) s.env := by
  cases e with
  | var src => ?_
  | _ => exact retLin_nil
  intro cs v' cs' hconf
  simp only [retIdentityFacts]
  split
  · rename_i ht
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at ht
    obtain ⟨⟨hti, hsr⟩, hk⟩ := ht
    have hsame : v' = v := conf_id hti ⟨cs, cs', hconf⟩
    subst v'
    obtain ⟨b, hb, hv⟩ := Evals.var ⟨n, s, s1, rfl, he⟩
    have hv' : (s.env.lookup src).bind (·.val) = some v := by simp [hb, hv]
    intro ρ hρ f hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hg, hr⟩ := List.mem_filter.mp hg
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
    obtain ⟨⟨hr', _⟩, hall⟩ := hr
    have hcall : ∀ a ∈ g.ts, isCallA a.1 = true := List.all_eq_true.mp hall
    refine holds_copied_calls hc hf hg hcall (fun a ha => argVals_after_copy fun y hy => ?_) hρ
    exact arg_after_return_copy cx.prog s.env src v y (unmentioned_call_arg hr' ha (hcall a ha) hy)
      (fun _ _ => ⟨hk, hv'⟩) (fun _ _ => by rw [hv'])
  · exact fholds_nil

open RelDom in
theorem retLin_copied {cx : Ctx} {n : Nat} {st : AState} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    {fs : Facts} (hc : Covers st s.env) (he : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1))
    (hf : FHolds cx.prog fs s.env) : RetLin cx.prog t v (retCopiedFacts t e fs) s.env := by
  cases e with
  | record nm fes => ?_
  | _ => exact retLin_nil
  intro cs v' cs' hconf ρ hρ f hm
  simp only [retCopiedFacts, List.mem_flatMap] at hm
  obtain ⟨src, _, hm⟩ := hm
  unfold retSourceFacts at hm
  split at hm
  · simp at hm
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hg, hr⟩ := List.mem_filter.mp hg
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
    obtain ⟨⟨hr, _⟩, hall⟩ := hr
    have hterms := List.all_eq_true.mp hall
    have hcall : ∀ a ∈ g.ts, isCallA a.1 = true := fun a ha => ((Bool.and_eq_true _ _).mp (hterms a ha)).1
    refine holds_copied_calls hc hf hg hcall (fun a ha => argVals_after_copy fun y hy => ?_) hρ
    have hkeep := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (hterms a ha)).2 y hy
    refine arg_after_return_copy cx.prog s.env src v' y (unmentioned_call_arg hr ha (hcall a ha) hy)
      (fun hs hp => ?_) (fun fs hp => ?_)
    · subst y
      simp [keepCallArg, argDepends, argBase, hp] at hkeep
    · cases fs with
      | nil => simp [keepCallArg, argDepends, argBase, hp] at hkeep
      | cons head tail =>
        have hmem : head ∈ copiedFields src t (.record nm fes) := by
          simpa [keepCallArg, argDepends, argBase, hp, List.contains_iff_mem] using hkeep
        have hviews := (copied_field_views (dst := "result") he ⟨cs, cs', hconf⟩
          (env' := ("result", ⟨none, some v'⟩) :: s.env) (by simp [List.lookup]) head hmem).2
        simp only [List.lookup_cons, beq_self_eq_true, Option.bind_some, List.foldl_cons] at hviews ⊢
        rw [hviews]

/-- Return facts include call facts preserved by whole-value and partial record copies. -/
theorem retLin_retWith {cx : Ctx} {n : Nat} {st : AState} {t : Ty} {e : Expr} {s s1 : St} {v : Val}
    {fs : Facts} (hc : Covers st s.env) (he : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1))
    (hf : FHolds cx.prog fs s.env) : RetLin cx.prog t v (retFactsWith cx.prog st t e fs) s.env := by
  intro cs v' cs' hcf
  exact fholds_append
    (fholds_append (retLin_ret hc he cs v' cs' hcf) (retLin_identity hc he hf cs v' cs' hcf))
    (retLin_copied hc he hf cs v' cs' hcf)

end Core
