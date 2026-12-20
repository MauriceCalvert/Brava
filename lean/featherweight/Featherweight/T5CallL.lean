/-
Featherweight Brava — T5: the call of a loan copy.
-/
import Featherweight.T5Loan

namespace Core
namespace Deloan

open Core.Proof

theorem loan_muts (fn : Fn) : (loanFn (keepNames p) fn).params.filter (·.isMutable) = [] := by
  simp [loanFn, plainParams]

theorem resultOf_loan_ret (fn : Fn) (x : Val) :
    resultOf (loanFn (keepNames p) fn) (.error (.ret x)) = (do
      let v ← conform (recTy fn) x
      checkPos (recTy fn) v
      pure (some v)) := rfl

theorem resultOfL_run (fn : Fn) (v : Val) (fins : List Val) (hf : All2 HasTy ((muts fn).map (·.ty)) fins) (s : St) :
    (ExceptT.run (resultOf (loanFn (keepNames p) fn) (.error (.ret (recV v fins))))).run s =
      match (ExceptT.run (conform (fn.result.getD .boolean) v)).run s with
      | (.ok v', t) => (.ok (some (recV v' fins)), t)
      | (.error x, t) => (.error x, t) := by
  rw [resultOf_loan_ret, run_bind_eq, conform_recTy fn v fins hf]
  generalize (ExceptT.run (conform (fn.result.getD .boolean) v)).run s = c
  obtain ⟨r, t⟩ := c
  cases r with
  | error _ => rfl
  | ok v' =>
      dsimp only
      rw [run_bind_eq, checkPos_recTy]
      rfl

theorem bad_run {x : M α} {s : St} {e : Signal} (h : (ExceptT.run x).run s = (.error e, s)) (he : ¬ Good5 e) :
    ¬ GoodR Good5 ((ExceptT.run x).run s).1 := by rw [h]; exact he

theorem reqLoop_nc (cx : Ctx) (n : Nat) (fn : Fn) : NC (reqLoop cx n fn) := by
  unfold reqLoop
  refine NC.forIn' fun c => NC.bind' ((nc cx n).1 c) fun v => ?_
  split
  · exact NC.pure' _
  · exact NC.bind' (NC.raise' _) fun _ => NC.pure' _
  · exact NC.bind' (NC.stuck' _) fun _ => NC.pure' _

theorem rwB_length (L : Option (List Param)) : ∀ b : List Stmt, (rwB (keepNames p) L b).length = b.length
  | [] => rfl
  | _ :: b => by rw [rwB, List.length_cons, List.length_cons, rwB_length L b]

theorem execBlock_ok_len (cx : Ctx) : ∀ (b : List Stmt) (k : Nat) (s t : St) (u : Unit),
    (ExceptT.run (execBlock cx k b)).run s = (.ok u, t) → b.length < k
  | [], 0, s, t, u, h => by rw [execBlock] at h; cases h
  | [], k + 1, s, t, u, h => by simp
  | _ :: _, 0, s, t, u, h => by rw [execBlock] at h; cases h
  | st :: b, k + 1, s, t, u, h => by
      rw [execBlock, run_bind_eq] at h
      revert h
      generalize (ExceptT.run (execStmt cx k st)).run s = c
      obtain ⟨r, t1⟩ := c
      cases r with
      | error _ => intro h; cases h
      | ok _ =>
          intro h
          have := execBlock_ok_len cx b k t1 t u h
          simp only [List.length_cons]; omega

/-- The loan copy's final `return`. -/
theorem epi_run (cx : Ctx) (ps : List Param) (fins : List Val) (k : Nat) (s : St)
    (hr : readAll ps s.env = some fins) (hk : 3 * ps.length + 9 ≤ k) :
    (ExceptT.run (execBlock cx k [.ret (recE (.val (.bool true)) ps)])).run s =
      (.error (.ret (recV (.bool true) fins)), s) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  rw [execBlock, run_bind_eq, execStmt, run_bind_eq]
  have := eval_recE cx (.val (.bool true)) ps fins (j + 1) s hr (by omega)
  rw [show j + 4 = j + 1 + 3 from rfl, this]
  have hv : (ExceptT.run (evalExpr cx (j + 1 + 1) (.val (.bool true)))).run s = (.ok (.bool true), s) := by
    rw [evalExpr]; rfl
  rw [hv]
  rfl

/-- The finals of a loan copy are values of the `mutable` parameters' types. -/
theorem fins_hasTy {p : Program} (hc : Clean p) {fn : Fn} (hfn : fn ∈ p.fns) {e : BEnv} (hI : Inv p fn e)
    {fins : List Val} (hr : readAll (muts fn) e = some fins) : All2 HasTy ((muts fn).map (·.ty)) fins := by
  obtain ⟨hl, hv⟩ := readAll_inv hr
  clear hr
  have hmut : ∀ q ∈ muts fn, q ∈ fn.params ∧ q.isMutable = true ∧ LoanTy q.ty ∧ keeps fn = false := fun q hq => by
    have h := mem_muts hq
    exact ⟨h.1, h.2.1, (((hc fn hfn).2.1 q h.1).2.2 h.2.1).resolve_right fun h' => by
      rw [h.2.2] at h'; exact Bool.false_ne_true h'.1, h.2.2⟩
  revert hl hv hmut
  generalize muts fn = ps
  intro hl hv hmut
  induction ps generalizing fins with
  | nil => cases fins with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | cons q ps ih =>
      cases fins with
      | nil => simp at hl
      | cons v fins =>
          obtain ⟨b, h1, h2⟩ := hv 0 q v rfl rfl
          obtain ⟨hq, hqm, hlt, hkf⟩ := hmut q (List.mem_cons_self ..)
          have hty := hI.params q.name b (mem_of_lookup h1) q hq rfl
          refine .cons (hI.typed q.name b (mem_of_lookup h1) (.inr ⟨q, hq, hqm, hkf, rfl⟩) q.ty v hty hlt.1 h2) ?_
          exact ih (by simpa using hl) (fun i q' v' h3 h4 => hv (i + 1) q' v' (by simpa using h3) (by simpa using h4))
            (fun q' hq' => hmut q' (List.mem_cons_of_mem _ hq'))

theorem sub_true_eq : sub true = substR := funext fun _ => rfl

theorem declare_bind_fresh {x : String} {ty : Option Ty} {v : Val} {s : St} {k : Unit → M β}
    (h : s.env.lookup x = none) :
    (ExceptT.run (declare x ty v >>= k)).run s = (ExceptT.run (k ())).run { s with env := (x, ⟨ty, some v⟩) :: s.env } := by
  rw [run_bind_eq, declare_run, h]
  rfl

theorem loan_ensure (fn : Fn) : (loanFn (keepNames p) fn).ensure = fn.ensure.map (sub true) := by
  rw [sub_true_eq]; rfl

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include hc ih hm


/-- The loan copy's end: `result`, `ensure`, the finals. -/
theorem endL (fn : Fn) (hfn : fn ∈ p.fns) (hk : keeps fn = false) (res0 : Option Val) (fins : List Val) (t4 t5 : St)
    (hS : (KS p fn (some (muts fn))).S t4 t5)
    (hfins : ∀ f0, readAll (muts fn) t5.env = some f0 → f0 = fins) :
    SimAt KE RL t4 t5 (endPhase (cx0 p o) n fn res0)
      (endPhase (cx1 p o) m (loanFn (keepNames p) fn) (some (recV (res0.getD (.bool true)) fins))) := by
  obtain ⟨⟨hsame, henv⟩, hI, _⟩ := hS
  have hnames := EnvRev.names henv
  have hres5 : t5.env.lookup "result" = none :=
    lookup_none_iff.mpr fun h => (hI.fresh _ h).2 rfl
  have hres4 : t4.env.lookup "result" = none := by
    rw [lookup_none_iff, ← hnames]; exact lookup_none_iff.mp hres5
  have hnot : "result" ∉ t4.env.map Prod.fst := lookup_none_iff.mp hres4
  have hmutres : ∀ q ∈ muts fn, q.name ≠ "result" := fun q hq =>
    ((hc fn hfn).2.1 q (mem_muts hq).1).1.2.2
  -- the common end: `ensure`, then the finals
  have jp : ∀ (t4r : St) (orig : Option (String × Binding)),
      t4r = { t4 with env := (match orig with | some b => [b] | none => []) ++ t4.env } →
      (∀ b, orig = some b → b.1 = "result" ∧ b.2.ty = none ∧ ∃ v', b.2.val = some v' ∧ res0 = some v') →
      (orig = none → res0 = none) →
      SimAt KE RL t4r { t5 with env := ("result", ⟨none, some (recV (res0.getD (.bool true)) fins)⟩) :: t5.env }
        (do
          forIn fn.ensure PUnit.unit fun c _ => do
            match ← evalExpr (cx0 p o) n c with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit)
          let finals ← List.mapM (fun x => readVar x.name) (List.filter (fun x => x.isMutable) fn.params)
          pure (res0, finals))
        (do
          forIn (loanFn (keepNames p) fn).ensure PUnit.unit fun c _ => do
            match ← evalExpr (cx1 p o) m c with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit)
          let finals ← List.mapM (fun x => readVar x.name) ([] : List Param)
          pure (some (recV (res0.getD (.bool true)) fins), finals)) := by
    intro t4r orig ht4r horig hnone
    have hW : (KX (loanedNames p) true).S t4r
        { t5 with env := ("result", ⟨none, some (recV (res0.getD (.bool true)) fins)⟩) :: t5.env } := by
      refine ⟨by rw [ht4r]; rw [hsame], t4.env, t5.env, _, rfl, henv, hnot, ?_⟩
      cases ho : orig with
      | none =>
          rw [hnone ho] at *
          exact .inl ⟨by rw [ht4r, ho]; rfl, _, rfl⟩
      | some b =>
          obtain ⟨h1, h2, v', h3, h4⟩ := horig b ho
          rw [h4]
          refine .inr ⟨v', ?_, _, rfl⟩
          rw [ht4r, ho]
          obtain ⟨x, ⟨bt, bv⟩⟩ := b
          simp only at h1 h2 h3
          subst h1 h2 h3
          rfl
    have hens := sx_ensures hc ih hm fn true (loanFn (keepNames p) fn).ensure (loan_ensure fn)
    intro hg
    rw [run_bind_eq] at hg
    rw [run_bind_eq, run_bind_eq]
    have key := hens _ _ hW
    unfold SimAt at key
    have henvp0 : EnvPres (forIn (loanFn (keepNames p) fn).ensure PUnit.unit fun c _ => do
            match ← evalExpr (cx1 p o) m c with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit)) :=
      EnvPres.forIn' (fun c _ => EnvPres.bind' ((eval_env (cx1 p o) m).1 c) fun v => by
        split
        · exact EnvPres.pure' _
        · exact EnvPres.bind' (EnvPres.throw' _) fun _ => EnvPres.pure' _
        · exact EnvPres.bind' (EnvPres.throw' _) fun _ => EnvPres.pure' _) _ _
    have henvp := henvp0 { t5 with env := ("result", ⟨none, some (recV (res0.getD (.bool true)) fins)⟩) :: t5.env }
    revert hg key henvp
    generalize (ExceptT.run (forIn fn.ensure PUnit.unit fun c _ => do
            match ← evalExpr (cx0 p o) n c with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit))).run t4r = c6
    generalize (ExceptT.run (forIn (loanFn (keepNames p) fn).ensure PUnit.unit fun c _ => do
            match ← evalExpr (cx1 p o) m c with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit))).run
          { t5 with env := ("result", ⟨none, some (recV (res0.getD (.bool true)) fins)⟩) :: t5.env } = c7
    obtain ⟨r6, t6⟩ := c6
    obtain ⟨r7, t7⟩ := c7
    intro hg key henvp
    cases r6 with
    | error e6 =>
        obtain ⟨hres, hS6⟩ := key hg
        cases r7 with
        | ok _ => exact hres.elim
        | error e7 => exact ⟨hres, hS6.1⟩
    | ok u6 =>
        obtain ⟨hres, hS6⟩ := key trivial
        cases r7 with
        | error _ => exact hres.elim
        | ok u7 =>
            dsimp only at hg ⊢
            rw [run_bind_eq] at hg
            rw [run_bind_eq, run_bind_eq]
            have hst := StPres.mapM' (f := fun x : Param => readVar x.name) (fun q => readVar_st q.name)
              (List.filter (fun x => x.isMutable) fn.params) t6
            revert hg hst
            generalize hr8 : (ExceptT.run (List.mapM (fun x => readVar x.name)
              (List.filter (fun x => x.isMutable) fn.params))).run t6 = c8
            obtain ⟨r8, t8⟩ := c8
            intro hg hst
            simp only at hst
            subst hst
            cases r8 with
            | error e8 => exact absurd hg (reads_stuck (List.filter (fun x => x.isMutable) fn.params) t8 e8 (by rw [hr8]))
            | ok finals0 =>
                refine ⟨?_, hS6.1⟩
                show some (recV (res0.getD (.bool true)) fins) = some (recV (res0.getD (.bool true)) finals0)
                have h8 : readAll (muts fn) t8.env = some finals0 := by
                  rw [muts_of hk]; exact readVars_run (List.filter (fun x => x.isMutable) fn.params) t8 (by rw [hr8])
                obtain ⟨_, hWe⟩ := hS6
                obtain ⟨e0', e', rv, he7, hrev, _, hcase⟩ := hWe
                simp only at henvp
                rw [henvp] at he7
                simp only [List.cons.injEq] at he7
                obtain ⟨_, he'⟩ := he7
                subst he'
                have h0 : readAll (muts fn) e0' = some finals0 := by
                  rcases hcase with ⟨he0, _⟩ | ⟨v', he0, _⟩
                  · rw [← he0]; exact h8
                  · rw [he0] at h8; exact readAll_result hmutres h8
                rw [hfins finals0 (readAll_rev hrev h0)]
  unfold endPhase
  rw [loan_muts]
  dsimp only
  cases res0 with
  | none =>
      intro hg
      rw [declare_bind_fresh hres5]
      exact jp t4 none rfl (fun b h => by cases h) (fun _ => rfl) hg
  | some v' =>
      intro hg
      rw [declare_bind_fresh hres4] at hg
      rw [declare_bind_fresh hres5, declare_bind_fresh hres4]
      exact jp _ (some ("result", ⟨none, some v'⟩)) rfl
        (fun b h => by cases h; exact ⟨rfl, rfl, v', rfl, rfl⟩) (fun h => by cases h) hg

theorem callL_inner (fn : Fn) (hfn : fn ∈ p.fns) (hk : keeps fn = false) (vs : List Val) (hlen : fn.params.length = vs.length)
    (s0 : St) (he : s0.env = []) :
    SimAt KE RL s0 s0 (callInner (cx0 p o) n fn vs) (callInner (cx1 p o) m (loanFn (keepNames p) fn) vs) := by
  unfold SimAt
  rw [callInner_eq, callInner_eq, bindParams_plain fn (loanFn (keepNames p) fn) rfl, run_bind_eq, run_bind_eq]
  intro hg
  have hS0 : (KS p fn none).S s0 s0 := ⟨⟨rfl, by rw [he]; exact .nil⟩, by rw [he]; exact Inv.nil p fn,
    fun _ h => by cases h⟩
  have hb := SS.bindParams' hc hfn vs s0 s0 hS0
  unfold SimAt at hb
  revert hg hb
  generalize hbp : (ExceptT.run (bindParams fn vs)).run s0 = c1
  obtain ⟨r1, t1⟩ := c1
  intro hg hb
  cases r1 with
  | error e1 => exact ⟨rfl, rfl⟩
  | ok u1 =>
  obtain ⟨_, hS1⟩ := hb trivial
  have hL1 : LiveP (muts fn) t1.env := fun q hq =>
    bindParams_live fn vs hlen hbp q (mem_muts hq).1
  have hS1' : (KS p fn (some (muts fn))).S t1 t1 := ⟨hS1.1, hS1.2.1, fun ps h => by cases h; exact hL1⟩
  dsimp only at hg ⊢
  -- `require`
  simp only [run_bind_eq] at hg ⊢
  have hR := ss_reqLoop hc ih hm (F := fn) (L := some (muts fn)) fn (loanFn (keepNames p) fn) rfl t1 t1 hS1'
  have hRnc := reqLoop_nc (cx0 p o) n fn t1
  unfold SimAt at hR
  revert hg hR hRnc
  generalize (ExceptT.run (reqLoop (cx0 p o) n fn)).run t1 = c2
  generalize (ExceptT.run (reqLoop (cx1 p o) m (loanFn (keepNames p) fn))).run t1 = c3
  obtain ⟨r2, t2⟩ := c2
  obtain ⟨r3, t3⟩ := c3
  intro hg hR hRnc
  cases r2 with
  | error e2 =>
      obtain ⟨hres, hS2⟩ := hR hg
      cases r3 with
      | ok _ => exact hres.elim
      | error e3 =>
          rcases hres with ⟨he, _⟩ | ⟨v, _, _, he, _⟩
          · exact ⟨he, hS2.1.1⟩
          · exact absurd (hRnc e2 rfl) (by rw [he]; exact id)
  | ok u2 =>
  obtain ⟨hres, hS2⟩ := hR trivial
  cases r3 with
  | error _ => exact hres.elim
  | ok u3 =>
  dsimp only at hg ⊢
  simp only at hS2
  rw [attempt_run] at hg
  rw [attempt_run, attempt_run]
  have hloan : (loanFn (keepNames p) fn).body = rwB (keepNames p) (some (muts fn)) fn.body ++ [.ret (recE (.val (.bool true)) (muts fn))] := rfl
  rw [hloan]
  have hB := ih.block fn hfn (some (muts fn)) (.inr rfl) m hm fn.body (bok_body hc hfn) t2 t3 hS2
  unfold SimAt at hB
  revert hg hB
  generalize hB0 : (ExceptT.run (execBlock (cx0 p o) n fn.body)).run t2 = c4
  generalize hB1 : (ExceptT.run (execBlock (cx1 p o) m (rwB (keepNames p) (some (muts fn)) fn.body))).run t3 = c5
  obtain ⟨r4, t4⟩ := c4
  obtain ⟨r5, t5⟩ := c5
  intro hg hB
  dsimp only at hg ⊢
  have hmw : (muts fn).length ≤ width p :=
    Nat.le_trans (muts_length_le fn) (width_fn hfn).1
  have hCw : 4 * width p + 16 ≤ fuelC p := Nat.le_refl _
  by_cases hg4 : GoodR Good5 r4
  · obtain ⟨hres, hS4⟩ := hB hg4
    simp only at hres hS4
    cases r4 with
    | ok u4 =>
        cases r5 with
        | error _ => exact hres.elim
        | ok u5 =>
            have hlenb : fn.body.length < n := execBlock_ok_len _ fn.body n t2 t4 u4 hB0
            obtain ⟨fins, hfins⟩ := readAll_live (hS4.2.2 _ rfl)
            have hfull := execBlock_append_ok (cx1 p o) _ [.ret (recE (.val (.bool true)) (muts fn))] m t3 t5 hB1
            have hepi := epi_run (cx1 p o) (muts fn) fins (m - (rwB (keepNames p) (some (muts fn)) fn.body).length) t5 hfins (by
              rw [rwB_length]
              have : fuelC p * (n + 1) ≤ m := hm
              have h2 : fuelC p * (n + 1) = fuelC p * n + fuelC p := Nat.mul_succ _ _
              have h3 : n ≤ fuelC p * n := Nat.le_mul_of_pos_left n (by unfold fuelC; omega)
              omega)
            rw [hfull, hepi]
            dsimp only
            cases hrt : fn.result with
            | some t =>
                exfalso
                revert hg
                unfold resultOf
                rw [hrt]
                exact id
            | none =>
                have hro : resultOf fn (.ok ()) = pure none := by unfold resultOf; rw [hrt]
                rw [hro] at hg ⊢
                rw [resultOfL_run fn (.bool true) fins (fins_hasTy hc hfn hS4.2.1 hfins), hrt]
                have hcb : (ExceptT.run (conform .boolean (.bool true))).run t5 = (.ok (.bool true), t5) := by
                  rw [conform]; rfl
                simp only [Option.getD_none] at hg ⊢
                rw [hcb]
                exact endL hc ih hm fn hfn hk none fins t4 t5 hS4
                  (fun f0 h => by rw [hfins] at h; exact (Option.some.inj h).symm) hg
    | error e4 =>
        cases r5 with
        | ok _ => exact hres.elim
        | error e5 =>
            have hg4' : Good5 e4 := hg4
            rcases hres with ⟨he, hnr⟩ | ⟨v, fins, eret, he4, he5, hIe, hsuf, hrd⟩
            · subst he
              have hfull := execBlock_append_err (cx1 p o) _ [.ret (recE (.val (.bool true)) (muts fn))] m t3 t5 e4
                (by intro h; subst h; exact hg4') hB1
              rw [hfull]
              dsimp only at hg ⊢
              cases e4 with
              | ret v => exact (hnr v rfl).elim
              | exit => exact hg.elim
              | next => exact hg.elim
              | stuck _ => exact hg4'.elim
              | fuel => exact hg4'.elim
              | panic q => exact ⟨rfl, hS4.1.1⟩
              | fatal => exact ⟨rfl, hS4.1.1⟩
            · subst he4; subst he5
              have hfull := execBlock_append_err (cx1 p o) _ [.ret (recE (.val (.bool true)) (muts fn))] m t3 t5 _
                (by intro h; cases h) hB1
              rw [hfull]
              dsimp only at hg ⊢
              rw [resultOfL_run fn v fins (fins_hasTy hc hfn hIe hrd)]
              cases hrt : fn.result with
              | none =>
                  exfalso; revert hg; unfold resultOf; rw [hrt]; exact id
              | some t =>
                  have hro : resultOf fn (.error (.ret v)) = (do
                      let v ← conform t v
                      checkPos t v
                      pure (some v)) := by unfold resultOf; rw [hrt]
                  rw [hro, run_bind_eq] at hg
                  rw [hro, run_bind_eq]
                  simp only [Option.getD_some]
                  obtain ⟨rc, hrc⟩ := conform_const t v
                  rw [hrc t4] at hg ⊢
                  rw [hrc t5]
                  cases rc with
                  | error x => exact ⟨rfl, hS4.1.1⟩
                  | ok v' =>
                      dsimp only at hg ⊢
                      rw [run_bind_eq] at hg ⊢
                      have hpc := checkPos_sig t v' t4 t4 rfl
                      revert hg hpc
                      generalize (ExceptT.run (checkPos t v')).run t4 = c
                      obtain ⟨rp, t4'⟩ := c
                      intro hg hpc
                      cases rp with
                      | error x =>
                          obtain ⟨_, mm, hmm⟩ := hpc
                          subst hmm
                          exact hg.elim
                      | ok _ =>
                          simp only [Post] at hpc
                          subst t4'
                          exact endL hc ih hm fn hfn hk (some v') fins t4 t5 hS4 (fun f0 h => by
                            have := readAll_suffix hsuf hIe.nd h
                            rw [hrd] at this
                            exact (Option.some.inj this).symm) hg
  · exfalso
    cases r4 with
    | ok _ => exact hg4 trivial
    | error e4 =>
        revert hg
        cases e4 <;> first | exact absurd trivial hg4 | exact id

theorem callL_succ (fn : Fn) (hfn : fn ∈ p.fns) (hk : keeps fn = false) (vs : List Val) (s0 s : St) (hs : s = { s0 with env := s.env }) :
    SimAt (KCall s0.env s.env) RL s0 s (callFn (cx0 p o) (n + 1) fn vs) (callFn (cx1 p o) (m + 1) (loanFn (keepNames p) fn) vs) := by
  rw [callFn_eq, callFn_eq, stackMut_of_none (hk),
    stackMut_of_none (plainParams_noMut fn.params), unwindMut_of_none _ (hk),
    unwindMut_of_none _ (plainParams_noMut fn.params)]
  have hl : (loanFn (keepNames p) fn).params.length = fn.params.length := by simp [loanFn, plainParams]
  rw [hl]
  by_cases hc' : (fn.params.length != vs.length) = true
  · simp only [hc', ↓reduceIte]
    exact fun hg => (Bad.bindL (bad_stuck _) s0 hg).elim
  · simp only [hc', Bool.false_eq_true, ↓reduceIte, pure_bind]
    unfold SimAt
    rw [frameCall_run, frameCall_run]
    -- the same headroom on both sides: both raise `StackExhausted`, or neither (R-15-CAT-8)
    have hst : s.stack = s0.stack := by rw [hs]
    rw [hst]
    by_cases h0 : s0.stack = 0
    · simp only [h0, ↓reduceIte]
      intro _
      exact ⟨by simp only [ResR]; rfl, hs, rfl, rfl⟩
    · simp only [h0, ↓reduceIte]
      have hs' : ({ s with env := [], stack := s0.stack - 1 } : St) = { s0 with env := [], stack := s0.stack - 1 } := by
        rw [hs]
      have key := callL_inner hc ih hm fn hfn hk vs (by simpa using hc') { s0 with env := [], stack := s0.stack - 1 } rfl
      rw [hs']
      unfold SimAt at key
      revert key
      generalize (ExceptT.run (callInner (cx0 p o) n fn vs)).run { s0 with env := [], stack := s0.stack - 1 } = q0
      generalize (ExceptT.run (callInner (cx1 p o) m (loanFn (keepNames p) fn) vs)).run
        { s0 with env := [], stack := s0.stack - 1 } = q
      obtain ⟨r0, t0⟩ := q0
      obtain ⟨r, t⟩ := q
      intro key hg
      obtain ⟨hr, ht⟩ := key hg
      simp only at hr ht
      refine ⟨?_, ?_, rfl, rfl⟩
      · cases r0 <;> cases r <;> simp only [ResR] at hr ⊢ <;> exact hr
      · show { t with env := s.env, stack := s0.stack } =
          { { t0 with env := s0.env, stack := s0.stack } with env := s.env }
        rw [ht]

end succ

end Deloan
end Core
