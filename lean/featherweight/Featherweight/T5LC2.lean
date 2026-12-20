/-
Featherweight Brava — T5: the loan call statement.
-/
import Featherweight.T5LC

namespace Core
namespace Deloan

open Core.Proof

theorem loanIn_transfer {LN : List String} {p : Program} {F : Fn} {e0 e : BEnv} (hr : EnvRev LN e0 e) (hI : Inv p F e)
    (bA : Binding) : ∀ {args : List Arg} {vs : List Val}, LoanIn e0 args vs → LoanIn (("#a", bA) :: e) args vs
  | [], [], _ => trivial
  | .value _ :: as, _ :: vs, h => loanIn_transfer hr hI bA (args := as) (vs := vs) h
  | .loan x :: as, v :: vs, ⟨⟨bt, hx⟩, h⟩ => by
      obtain ⟨b, hb, hbv, _⟩ := EnvRev.val hr hx rfl
      have hxa : x ≠ "#a" := by
        intro he; subst he
        exact (hI.fresh _ (List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hb))).1 (by show '#' ∈ "#a".toList; decide)
      refine ⟨⟨b.ty, ?_⟩, loanIn_transfer hr hI bA h⟩
      rw [List.lookup_cons, beq_false_of_ne hxa, hb]
      obtain ⟨bt', bv'⟩ := b
      simp only at hbv
      rw [hbv]
  | [], _ :: _, h => by simp [LoanIn] at h
  | _ :: _, [], h => by simp [LoanIn] at h

theorem loansOf_sub : ∀ (args : List Arg) (x : String), x ∈ loansOf args →
    x ∈ args.filterMap (fun | .loan x => some x | _ => none)
  | [], _, h => by cases h
  | .value _ :: as, x, h => by simp only [loansOf] at h; simpa using loansOf_sub as x h
  | .loan y :: as, x, h => by
      simp only [loansOf, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := loansOf_sub as x h; simp_all

theorem loans_LN {p : Program} {F : Fn} (hF : F ∈ p.fns) {f : String} {args : List Arg} (hk : f ∉ keepNames p)
    (hs : .loanCall f args ∈ flattenBlock F.body) : ∀ x ∈ loansOf args, x ∈ loanedNames p := by
  intro x hx
  unfold loanedNames
  exact List.mem_flatMap.mpr ⟨F, hF, List.mem_flatMap.mpr ⟨_, hs, by simp only [hk, ↓reduceIte]; exact hx⟩⟩

theorem loansOf_eq (args : List Arg) : args.filterMap (fun | .loan x => some x | _ => none) = loansOf args := by
  induction args with
  | nil => rfl
  | cons a as ih => cases a <;> simp [loansOf, ih]

theorem cb_nc (l : List (String × Val)) : NC (forIn l PUnit.unit cbBody) := by
  refine NC.forIn' fun xv => ?_
  obtain ⟨x, v⟩ := xv
  simp only [cbBody]
  refine NC.bind' (lookup_nc x) fun b => ?_
  split
  · exact NC.bind' (conform_nc _ _) fun _ => NC.bind' (NC.modify' _) fun _ => NC.pure' _
  · exact NC.bind' (NC.stuck' _) fun _ => NC.pure' _

theorem loansOf_length : ∀ args : List Arg, (loansOf args).length ≤ args.length
  | [] => by simp [loansOf]
  | .value _ :: as => by simp only [loansOf, List.length_cons]; have := loansOf_length as; omega
  | .loan _ :: as => by simp only [loansOf, List.length_cons]; have := loansOf_length as; omega

theorem checkModes_good {fn : Fn} {args : List Arg} {s : St} {r : Except Signal Unit}
    (h : ((ExceptT.run (checkModes fn args)).run s).1 = r) (hg : GoodR Good5 r) : r = .ok () := by
  cases r with
  | ok u => rfl
  | error e => exact absurd hg (checkModes_so fn args s e h)

theorem Hoare.triv (x : M α) : Hoare (fun _ => True) x (fun _ _ => True) (fun _ _ => True) := by
  intro s _
  generalize (ExceptT.run x).run s = c
  obtain ⟨r, _⟩ := c
  cases r <;> trivial

theorem endPhase_len (cx : Ctx) (k : Nat) (fn : Fn) (res : Option Val) :
    Hoare (fun _ => True) (endPhase cx k fn res) (fun rf _ => rf.2.length = (fn.params.filter (·.isMutable)).length) (fun _ _ => True) := by
  unfold endPhase
  dsimp only
  have tail : ∀ (z : M PUnit), Hoare (fun _ => True) (do
      z
      let finals ← List.mapM (fun x => readVar x.name) (List.filter (fun x => x.isMutable) fn.params)
      pure (res, finals)) (fun rf _ => rf.2.length = (fn.params.filter (·.isMutable)).length) (fun _ _ => True) := by
    intro z
    refine Hoare.bind' (Hoare.triv z) fun _ => ?_
    refine Hoare.bind' (Hoare.mapM' (R := fun _ => True) fun _ _ =>
      Hoare.conseq (Hoare.triv _) (fun _ h => h) (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ h => h))
      fun fs => Hoare.pure' fun _ h => h.2.1
  split
  · exact Hoare.bind' (Hoare.triv _) fun _ => tail _
  · exact tail _

theorem callFn_len (cx : Ctx) (k : Nat) (fn : Fn) (vs : List Val) (s t : St) (r : Option Val) (fins : List Val)
    (h : (ExceptT.run (callFn cx k fn vs)).run s = (.ok (r, fins), t)) : fins.length = (fn.params.filter (·.isMutable)).length := by
  cases k with
  | zero => unfold callFn at h; cases h
  | succ k =>
      have H : Hoare (fun _ => True) (callInner cx k fn vs) (fun rf _ => rf.2.length = (fn.params.filter (·.isMutable)).length)
          (fun _ _ => True) := by
        rw [callInner_eq]
        exact Hoare.bind' (Hoare.triv _) fun _ => Hoare.bind' (Hoare.triv _) fun _ =>
          Hoare.bind' (Hoare.triv _) fun _ => Hoare.bind' (Hoare.triv _) fun res => endPhase_len cx k fn res
      -- a panic's unwind of the `mutable` parameters (#811) ends in a panic
      have H' : Hoare (fun _ => True) (unwindMut cx (callRelease cx k) fn vs (callInner cx k fn vs))
          (fun rf _ => rf.2.length = (fn.params.filter (·.isMutable)).length) (fun _ _ => True) :=
        Hoare.unwindMut' H fun _ => Hoare.bind' (Hoare.triv _) fun _ =>
          Hoare.bind' (Hoare.triv _) fun _ => Hoare.throw' fun _ _ => trivial
      rw [callFn_eq] at h
      by_cases hl : (fn.params.length != vs.length) = true
      · simp only [hl, ↓reduceIte] at h
        rw [run_bind_eq] at h
        cases h
      · simp only [hl, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
        -- `stackMut` (#811) either raises or leaves the state for the frame
        rw [run_bind_eq] at h
        revert h
        generalize (ExceptT.run (stackMut cx (callRelease cx k) fn vs)).run s = c0
        obtain ⟨rc0, s⟩ := c0
        cases rc0 with
        | error _ => intro h; cases h
        | ok _ =>
        intro h
        dsimp only at h
        rw [frameCall_run] at h
        split at h
        · cases h
        have := H' { s with env := [], stack := s.stack - 1 } trivial
        revert h this
        generalize (ExceptT.run (unwindMut cx (callRelease cx k) fn vs (callInner cx k fn vs))).run { s with env := [], stack := s.stack - 1 } = c
        obtain ⟨rc, tc⟩ := c
        cases rc with
        | error _ => intro h; cases h
        | ok rf => intro h hl'; cases h; exact hl'

/-- The rewrite's inner `case`: call the loan copy, then rebind under `#t`. -/
theorem inner_run {p : Program} (hc : Clean p) {o : Oracle} (fn : Fn) {f : String}
    (hfind : p.fns.find? (·.name == f) = some fn) (args : List Arg) (vs : List Val) (k : Nat) (st : St)
    (hargs : (ExceptT.run (evalArgs (cx1 p o) k (convArgs 0 args))).run st = (.ok vs, st)) :
    (ExceptT.run (execStmt (cx1 p o) (k + 3) (.case (.inject "#r" (.call (lname f) (convArgs 0 args)))
        [(.tag "#r" "#t", rebinds 0 (loansOf args))]))).run st =
      match (ExceptT.run (callFn (cx1 p o) k (loanFn (keepNames p) fn) vs)).run st with
      | (.ok r, t) => match r.1 with
        | some rec => (ExceptT.run (withScope (declare "#t" none rec >>= fun _ =>
            execBlock (cx1 p o) (k + 2) (rebinds 0 (loansOf args))))).run t
        | none => (.error (.stuck s!"{lname f} returns no value"), t)
      | (.error e, t) => (.error e, t) := by
  rw [execStmt, run_bind_eq, evalExpr, run_bind_eq, evalExpr, run_bind_eq, findFn_run, find_loan p hc f, hfind]
  dsimp only [Option.map]
  have hnm : (loanFn (keepNames p) fn).params.any (·.isMutable) = false := by simp [loanFn, plainParams]
  rw [hnm]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [run_bind_eq, hargs]
  dsimp only
  rw [run_bind_eq]
  generalize (ExceptT.run (callFn (cx1 p o) k (loanFn (keepNames p) fn) vs)).run st = c
  obtain ⟨r, t⟩ := c
  cases r with
  | error _ => rfl
  | ok r =>
      dsimp only
      cases r.1 with
      | none => rfl
      | some rec => rfl

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include hc ih hm

/-- A loan the rewrite turns into a copy-back. -/
theorem ss_loanCallN {F : Fn} (hF : F ∈ p.fns) {L : Option (List Param)} (hL : L = none ∨ L = some (muts F))
    (hmC : φ p n + fuelC p ≤ m + 1) (f : String) (args : List Arg) (hkf : f ∉ keepNames p)
    (hb : BOk p F [.loanCall f args]) :
    SS p F L (execStmt (cx0 p o) (n + 1) (.loanCall f args)) (execStmt (cx1 p o) (m + 1) (rwS (keepNames p) L (.loanCall f args))) := by
  obtain ⟨⟨_, hmemF⟩, hw⟩ := hb.head
  simp only [stmtWidth] at hw
  have hLN := loans_LN hF hkf hmemF
  have hC := fuelC_pos p
  have hφ : fuelC p ≤ φ p n := Nat.le_mul_of_pos_right _ (by omega)
  have hCw : fuelC p = 4 * width p + 16 := rfl
  rw [rwS, if_neg hkf, loanStmt, execStmt, execStmt]
  intro s0 s hS hg
  have hS' := hS
  obtain ⟨⟨hsame, henv⟩, hI, hLv⟩ := hS
  -- the function
  rw [run_bind_eq, findFn_run] at hg ⊢
  cases hfind : p.fns.find? (·.name == f) with
  | none => rw [hfind] at hg; exact hg.elim
  | some fn =>
  have hfn : fn ∈ p.fns := List.mem_of_find?_eq_some hfind
  have hkfn : keeps fn = false := by
    cases h : keeps fn
    · rfl
    · exact absurd ((keepNames_of_find hfind).mpr h) hkf
  rw [hfind] at hg
  dsimp only at hg ⊢
  -- the modes
  rw [run_bind_eq] at hg ⊢
  obtain ⟨rcm, hcm⟩ := checkModes_const fn args
  rw [hcm s0] at hg ⊢
  have hcm' := checkModes_good (fn := fn) (args := args) (s := s0) (by rw [hcm s0]) (by
    revert hg; cases rcm <;> first | exact fun _ => trivial | exact id)
  subst hcm'
  have hloanlen := checkModes_ok fn args s0 (by rw [hcm s0])
  dsimp only at hg ⊢
  -- the arguments
  obtain ⟨m1, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [run_bind_eq] at hg ⊢
  have hinj : evalExpr (cx1 p o) (m1 + 4) (.inject "#r" (chainE (valueArgs args))) =
      (do pure (Val.tagged "#r" (← evalExpr (cx1 p o) (m1 + 3) (chainE (valueArgs args))))) := by
    rw [evalExpr]
  rw [hinj, run_bind_eq, run_bind_eq]
  have key := ih.cargs (m1 + 3) (by omega) args s0 s ⟨hsame, henv⟩
  have hfa0 := callArgs_facts (cx0 p o) n args
  have henv1 := (eval_env (cx1 p o) (m1 + 3)).1 (chainE (valueArgs args)) s
  have henv0 := hfa0.1 s0
  have hnc0 := hfa0.2 s0
  have hlv := callArgs_loanVals (cx0 p o) n args s0
  unfold SimAt at key
  revert hg key henv1 henv0 hnc0 hlv
  generalize (ExceptT.run (evalCallArgs (cx0 p o) n args)).run s0 = c0
  generalize (ExceptT.run (evalExpr (cx1 p o) (m1 + 3) (chainE (valueArgs args)))).run s = c1
  obtain ⟨r1, t1⟩ := c0
  obtain ⟨r1', t1'⟩ := c1
  intro hg key henv1 henv0 hnc0 hlv
  simp only at henv1 henv0
  cases r1 with
  | error x =>
      obtain ⟨hres, hS1⟩ := key hg
      cases r1' with
      | ok _ => exact hres.elim
      | error x' =>
          have hxx : x = x' := hres
          subst hxx
          exact ⟨ESig_noCtl (hnc0 x rfl) _ _, hS1, henv1 ▸ hI, fun ps h => henv1 ▸ hLv ps h⟩
  | ok vs =>
  obtain ⟨hres, hS1⟩ := key trivial
  cases r1' with
  | error _ => exact hres.elim
  | ok c =>
  have hcv : c = chainV (pickVals args vs) := hres
  subst hcv
  dsimp only at hg ⊢
  -- the rewrite's outer `case` binds the value chain to `#a`
  have hpure : (ExceptT.run (pure (Val.tagged "#r" (chainV (pickVals args vs))) : M Val)).run t1' =
      (.ok (Val.tagged "#r" (chainV (pickVals args vs))), t1') := rfl
  rw [hpure]
  try dsimp only
  simp only [List.findSome?_cons, matchPat, beq_self_eq_true, ↓reduceIte, Option.map_some]
  try dsimp only
  rw [withScope_run]
  have ha : t1'.env.lookup "#a" = none := by
    rw [henv1]
    exact lookup_none_iff.mpr fun h => (hI.fresh _ h).1 (by show '#' ∈ "#a".toList; decide)
  rw [declare_bind_fresh ha]
  -- the inner statement
  rw [show m1 + 4 = (m1 + 3) + 1 from rfl, execBlock]
  have hB : ∀ (z : M PUnit) (st : St), (ExceptT.run (do z; execBlock (cx1 p o) (m1 + 3) [])).run st =
      match (ExceptT.run z).run st with
      | (.ok _, t) => (.ok (), t)
      | (.error e, t) => (.error e, t) := by
    intro z st
    rw [run_bind_eq]
    generalize (ExceptT.run z).run st = c
    obtain ⟨r, t⟩ := c
    cases r with
    | error _ => rfl
    | ok _ => rw [execBlock]; rfl; exact Nat.succ_ne_zero _
  rw [hB]
  obtain ⟨st1, hst1⟩ : ∃ st1 : St, st1 = { t1' with env := ("#a", ⟨none, some (chainV (pickVals args vs))⟩) :: t1'.env } :=
    ⟨_, rfl⟩
  rw [← hst1]
  have hli : LoanIn st1.env args vs := by
    rw [hst1]
    show LoanIn (("#a", _) :: t1'.env) args vs
    rw [henv1]
    exact loanIn_transfer henv hI _ (loanVals_in (hlv vs rfl))
  have hargs := eval_convArgs (cx1 p o) st1 none args vs [] (by rw [hst1]; simp [List.lookup_cons]) hli m1
    (by simp; have := Nat.le_mul_of_pos_right (fuelC p) (Nat.succ_pos n); unfold φ at hm; omega)
  rw [inner_run hc fn hfind args vs m1 st1 hargs]
  -- the call
  rw [run_bind_eq, attempt_run] at hg ⊢
  have hst1' : st1 = { t1 with env := st1.env } := by
    rw [hst1]; obtain ⟨h1, _⟩ := hS1; simp only at h1
    cases t1'; cases t1; simp only [St.mk.injEq] at h1 ⊢; exact ⟨trivial, h1.2⟩
  have key2 := ih.callL m1 (by omega) fn hfn hkfn vs t1 st1 hst1'
  unfold SimAt at key2
  revert hg key2
  generalize hc2 : (ExceptT.run (callFn (cx0 p o) n fn vs)).run t1 = c2
  generalize (ExceptT.run (callFn (cx1 p o) m1 (loanFn (keepNames p) fn) vs)).run st1 = c3
  obtain ⟨r2, t2⟩ := c2
  obtain ⟨r2', t2'⟩ := c3
  intro hg key2
  dsimp only at hg ⊢
  generalize hlo : List.filterMap _ args = lo at hg ⊢
  have hlo' : lo = loansOf args := by
    rw [← hlo]; exact loansOf_eq args
  subst hlo'
  have hS1' : (KS p F L).S t1 { t1' with env := t1'.env } := ⟨hS1, henv1 ▸ hI, fun ps h => henv1 ▸ hLv ps h⟩
  cases r2 with
  | ok rf =>
      obtain ⟨res, finals⟩ := rf
      obtain ⟨hres2, hs2, he2, he2'⟩ := key2 trivial
      cases r2' with
      | error _ => exact hres2.elim
      | ok rf' =>
      have hrl : rf'.1 = some (recV (res.getD (.bool true)) finals) := hres2
      simp only at hs2 he2 he2'
      dsimp only at hg ⊢
      rw [hrl]
      dsimp only
      rw [withScope_run]
      have ht : t2'.env.lookup "#t" = none := by
        rw [he2', hst1]
        show (List.lookup "#t" (("#a", _) :: t1'.env)) = none
        rw [List.lookup_cons, beq_false_of_ne (by decide), henv1]
        exact lookup_none_iff.mpr fun h => (hI.fresh _ h).1 (by show '#' ∈ "#t".toList; decide)
      rw [declare_bind_fresh ht]
      rw [run_bind_eq] at hg ⊢
      rw [forIn_congr_body] at hg
      rw [forIn_congr_body]
      rotate_left
      · intro x v; rfl
      · intro x v; rfl
      have hfl : (loansOf args).length ≤ finals.length := by
        rw [callFn_len _ _ _ _ _ _ _ _ hc2, ← hloanlen]
        exact Nat.le_refl _
      have hRR : RR p F L [("#t", ⟨none, some (recV (res.getD (.bool true)) finals)⟩),
          ("#a", ⟨none, some (chainV (pickVals args vs))⟩)] (s.env.map Prod.fst) t2
          { t2' with env := ("#t", ⟨none, some (recV (res.getD (.bool true)) finals)⟩) :: t2'.env } := by
        refine ⟨by rw [hs2], s.env, by rw [he2', hst1, henv1]; rfl, rfl, ⟨⟨?_, by rw [he2, henv0]; exact henv⟩, hI, hLv⟩⟩
        cases t2; cases t2'; simp only [St.mk.injEq] at hs2 ⊢; exact ⟨trivial, hs2.2⟩
      have hlA : (loansOf args).length ≤ args.length := loansOf_length args
      have hgf : GoodR Good5 ((ExceptT.run (forIn ((loansOf args).zip (finals.drop 0)) PUnit.unit cbBody)).run t2).1 := by
        rw [List.drop_zero]
        revert hg
        generalize (ExceptT.run (forIn ((loansOf args).zip finals) PUnit.unit cbBody)).run t2 = c
        obtain ⟨rr, tt⟩ := c
        cases rr <;> exact id
      have hrb := rebinds_sim (o := o) (res.getD (.bool true)) finals _ (s.env.map Prod.fst) (loansOf args) 0 (m1 + 2)
        t2 _ hRR (by simpa using hfl) hLN (by have := Nat.le_mul_of_pos_right (fuelC p) (Nat.succ_pos n); unfold φ at hm; omega) hgf
      rw [List.drop_zero] at hrb
      obtain ⟨hr1, hs3, E', hE', hN', hS3⟩ := hrb
      have hncb := cb_nc ((loansOf args).zip finals) t2
      revert hg hr1 hs3 hE' hN' hS3 hncb
      generalize (ExceptT.run (forIn ((loansOf args).zip finals) PUnit.unit cbBody)).run t2 = c4
      generalize (ExceptT.run (execBlock (cx1 p o) (m1 + 2) (rebinds 0 (loansOf args)))).run
        { t2' with env := ("#t", ⟨none, some (recV (res.getD (.bool true)) finals)⟩) :: t2'.env } = c5
      obtain ⟨r4, t4⟩ := c4
      obtain ⟨r5, t5⟩ := c5
      intro hg hr1 hs3 hE' hN' hS3 hncb
      simp only at hr1 hs3 hE' hS3
      subst r5
      have hlenE : E'.length = s.env.length := by
        have := congrArg List.length hN'; simpa using this
      have hlen2 : t2'.env.length = s.env.length + 1 := by rw [he2', hst1, henv1]; rfl
      have hlen1 : t1'.env.length = s.env.length := by rw [henv1]
      have hdrop1 : (t5.env.drop (t5.env.length - t2'.env.length)) = ("#a", ⟨none, some (chainV (pickVals args vs))⟩) :: E' := by
        rw [hE', hlen2]; simp [hlenE]
      have hfin : List.drop ((List.drop (t5.env.length - t2'.env.length) t5.env).length - t1'.env.length)
          (List.drop (t5.env.length - t2'.env.length) t5.env) = E' := by
        rw [hdrop1, hlen1]; simp [hlenE]
      cases r4 with
      | error e4 =>
          dsimp only at hg ⊢
          rw [hfin]
          exact ⟨ESig_noCtl (hncb e4 rfl) _ _, hS3⟩
      | ok u4 =>
          dsimp only at hg ⊢
          rw [hfin]
          exact ⟨trivial, hS3⟩
  | error e2 =>
      have hnc2 := (nc (cx0 p o) n).2.2.2 fn vs t1 e2 (by rw [hc2])
      have hdrop0 : (st1.env.drop (st1.env.length - t1'.env.length)) = t1'.env := by
        rw [hst1]; simp
      by_cases hg2 : Good5 e2
      · obtain ⟨hres2, hs2, he2, he2'⟩ := key2 hg2
        cases r2' with
        | ok _ => exact hres2.elim
        | error e2' =>
        have hee : e2 = e2' := hres2
        subst hee
        simp only at hs2 he2 he2'
        have hS2 : (KS p F L).S t2 { t2' with env := s.env } := by
          refine ⟨⟨?_, by rw [he2, henv0]; exact henv⟩, hI, hLv⟩
          cases t2; cases t2'; simp only [St.mk.injEq] at hs2 ⊢; exact ⟨trivial, hs2.2⟩
        cases e2 with
        | panic q =>
            dsimp only at hg ⊢
            rw [run_bind_eq] at hg ⊢
            rw [forIn_congr_kill] at hg
            rw [forIn_congr_kill]
            rotate_left
            · intro x; rfl
            · intro x; rfl
            rw [kills_run] at hg ⊢
            dsimp only
            rw [he2', hdrop0, henv1]
            refine ⟨ESig_nr (fun _ h => by cases h) _ _, ⟨⟨?_, ?_⟩, hI, hLv⟩⟩
            · cases t2; cases t2'; simp only [St.mk.injEq] at hs2 ⊢; exact ⟨trivial, hs2.2⟩
            · show EnvRev _ (killAll (loansOf args) t2.env) s.env
              rw [he2, henv0]
              exact EnvRev.killAll _ henv hLN
        | fatal =>
            dsimp only at hg ⊢
            rw [he2', hdrop0, henv1]
            exact ⟨ESig_nr (fun _ h => by cases h) _ _, hS2⟩
        | ret v => exact (hnc2).elim
        | exit => exact (hnc2).elim
        | next => exact (hnc2).elim
        | stuck _ => exact hg2.elim
        | fuel => exact hg2.elim
      · exfalso
        cases e2 <;> first | exact hg2 trivial | exact hg

end succ

end Deloan
end Core
