/-
Featherweight Brava — T5: kept loans (#811).

A loan of a function whose `mutable` parameters carry handles (`keeps`) stays a loan in the
rewrite, and the plain copy keeps those parameters `mutable` (`plainFn`). Both runs then call
functions with the same parameters on the same arguments: `stackMut` and `unwindMut` release the
same units (`lentUnitsOf` reads the lent parameters, whose names no copied-back loan lends, so
their values are equal in both frames, `lentUnitsOf_rev`), the release steps are related unit by
unit (`sx_step`), and the caller copies back (`cbBody`) and kills alike.
-/
import Featherweight.T5LC2

namespace Core
namespace Deloan

open Core.Proof

/-! ## The units a panicking kept call releases -/

theorem lentUnitsOf_deloan (p : Program) (env : BEnv) :
    ∀ zs : List (Param × Val), lentUnitsOf (deloan p) env zs = (lentUnitsOf p env zs).map (mapU p)
  | [] => rfl
  | (q, v) :: qs => by
      simp only [lentUnitsOf, List.map_append, lentUnitsOf_deloan p env qs]
      congr 1
      by_cases hc : (q.isMutable && q.ty.hasHandle) = true
      · simp only [hc, ↓reduceIte]
        cases hl : env.lookup q.name with
        | none => exact relUnits_deloan p v
        | some b =>
            obtain ⟨bt, bv⟩ := b
            cases bv with
            | none => rfl
            | some w => exact relUnits_deloan p w
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.map_nil]

theorem lentUnitsOf_in (p : Program) (env : BEnv) :
    ∀ zs : List (Param × Val), ∀ u ∈ lentUnitsOf p env zs, UnitIn p u
  | [], _, h => by cases h
  | (q, v) :: qs, u, h => by
      simp only [lentUnitsOf, List.mem_append] at h
      rcases h with h | h
      · by_cases hc : (q.isMutable && q.ty.hasHandle) = true
        · simp only [hc, ↓reduceIte] at h
          revert h
          cases env.lookup q.name with
          | none => exact relUnits_in p v u
          | some b =>
              obtain ⟨bt, bv⟩ := b
              cases bv with
              | none => intro h; cases h
              | some w => exact relUnits_in p w u
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · exact lentUnitsOf_in p env qs u h

/-- The lent parameters hold the same values in two related frames when no copied-back loan lends
their names. -/
theorem lentUnitsOf_rev {LN : List String} (prog : Program) {e0 e : BEnv} (hr : EnvRev LN e0 e) :
    ∀ zs : List (Param × Val), (∀ z ∈ zs, (z.1.isMutable && z.1.ty.hasHandle) = true → z.1.name ∉ LN) →
      lentUnitsOf prog e zs = lentUnitsOf prog e0 zs
  | [], _ => rfl
  | (q, v) :: qs, hq => by
      simp only [lentUnitsOf]
      rw [lentUnitsOf_rev prog hr qs fun z hz => hq z (List.mem_cons_of_mem _ hz)]
      congr 1
      by_cases hc : (q.isMutable && q.ty.hasHandle) = true
      · simp only [hc, ↓reduceIte]
        have hn := hq (q, v) (List.mem_cons_self ..) hc
        rcases EnvRev.lookup hr q.name with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _, _, hb⟩
        · rw [h1, h2]
        · rw [h1, h2]
          rcases hb with hb | ⟨_, hm⟩
          · obtain ⟨bt, bv⟩ := b
            obtain ⟨bt0, bv0⟩ := b0
            simp only at hb
            subst hb
            cases bv <;> rfl
          · exact absurd hm hn
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- In a clean program, a kept function's lent parameters carry names no copied-back loan lends. -/
theorem keep_names {p : Program} (hc : Clean p) {fn : Fn} (hfn : fn ∈ p.fns) (vs : List Val) :
    ∀ z ∈ fn.params.zip vs, (z.1.isMutable && z.1.ty.hasHandle) = true → z.1.name ∉ loanedNames p := by
  intro z hz h
  simp only [Bool.and_eq_true] at h
  have hq := (List.of_mem_zip hz).1
  rcases ((hc fn hfn).2.1 z.1 hq).2.2 h.1 with hl | ⟨_, hn⟩
  · rw [hl.2] at h; exact absurd h.2 Bool.false_ne_true
  · exact hn

theorem stackMut_params {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {g fn : Fn} {vs : List Val}
    (h : g.params = fn.params) : stackMut cx call g vs = stackMut cx call fn vs := by
  unfold stackMut; rw [h]

theorem unwindMut_params {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {g fn : Fn} {vs : List Val}
    {α : Type} (x : M α) (h : g.params = fn.params) : unwindMut cx call g vs x = unwindMut cx call fn vs x := by
  unfold unwindMut; rw [h]

theorem lentUnits_run (prog : Program) (ps : List (Param × Val)) (s : St) :
    (ExceptT.run (lentUnits prog ps)).run s = (.ok (lentUnitsOf prog s.env ps), s) := rfl

theorem plainK_params {K : List String} {fn : Fn} (hk : keeps fn = true) : (plainFn K fn).params = fn.params := by
  simp [plainFn, hk]

theorem bindParams_plain' {g fn : Fn} (h : g.params = fn.params) (vs : List Val) :
    bindParams g vs = bindParams fn vs := by
  unfold bindParams; rw [h]

/-- The lookup of a kept loan's function: the plain copy of the function `findFn` finds. -/
theorem findFn_relK {p : Program} (hc : Clean p) {o : Oracle} {K : RelK} (f : String)
    (hG : ∀ m, ¬ K.G (.stuck m)) :
    Sim K (fun fn fn' => fn ∈ p.fns ∧ fn' = plainFn (keepNames p) fn ∧ p.fns.find? (·.name == f) = some fn)
      (findFn (cx0 p o) f) (findFn (cx1 p o) f) := by
  intro s0 s hS hg
  rw [findFn_run] at hg ⊢
  rw [findFn_run]
  dsimp only at hg ⊢
  cases h : p.fns.find? (·.name == f) with
  | none => rw [h] at hg; exact (hG _ hg).elim
  | some fn =>
      rcases find_plain p hc f with h' | h'
      · rw [h', h]
        exact ⟨⟨List.mem_of_find?_eq_some h, rfl, rfl⟩, hS⟩
      · rw [h] at h'; cases h'

theorem checkModes_plainK {K : List String} {fn : Fn} (hk : keeps fn = true) (args : List Arg) :
    checkModes (plainFn K fn) args = checkModes fn args := by
  unfold checkModes; rw [plainK_params hk]; rfl

theorem loan_mem : ∀ {args : List Arg} {x : String}, Arg.loan x ∈ args → x ∈ loansOf args
  | [], _, h => by cases h
  | .value _ :: as, x, h => by
      simp only [loansOf]
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact loan_mem h
  | .loan y :: as, x, h => by
      simp only [loansOf, List.mem_cons]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact .inl rfl
      · exact .inr (loan_mem h)

/-! ## The copy-back of a kept loan -/

theorem SS.cbBody' {p : Program} {F : Fn} {L : Option (List Param)} (xv : String × Val) :
    SS p F L (cbBody xv PUnit.unit) (cbBody xv PUnit.unit) := by
  obtain ⟨x, v⟩ := xv
  intro s0 s hS hg
  obtain ⟨⟨hsame, henv⟩, hI, hLv⟩ := hS
  rcases EnvRev.lookup henv x with ⟨h1, _⟩ | ⟨b0, b, h1, h2, _, hty, _⟩
  · exfalso
    simp only [cbBody] at hg
    rw [run_bind_eq, lookup_run, h1] at hg
    exact hg
  · cases ht : b0.ty with
    | none =>
        exfalso
        simp only [cbBody] at hg
        rw [run_bind_eq, lookup_run, h1] at hg
        dsimp only at hg
        rw [ht] at hg
        exact hg
    | some t =>
        have hbt : b.ty = some t := by rw [hty, ht]
        rw [cb_run x v s0 b0 h1 t ht] at hg ⊢
        rw [cb_run x v s b h2 t hbt]
        have hcs := conform_spec t v s0 s0 rfl
        obtain ⟨r, hr⟩ := conform_const t v
        rw [hr s0] at hg hcs ⊢
        rw [hr s]
        cases r with
        | error ec =>
            exact ⟨ESig_noCtl (conform_nc t v s0 ec (by rw [hr s0])) _ _, ⟨hsame, henv⟩, hI, hLv⟩
        | ok v' =>
            have hok : ConformOk t v v' := hcs.2
            refine ⟨rfl, ⟨by rw [hsame], EnvRev.update x _ henv⟩, hI.update fun b' w hm hw t' hb' hpos => ?_,
              fun ps h => (hLv ps h).update x v'⟩
            have := lookup_of_mem_nd hI.nd hm
            rw [h2] at this
            cases this
            cases hw
            rw [hbt] at hb'
            cases hb'
            exact hok.1 hpos

theorem evalCallArgs_cons (cx : Ctx) (n : Nat) (a : Arg) (as : List Arg) :
    evalCallArgs cx (n + 1) (a :: as) = (do
      let v ← match a with
        | .value e => evalExpr cx n e
        | .loan x => readVar x
      pure (v :: (← evalCallArgs cx n as))) := rfl

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include hc ih hm

theorem cargsK_succ (args : List Arg) :
    SX (loanedNames p) false (evalCallArgs (cx0 p o) (n + 1) args) (evalCallArgs (cx1 p o) (m + 1) args) := by
  cases args with
  | nil => exact SX.pure' _
  | cons a as =>
      rw [evalCallArgs_cons, evalCallArgs_cons]
      cases a with
      | value e =>
          dsimp only
          exact SX.bind' (ih.expr false m hm e) fun v => SX.bind' (ih.cargsK m hm as) fun _ => SX.pure' _
      | loan x =>
          dsimp only
          exact SX.bind' (SX.readVar' x fun h => by cases h) fun v =>
            SX.bind' (ih.cargsK m hm as) fun _ => SX.pure' _

/-- The end of a kept call: the same `ensure` and the same finals. -/
theorem sx_endPhase_keep (fn : Fn) (hk : keeps fn = true) (res : Option Val) :
    SX (loanedNames p) false (endPhase (cx0 p o) n fn res) (endPhase (cx1 p o) m (plainFn (keepNames p) fn) res) := by
  have hpp := plainK_params (K := keepNames p) hk
  have hen : (plainFn (keepNames p) fn).ensure = fn.ensure := rfl
  unfold endPhase
  rw [hpp, hen]
  have hid : ∀ l : List Expr, l.map (sub false) = l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, ih]; rfl
  have hens := sx_ensures hc ih hm fn false fn.ensure (by rw [hid])
  have tail := SX.bind' hens fun _ =>
    SX.bind' (SX.mapM' (LN := loanedNames p) (w := false)
      (f := fun x : Param => readVar x.name) (g := fun x : Param => readVar x.name)
      (l := fn.params.filter (·.isMutable)) fun q _ => SX.readVar' q.name fun h => by cases h)
      fun fins => SX.pure' (LN := loanedNames p) (w := false) (res, fins)
  dsimp only
  split
  · exact SX.bind' (SX.declare' _ _ _) fun _ => tail
  · exact tail

/-- The inside of a kept call: related from the empty frame to the end, frames related. -/
theorem inner_keep (fn : Fn) (hfn : fn ∈ p.fns) (hk : keeps fn = true) (vs : List Val) :
    Sim2 (KS p fn none) (KX (loanedNames p) false) (fun a b => a = b)
      (callInner (cx0 p o) n fn vs) (callInner (cx1 p o) m (plainFn (keepNames p) fn) vs) := by
  rw [callInner_eq, callInner_eq, bindParams_plain' (g := plainFn (keepNames p) fn) (plainK_params hk)]
  have hE : ∀ e e' t0 t, (KS p fn none).G e → (KS p fn none).E e e' t0 t → (KS p fn none).S t0 t →
      (KX (loanedNames p) false).G e ∧ (KX (loanedNames p) false).E e e' t0 t ∧
        (KX (loanedNames p) false).S t0 t := fun e e' t0 t hg he hs => ⟨hg, he, hs.1⟩
  refine Sim2.bindTo (SS.bindParams' hc hfn vs) (fun _ _ _ => ?_) hE (fun _ h => h)
  refine Sim2.bindTo (ss_reqLoop hc ih hm fn (plainFn (keepNames p) fn) rfl) (fun _ _ _ => ?_) hE (fun _ h => h)
  refine Sim2.attemptTo (ih.block fn hfn none (.inl rfl) m hm fn.body (bok_body hc hfn))
    (fun r r' t0 t hg hs hr => ?_) (fun e he => ?_)
  · have : r' = r := by
      cases r <;> cases r' <;> first | rfl | exact hr.elim | (cases hr; rfl)
    subst r'
    rw [resultOf_plain]
    exact (Sim.bind' (SX.resultOf' fn r) fun a b h => by subst h; exact sx_endPhase_keep hc ih hm fn hk a) t0 t hs.1
  · cases e <;> first | exact absurd trivial he | exact Bad.bindL (Bad.throw' he)

/-- `unwindMut` of a kept call: on a panic both runs release the same units. -/
theorem unwind_keep (fn : Fn) (hfn : fn ∈ p.fns) (hk : keeps fn = true) (vs : List Val)
    {X Y : M (Option Val × List Val)} {s0 s : St}
    (h : SimAt (KX (loanedNames p) false) (fun a b => a = b) s0 s X Y) :
    SimAt KE (fun a b => a = b) s0 s (unwindMut (cx0 p o) (callRelease (cx0 p o) n) fn vs X)
      (unwindMut (cx1 p o) (callRelease (cx1 p o) m) fn vs Y) := by
  have hk' : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true := hk
  unfold unwindMut
  simp only [hk', ↓reduceIte]
  have key : ∀ q, SX (loanedNames p) false
      (lentUnits (cx0 p o).prog (fn.params.zip vs) >>= fun us =>
        releaseUnwind (relStepOf (cx0 p o) (callRelease (cx0 p o) n)) q us >>= fun q' =>
          (throw (Signal.panic q') : M (Option Val × List Val)))
      (lentUnits (cx1 p o).prog (fn.params.zip vs) >>= fun us =>
        releaseUnwind (relStepOf (cx1 p o) (callRelease (cx1 p o) m)) q us >>= fun q' =>
          (throw (Signal.panic q') : M (Option Val × List Val))) := by
    intro q u0 u hU
    unfold SimAt
    rw [run_bind_eq, lentUnits_run, run_bind_eq, lentUnits_run]
    dsimp only
    rw [lentUnitsOf_deloan, lentUnitsOf_rev p hU.2 _ (keep_names hc hfn vs), releaseUnwind_map]
    exact (SX.bind' (Sim.releaseUnwindG _ (fun u' hu => sx_step ih hm u' (lentUnitsOf_in p u0.env _ u' hu)) q)
      fun _ => SX.throw' _) u0 u hU
  unfold SimAt at h ⊢
  rw [run_bind_eq, run_bind_eq, attempt_run, attempt_run]
  revert h
  generalize (ExceptT.run X).run s0 = c0
  generalize (ExceptT.run Y).run s = c1
  obtain ⟨r0, t0⟩ := c0
  obtain ⟨r1, t1⟩ := c1
  intro h hg
  dsimp only at hg ⊢
  cases r0 with
  | ok a =>
      obtain ⟨hr, hS⟩ := h trivial
      cases r1 with
      | error _ => exact hr.elim
      | ok b => exact ⟨hr, hS.1⟩
  | error e =>
      cases r1 with
      | ok b =>
          exfalso
          have hgood : GoodR Good5 (Except.error e : Except Signal (Option Val × List Val)) := by
            cases e with
            | panic _ => trivial
            | _ => exact hg
          exact (h hgood).1
      | error e' =>
          cases e with
          | panic q =>
              obtain ⟨hr, hS⟩ := h trivial
              have hee : Signal.panic q = e' := hr
              subst hee
              obtain ⟨h1, h2⟩ := key q t0 t1 hS hg
              exact ⟨h1, h2.1⟩
          | _ =>
              obtain ⟨hr, hS⟩ := h hg
              have hee := hr
              subst hee
              exact ⟨rfl, hS.1⟩

/-- **A kept call** runs the plain copy with the same parameters: the same result and finals. -/
theorem call_succK (w : Bool) (fn : Fn) (hfn : fn ∈ p.fns) (hk : keeps fn = true) (vs : List Val) :
    SX (loanedNames p) w (callFn (cx0 p o) (n + 1) fn vs) (callFn (cx1 p o) (m + 1) (plainFn (keepNames p) fn) vs) := by
  have hpp := plainK_params (K := keepNames p) hk
  have hk' : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = true := hk
  rw [callFn_eq, callFn_eq, stackMut_params hpp, unwindMut_params _ hpp, hpp]
  by_cases hc' : (fn.params.length != vs.length) = true
  · simp only [hc', ↓reduceIte]
    exact Sim.ofBad (Bad.bindL (bad_stuck _))
  · simp only [hc', Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine SX.bind' ?_ fun _ => ?_
    · unfold stackMut
      simp only [hk', ↓reduceIte]
      refine SX.getIf ?_ (SX.pure' _)
      rw [lentUnitsOf_deloan, releaseUnwind_map]
      exact SX.bind' (Sim.releaseUnwindG _ (fun u hu => sx_step ih hm u (lentUnitsOf_in p [] _ u hu)) _)
        fun _ => SX.throw' _
    · refine frame5 fun s0 s he hs => ?_
      subst s
      have hS : (KS p fn none).S s0 s0 := ⟨⟨rfl, by rw [he]; exact .nil⟩, by rw [he]; exact Inv.nil p fn,
        fun _ h => by cases h⟩
      exact unwind_keep hc ih hm fn hfn hk vs (inner_keep hc ih hm fn hfn hk vs s0 s0 hS)

/-- **A kept loan** (#811): both runs call the same parameters, then copy back or kill alike. -/
theorem ss_loanCallK {F : Fn} {L : Option (List Param)} (hL : L = none ∨ L = some (muts F))
    (f : String) (args : List Arg) (hkf : f ∈ keepNames p) (hb : BOk p F [.loanCall f args]) :
    SS p F L (execStmt (cx0 p o) (n + 1) (.loanCall f args))
      (execStmt (cx1 p o) (m + 1) (rwS (keepNames p) L (.loanCall f args))) := by
  obtain ⟨⟨hok, _⟩, _⟩ := hb.head
  have hx : ∀ x ∈ loansOf args, ∀ ps, L = some ps → x ∉ ps.map (·.name) := fun x hx ps hps => by
    rcases hL with hl | hl <;> rw [hl] at hps <;> cases hps
    exact hok hkf x hx
  rw [rwS, if_pos hkf, execStmt, execStmt]
  refine Sim.bind' (findFn_relK hc f fun _ h => h) fun fn fn' ⟨hfn, he, hfind⟩ => ?_
  subst he
  have hk : keeps fn = true := (keepNames_of_find hfind).mp hkf
  rw [checkModes_plainK hk]
  refine SS.bind' (SS.ofConstNC (checkModes_const fn args) (by unfold checkModes; ncp)) fun _ => ?_
  refine SS.bind' (SS.ofSX (ih.cargsK m hm args) (callArgs_facts _ n args).2 (callArgs_facts _ m args).1)
    fun vs => ?_
  dsimp only
  refine Sim.attemptBind (SS.ofSX (ih.callK false m hm fn hfn hk vs) ((nc _ n).2.2.2 fn vs) (callFn_env _ m _ vs))
    (fun r r' _ => .inr fun t0 t hT hr => ?_) (fun e he => ?_)
  · cases r with
    | ok a =>
        cases r' with
        | error _ => exact hr.elim
        | ok b =>
            have hab : b = a := hr.symm
            subst hab
            dsimp only
            rw [forIn_congr_body]
            rotate_left
            · intro x v; rfl
            exact (SS.bind' (SS.forIn' fun xv _ => SS.cbBody' xv) fun _ => SS.pure' _) t0 t hT
    | error e =>
        cases r' with
        | ok _ => exact hr.elim
        | error e' =>
            have hee : ESig p F L e e' t0 t := hr
            have hcase : e' = e ∨ ∃ v x, e = .ret v ∧ e' = .ret x := by
              rcases hL with hl | hl
              · subst hl; exact .inl hee.symm
              · subst hl
                rcases hee with ⟨h1, _⟩ | ⟨v, fins, _, h1, h2, _⟩
                · exact .inl h1.symm
                · exact .inr ⟨v, _, h1, h2⟩
            rcases hcase with h1 | ⟨v, x, h1, h2⟩
            · subst e'
              cases e with
              | panic q =>
                  dsimp only
                  rw [forIn_congr_kill]
                  rotate_left
                  · intro x; rfl
                  refine (SS.bind' (SS.forIn' fun x hxm => ?_) fun _ => SS.throw' fun _ h => by cases h) t0 t hT
                  obtain ⟨a, ha, hax⟩ := List.mem_filterMap.mp hxm
                  cases a with
                  | value _ => exact absurd hax (by simp)
                  | loan y =>
                      have hy : y = x := by simpa using hax
                      subst hy
                      exact SS.bind' (SS.setValNone' (hx y (loan_mem ha))) fun _ => SS.pure' _
              | _ => exact SimAt.throwRel hT hee
            · subst h1; subst h2
              exact SimAt.throwRel hT hee
  · cases e <;> first | exact absurd trivial he | exact Bad.throw' he

end succ

end Deloan
end Core
