/-
Featherweight Brava — T5: release units and release calls (LEAN-RELEASE-BODY stage 5).

A value releases the same units in both programs, except that a call unit of the
original's release function `fn` is a call of its plain copy `plainFn (keepNames p) fn` in the rewrite
(`relUnits_deloan`: the rewrite's `releaseFn` finds the plain copy; a loan copy releases
nothing). The release machinery (`releaseAll`, `releaseUnwind`) relates over related steps
(`Sim.releaseAllG`, `Sim.releaseUnwindG`), and a release call relates to the plain copy's
(`rel_succ`, the analogue of `call_succ`: a frame, the parameters bound alike, the body by
the induction, the consumed parameters read alike).
-/
import Featherweight.T5Call2

namespace Core
namespace Deloan

open Core.Proof

/-! ## The units of the two programs -/

/-- A unit of the original as the rewrite releases it. -/
def mapU (p : Program) : RelUnit → RelUnit
  | .handle h => .handle h
  | .call fn vs => .call (plainFn (keepNames p) fn) vs

theorem releaseFn_deloan (p : Program) (r : String) :
    (deloan p).releaseFn r = (p.releaseFn r).map (plainFn (keepNames p)) := by
  unfold Program.releaseFn deloan
  simp only [List.find?_append, List.find?_map]
  have h1 : ((fun x : Fn => x.releases == some r) ∘ plainFn (keepNames p)) = (·.releases == some r) := rfl
  have h2 : List.find? ((fun x : Fn => x.releases == some r) ∘ loanFn (keepNames p)) p.fns = none := by
    rw [List.find?_eq_none]; intro fn _; simp [loanFn]
  rw [h1, h2]
  cases p.fns.find? (·.releases == some r) <;> rfl

mutual
theorem relUnits_deloan (p : Program) : ∀ v : Val, Val.relUnits (deloan p) v = (Val.relUnits p v).map (mapU p)
  | .handle h => by rw [Val.relUnits, Val.relUnits]; rfl
  | .record r fvs => by
      rw [Val.relUnits, Val.relUnits, releaseFn_deloan]
      cases p.releaseFn r with
      | some fn => rfl
      | none => exact relUnitsFields_deloan p fvs
  | .tagged _ v => by rw [Val.relUnits, Val.relUnits]; exact relUnits_deloan p v
  | .some v => by rw [Val.relUnits, Val.relUnits]; exact relUnits_deloan p v
  | .closure _ v => by rw [Val.relUnits, Val.relUnits]; exact relUnits_deloan p v
  | .iter v _ => by rw [Val.relUnits, Val.relUnits]; exact relUnits_deloan p v
  | .list vs => by rw [Val.relUnits, Val.relUnits]; exact relUnitsList_deloan p vs
  | .set vs => by rw [Val.relUnits, Val.relUnits]; exact relUnitsList_deloan p vs
  | .map es => by rw [Val.relUnits, Val.relUnits]; exact relUnitsPairs_deloan p es
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none => by
      rw [Val.relUnits, Val.relUnits]; rfl

theorem relUnitsFields_deloan (p : Program) : ∀ fs : List (String × Val),
    Val.relUnitsFields (deloan p) fs = (Val.relUnitsFields p fs).map (mapU p)
  | [] => rfl
  | (_, v) :: fs => by
      rw [Val.relUnitsFields, Val.relUnitsFields, List.map_append, relUnits_deloan p v,
        relUnitsFields_deloan p fs]

theorem relUnitsList_deloan (p : Program) : ∀ vs : List Val,
    Val.relUnitsList (deloan p) vs = (Val.relUnitsList p vs).map (mapU p)
  | [] => rfl
  | v :: vs => by
      rw [Val.relUnitsList, Val.relUnitsList, List.map_append, relUnits_deloan p v,
        relUnitsList_deloan p vs]

theorem relUnitsPairs_deloan (p : Program) : ∀ es : List (Val × Val),
    Val.relUnitsPairs (deloan p) es = (Val.relUnitsPairs p es).map (mapU p)
  | [] => rfl
  | (k, v) :: es => by
      rw [Val.relUnitsPairs, Val.relUnitsPairs, List.map_append, List.map_append, relUnits_deloan p k,
        relUnits_deloan p v, relUnitsPairs_deloan p es]
end

/-- A unit of `p`: a call unit calls a function of `p`. -/
def UnitIn (p : Program) (u : RelUnit) : Prop := ∀ fn vs, u = .call fn vs → fn ∈ p.fns ∧ fn.releases.isSome

theorem unitIn_append {p : Program} {a b : List RelUnit} (ha : ∀ u ∈ a, UnitIn p u) (hb : ∀ u ∈ b, UnitIn p u) :
    ∀ u ∈ a ++ b, UnitIn p u := fun u hu => (List.mem_append.mp hu).elim (ha u) (hb u)

mutual
theorem relUnits_in (p : Program) : ∀ v : Val, ∀ u ∈ Val.relUnits p v, UnitIn p u
  | .handle h => by rw [Val.relUnits]; intro u hu fn vs he; simp at hu; subst hu; cases he
  | .record r fvs => by
      rw [Val.relUnits]
      cases hr : p.releaseFn r with
      | some fn =>
          intro u hu fn' vs he
          simp only [List.mem_singleton] at hu
          subst hu; cases he
          refine ⟨List.mem_of_find?_eq_some hr, ?_⟩
          have := List.find?_some hr
          simp only [beq_iff_eq] at this
          rw [this]; rfl
      | none => exact relUnitsFields_in p fvs
  | .tagged _ v => by rw [Val.relUnits]; exact relUnits_in p v
  | .some v => by rw [Val.relUnits]; exact relUnits_in p v
  | .closure _ v => by rw [Val.relUnits]; exact relUnits_in p v
  | .iter v _ => by rw [Val.relUnits]; exact relUnits_in p v
  | .list vs => by rw [Val.relUnits]; exact relUnitsList_in p vs
  | .set vs => by rw [Val.relUnits]; exact relUnitsList_in p vs
  | .map es => by rw [Val.relUnits]; exact relUnitsPairs_in p es
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none => by
      rw [Val.relUnits]; intro u hu; cases hu

theorem relUnitsFields_in (p : Program) : ∀ fs : List (String × Val), ∀ u ∈ Val.relUnitsFields p fs, UnitIn p u
  | [] => fun u hu => by cases hu
  | (_, v) :: fs => by rw [Val.relUnitsFields]; exact unitIn_append (relUnits_in p v) (relUnitsFields_in p fs)

theorem relUnitsList_in (p : Program) : ∀ vs : List Val, ∀ u ∈ Val.relUnitsList p vs, UnitIn p u
  | [] => fun u hu => by cases hu
  | v :: vs => by rw [Val.relUnitsList]; exact unitIn_append (relUnits_in p v) (relUnitsList_in p vs)

theorem relUnitsPairs_in (p : Program) : ∀ es : List (Val × Val), ∀ u ∈ Val.relUnitsPairs p es, UnitIn p u
  | [] => fun u hu => by cases hu
  | (k, v) :: es => by
      rw [Val.relUnitsPairs]
      exact unitIn_append (unitIn_append (relUnits_in p k) (relUnits_in p v)) (relUnitsPairs_in p es)
end

/-! ## Values that release nothing -/


/-- No release function of a clean program releases a record of the rewrite's (`#…`). -/
theorem releaseFn_hash {p : Program} (hc : Clean p) {r : String} (hr : '#' ∈ r.toList) : p.releaseFn r = none := by
  unfold Program.releaseFn
  rw [List.find?_eq_none]
  intro fn hfn he
  have he' : fn.releases = some r := by simpa using he
  exact ((hc fn hfn).2.2.2.2 r he').1 hr

theorem chainV_relUnits {p : Program} (hc : Clean p) : ∀ {fins : List Val}, (∀ w ∈ fins, Val.relUnits p w = []) →
    Val.relUnits p (chainV fins) = []
  | [], _ => by
      rw [chainV, Val.relUnits, releaseFn_hash hc (by decide)]; rfl
  | w :: ws, h => by
      rw [chainV, Val.relUnits, releaseFn_hash hc (by decide)]
      simp only [Val.relUnitsFields, h w (List.mem_cons_self ..),
        chainV_relUnits hc (fins := ws) fun x hx => h x (List.mem_cons_of_mem _ hx), List.append_nil]

/-- The record of a loan copy's `return` releases what the original result releases, when the
finals release nothing. -/
theorem recV_relUnits {p : Program} (hc : Clean p) {v : Val} {fins : List Val}
    (h : ∀ w ∈ fins, Val.relUnits p w = []) : Val.relUnits p (recV v fins) = Val.relUnits p v := by
  rw [recV, Val.relUnits, releaseFn_hash hc (by decide)]
  simp only [Val.relUnitsFields, chainV_relUnits hc h, List.append_nil]

/-! ## The release machinery over related steps -/

theorem Sim.releaseUnwindG {K : RelK} {s0 s1 : α → M (Option Panic)} :
    ∀ (l : List α), (∀ u ∈ l, Sim K (fun a b => a = b) (s0 u) (s1 u)) → ∀ q,
      Sim K (fun a b : Panic => a = b) (releaseUnwind s0 q l) (releaseUnwind s1 q l)
  | [], _, q => by rw [releaseUnwind, releaseUnwind]; exact Sim.pure' rfl
  | u :: l, h, q => by
      rw [releaseUnwind, releaseUnwind]
      refine Sim.bind' (h u (List.mem_cons_self ..)) fun a b hab => ?_
      subst hab
      cases a with
      | some q' => exact Sim.releaseUnwindG l (fun u hu => h u (List.mem_cons_of_mem _ hu)) _
      | none => exact Sim.releaseUnwindG l (fun u hu => h u (List.mem_cons_of_mem _ hu)) q

theorem Sim.releaseAllG {K : RelK} {s0 s1 : α → M (Option Panic)} :
    ∀ (l : List α), (∀ u ∈ l, Sim K (fun a b => a = b) (s0 u) (s1 u)) →
      Sim K (fun a b : Option Panic => a = b) (releaseAll s0 l) (releaseAll s1 l)
  | [], _ => by rw [releaseAll, releaseAll]; exact Sim.pure' rfl
  | u :: l, h => by
      rw [releaseAll, releaseAll]
      refine Sim.bind' (h u (List.mem_cons_self ..)) fun a b hab => ?_
      subst hab
      cases a with
      | some q' =>
          exact Sim.map' (Sim.releaseUnwindG l (fun u hu => h u (List.mem_cons_of_mem _ hu)) _)
            fun _ _ h => by rw [h]
      | none => exact Sim.releaseAllG l (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- A release call never ends with a jump. -/
theorem callRelease_nc (cx : Ctx) (n : Nat) (fn : Fn) (vs : List Val) : NC (callRelease cx n fn vs) := by
  intro s e he
  have h := callRelease_rq cx n fn vs s trivial
  revert h
  generalize hq : (ExceptT.run (callRelease cx n fn vs)).run s = q
  obtain ⟨r, t⟩ := q
  rw [hq] at he
  cases he
  intro h
  rcases h with rfl | ⟨m, rfl⟩ | rfl <;> trivial

theorem SX.getIf {LN : List String} {w : Bool} {A0 B0 A1 B1 : M β} (hA : SX LN w A0 A1) (hB : SX LN w B0 B1) :
    SX LN w (get >>= fun s : St => if s.stack = 0 then A0 else B0)
      (get >>= fun s : St => if s.stack = 0 then A1 else B1) := by
  intro s0 s hS
  have hk : s.stack = s0.stack := by rw [hS.1]
  have hget : ∀ t : St, (ExceptT.run (get : M St)).run t = (.ok t, t) := fun _ => rfl
  unfold SimAt
  simp only [run_bind_eq, hget]
  rw [hk]
  by_cases h0 : s0.stack = 0
  · simp only [h0, ↓reduceIte]; exact hA s0 s hS
  · simp only [h0, ↓reduceIte]; exact hB s0 s hS

theorem bindRelease_plain {K : List String} (fn : Fn) (hk : keeps fn = false) (vs : List Val) :
    bindRelease (plainFn K fn) vs = bindRelease fn vs := by
  unfold bindRelease
  rw [plain_params_of hk]
  unfold plainParams
  rw [List.zip_map_left, List.forIn_map]
  rfl

theorem SS.lookupBindR {p : Program} {F : Fn} {L : Option (List Param)} {x : String} {k : Binding → M β}
    {k' : Binding → M β'} {R : β → β' → Prop}
    (h : ∀ b0 b, b.ty = b0.ty → (b.val = b0.val ∨ (b0.val = none ∧ x ∈ loanedNames p)) →
      Sim (KS p F L) R (k b0) (k' b)) :
    Sim (KS p F L) R (lookup x >>= k) (lookup x >>= k') := by
  intro s0 s hS hg
  obtain ⟨⟨hsame, henv⟩, hI, hL⟩ := hS
  simp only [run_bind_eq, lookup_run] at hg ⊢
  rcases EnvRev.lookup henv x with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _, ht, hr⟩
  · rw [h1] at hg; exact hg.elim
  · rw [h1] at hg ⊢; rw [h2]
    exact h b0 b ht hr s0 s ⟨⟨hsame, henv⟩, hI, hL⟩ hg

/-- Binding a release function's parameters: alike in both runs; `Inv` types none of them (they
are neither lent nor `mutable`). -/
theorem SS.bindRelease' {p : Program} (hc : Clean p) {F : Fn} (hF : F ∈ p.fns) {r : String}
    (hr : F.releases = some r) (vs : List Val) :
    SS p F none (bindRelease F vs) (bindRelease F vs) := by
  obtain ⟨_, hps, hnd, _, hrel⟩ := hc F hF
  have hrc := (hrel r hr).2
  unfold bindRelease
  refine SS.bind' (SS.forIn' fun qv hqv => ?_) fun _ => SS.pure' _
  obtain ⟨q, v⟩ := qv
  have hq := pmem_of_zip hqv
  obtain ⟨hname, hlent, _⟩ := hps q hq
  dsimp only
  refine SS.bind' (SS.declareU' ⟨hname.1, hname.2.2⟩ (fun hT => ?_) (fun hl t ht => ?_) (fun q' hq' he => ?_)
    (fun _ h => by cases h)) fun _ => SS.pure' _
  · exfalso
    rcases hT with h | ⟨q', hq', hm', _⟩
    · exact (hrc q hq).1 h
    · rw [(hrc q' hq').2] at hm'; cases hm'
  · cases ht; exact hlent hl
  · rw [param_eq_of_name hnd hq hq' he]

/-- The units of the consumed parameters still live: the same in both runs, up to `(mapU p)`. -/
theorem ss_liveOwned {p : Program} {F : Fn} : ∀ (ps : List Param), (∀ q ∈ ps, q.name ∉ loanedNames p) →
    Sim (KS p F none) (fun us us' => us' = us.map (mapU p) ∧ ∀ u ∈ us, UnitIn p u)
      (liveOwnedUnits p ps) (liveOwnedUnits (deloan p) (plainParams ps))
  | [], _ => by
      rw [show plainParams [] = [] from rfl, liveOwnedUnits, liveOwnedUnits]
      exact Sim.pure' ⟨rfl, fun _ h => by cases h⟩
  | q :: ps, hn => by
      rw [show plainParams (q :: ps) = { q with isMutable := false } :: plainParams ps from rfl,
        liveOwnedUnits, liveOwnedUnits]
      refine SS.lookupBindR fun b0 b _ hv => ?_
      have hbv : b.val = b0.val := by
        rcases hv with hv | ⟨_, hl⟩
        · exact hv
        · exact absurd hl (hn q (List.mem_cons_self ..))
      rw [hbv]
      refine Sim.bind' (ss_liveOwned ps fun q' hq' => hn q' (List.mem_cons_of_mem _ hq')) fun a a' ⟨h1, h2⟩ => ?_
      refine Sim.pure' ⟨?_, ?_⟩
      · subst h1
        dsimp only
        cases hh : q.ty.hasHandle
        · simp
        · cases b0.val with
          | none => simp
          | some v => simp [relUnits_deloan]
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · cases hh : q.ty.hasHandle
          · simp [hh] at hu
          · cases hb : b0.val with
            | none => simp [hh, hb] at hu
            | some v =>
                simp only [hh, hb, ↓reduceIte, Option.map_some, Option.getD_some] at hu
                exact relUnits_in p v u hu
        · exact h2 u hu

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include ih hm

theorem sx_step {w : Bool} (u : RelUnit) (hu : UnitIn p u) :
    SX (loanedNames p) w (relStepOf (cx0 p o) (callRelease (cx0 p o) n) u)
      (relStepOf (cx1 p o) (callRelease (cx1 p o) m) (mapU p u)) := by
  cases u with
  | handle h =>
      show SX _ _ (releaseId (cx0 p o) h) (releaseId (cx1 p o) h)
      rw [releaseId_oracle (cx := cx1 p o) (cx' := cx0 p o) rfl]
      exact SX.envFree (envFree_releaseId _ h)
  | call fn vs => exact ih.rel w m hm fn (hu fn vs rfl).1 (hu fn vs rfl).2 vs

theorem ss_step {F : Fn} {L : Option (List Param)} (u : RelUnit) (hu : UnitIn p u) :
    SS p F L (relStepOf (cx0 p o) (callRelease (cx0 p o) n) u)
      (relStepOf (cx1 p o) (callRelease (cx1 p o) m) (mapU p u)) := by
  cases u with
  | handle h =>
      show SS _ _ _ (releaseId (cx0 p o) h) (releaseId (cx1 p o) h)
      rw [releaseId_oracle (cx := cx1 p o) (cx' := cx0 p o) rfl]
      exact SS.releaseId' _ h
  | call fn vs =>
      exact SS.ofSX (ih.rel false m hm fn (hu fn vs rfl).1 (hu fn vs rfl).2 vs) (callRelease_nc _ n fn vs)
        (callRelease_env _ m _ vs)

include hc

theorem rel_succ (w : Bool) (fn : Fn) (hfn : fn ∈ p.fns) (hr : fn.releases.isSome) (vs : List Val) :
    SX (loanedNames p) w (callRelease (cx0 p o) (n + 1) fn vs)
      (callRelease (cx1 p o) (m + 1) (plainFn (keepNames p) fn) vs) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
  have hrc := ((hc fn hfn).2.2.2.2 r hr).2
  have hk : keeps fn = false := keeps_of_noMut (List.any_eq_false.mpr fun q hq => by simp [(hrc q hq).2])
  rw [callRelease, callRelease]
  have hl : (plainFn (keepNames p) fn).params.length = fn.params.length := by simp [plain_params_of hk, plainParams]
  rw [hl]
  by_cases hc' : (fn.params.length != vs.length) = true
  · simp only [hc', ↓reduceIte]
    exact Sim.ofBad (Bad.bindL (bad_stuck _))
  · simp only [hc', Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine SX.getIf ?_ ?_
    · show SX _ _ (some <$> releaseUnwind _ _ (Val.relUnitsList p vs))
        (some <$> releaseUnwind _ _ (Val.relUnitsList (deloan p) vs))
      rw [relUnitsList_deloan, releaseUnwind_map]
      exact SX.map' (Sim.releaseUnwindG _ (fun u hu => sx_step ih hm u (relUnitsList_in p vs u hu)) _)
    · refine frame5 fun s0 s he hs => ?_
      subst s
      rw [bindRelease_plain fn hk]
      have hS : (KS p fn none).S s0 s0 := ⟨⟨rfl, by rw [he]; exact .nil⟩, by rw [he]; exact Inv.nil p fn,
        fun _ h => by cases h⟩
      have hE : ∀ e e' t0 t, (KS p fn none).G e → (KS p fn none).E e e' t0 t → (KS p fn none).S t0 t →
          KE.G e ∧ KE.E e e' t0 t ∧ KE.S t0 t := fun e e' t0 t hg he hs => ⟨hg, he, hs.1.1⟩
      refine Sim2.bindTo (SS.bindRelease' hc hfn hr vs) (fun _ _ _ => ?_) hE (fun _ h => h) s0 s0 hS
      refine Sim2.attemptTo (ih.block fn hfn none (.inl rfl) m hm fn.body (bok_body hc hfn))
        (fun r r' t0 t hg hs hr => ?_) (fun e he => ?_)
      · have : r' = r := by
          cases r <;> cases r' <;> first | rfl | exact hr.elim | (cases hr; rfl)
        subst r'
        have hpar : (plainFn (keepNames p) fn).params = fn.params.map (fun q => { q with isMutable := false }) :=
          plain_params_of hk
        refine SimAt.weakenEnd (K2 := KS p fn none) ?_ (fun _ h => h) (fun _ _ _ _ h => h) fun _ _ h => h.1.1
        revert hs
        refine fun hs => (?_ : SS p fn none _ _) t0 t hs
        cases r with
        | ok u =>
            dsimp only
            rw [hpar, List.forIn_map]
            refine SS.bind' (SS.forIn' fun q hq => ?_) fun _ => SS.pure' _
            refine SS.lookupBindR fun b0 b _ hv => ?_
            have hbv : b.val = b0.val := by
              rcases hv with hv | ⟨_, hl⟩
              · exact hv
              · exact absurd hl (hrc q hq).1
            rw [hbv]
            dsimp only
            split
            · exact SS.bind' (SS.stuck' _) fun _ => SS.pure' _
            · exact SS.pure' _
        | error e =>
            cases e with
            | panic q =>
                dsimp only
                rw [hpar]
                exact Sim.bind' (ss_liveOwned fn.params fun q hq => (hrc q hq).1) fun us us' ⟨h1, h2⟩ => by
                  subst h1
                  show SS _ _ _ (some <$> releaseUnwind _ q us) (some <$> releaseUnwind _ q (us.map (mapU p)))
                  rw [releaseUnwind_map]
                  exact SS.map' (Sim.releaseUnwindG us (fun u hu => ss_step ih hm u (h2 u hu)) q)
            | ret v => exact SS.stuck' _
            | exit => exact SS.stuck' _
            | next => exact SS.stuck' _
            | _ => exact SS.throw' fun _ h => by cases h
      · cases e <;> first | exact absurd trivial he | exact Bad.throw' he

end succ

end Deloan
end Core
