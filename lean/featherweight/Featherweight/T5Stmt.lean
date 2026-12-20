/-
Featherweight Brava — T5: statements, blocks and loops.
-/
import Featherweight.T5CallL

namespace Core
namespace Deloan

open Core.Proof

/-! ## The premises of sub-blocks -/

theorem BOk.cons {p : Program} {F : Fn} {s : Stmt} {ss : List Stmt} (h : BOk p F (s :: ss)) :
    BOk p F [s] ∧ BOk p F ss := by
  obtain ⟨h1, h2⟩ := h
  simp only [flattenBlock, List.mem_append] at h1
  simp only [blockWidth] at h2
  refine ⟨⟨fun st hs => h1 st ?_, ?_⟩, ⟨fun st hs => h1 st (.inr hs), by omega⟩⟩
  · simp only [flattenBlock, List.append_nil] at hs; exact .inl hs
  · simp only [blockWidth]; omega

theorem BOk.head {p : Program} {F : Fn} {s : Stmt} (h : BOk p F [s]) :
    (OkS p F s ∧ s ∈ flattenBlock F.body) ∧ stmtWidth s ≤ width p := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1 s ?_, by simp only [blockWidth] at h2; omega⟩
  simp only [flattenBlock, List.append_nil]
  cases s <;> simp [Stmt.flatten]

theorem BOk.sub {p : Program} {F : Fn} {s : Stmt} {b : List Stmt} (h : BOk p F [s])
    (hf : ∀ x ∈ flattenBlock b, x ∈ s.flatten) (hw : blockWidth b ≤ stmtWidth s) : BOk p F b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => h1 x ?_, ?_⟩
  · simp only [flattenBlock, List.append_nil]; exact hf x hx
  · simp only [blockWidth] at h2; omega

theorem armsWidth_mem : ∀ {arms : List (Pat × List Stmt)} {q : Pat} {b : List Stmt}, (q, b) ∈ arms →
    blockWidth b ≤ armsWidth arms
  | _ :: _, _, _, .head _ => by simp only [armsWidth]; omega
  | (_, _) :: _, _, _, .tail _ h => by simp only [armsWidth]; have := armsWidth_mem h; omega

theorem hsWidth_mem : ∀ {hs : List (Catch × String × List Stmt)} {c : Catch} {x : String} {b : List Stmt},
    (c, x, b) ∈ hs → blockWidth b ≤ hsWidth hs
  | _ :: _, _, _, _, .head _ => by simp only [hsWidth]; omega
  | (_, _, _) :: _, _, _, _, .tail _ h => by simp only [hsWidth]; have := hsWidth_mem h; omega

/-! ## The rewritten `case` arms and `when` handlers -/

theorem findSome_rwArms (L : Option (List Param)) (v : Val) : ∀ arms : List (Pat × List Stmt),
    (rwArms (keepNames p) L arms).findSome? (fun (q, body) => (matchPat q v).map (·, body)) =
      (arms.findSome? (fun (q, body) => (matchPat q v).map (·, body))).map fun r => (r.1, rwB (keepNames p) L r.2)
  | [] => rfl
  | (q, b) :: arms => by
      simp only [rwArms, List.findSome?_cons]
      cases matchPat q v with
      | none => exact findSome_rwArms L v arms
      | some bd => rfl

theorem findHandler_rwHs (L : Option (List Param)) (q : Panic) : ∀ hs : List (Catch × String × List Stmt),
    findHandler q (rwHs (keepNames p) L hs) = (findHandler q hs).map fun r => (r.1, r.2.1, rwB (keepNames p) L r.2.2)
  | [] => rfl
  | (c, x, b) :: hs => by
      simp only [rwHs, findHandler]
      split
      · rfl
      · exact findHandler_rwHs L q hs

/-- The rewritten block keeps the frame (`Frame.lean`, for the rewritten program). -/
theorem frameP_rw (cx : Ctx) (m : Nat) (b : List Stmt) : FrameP (assignedIn b) (execBlock cx m b) :=
  (frameAt cx m).block _ b fun _ h => h

/-! ## Statement-level steps -/

section
variable {p : Program} {F : Fn} {L : Option (List Param)}

theorem SS.throwPlain (e : Signal) : SS p F none (throw e : M α) (throw e) := Sim.throw' fun _ _ _ _ => rfl

theorem SimAt.throwRel {K : RelK} {R : α → β → Prop} {s0 s : St} {e e' : Signal} (hS : K.S s0 s)
    (hE : K.E e e' s0 s) : SimAt K R s0 s (throw e) (throw e') := fun _ => ⟨hE, hS⟩

theorem SS.lookupAt {x : String} {k k' : Binding → M β}
    (h : ∀ s0 s b0 b, (KS p F L).S s0 s → s0.env.lookup x = some b0 → s.env.lookup x = some b → b.ty = b0.ty →
      (b.val = b0.val ∨ (b0.val = none ∧ x ∈ loanedNames p)) →
      SimAt (KS p F L) (fun a b : β => a = b) s0 s (k b0) (k' b)) :
    SS p F L (lookup x >>= k) (lookup x >>= k') := by
  intro s0 s hS hg
  have hS' := hS
  obtain ⟨⟨_, henv⟩, _, _⟩ := hS
  simp only [run_bind_eq, lookup_run] at hg ⊢
  rcases EnvRev.lookup henv x with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _, ht, hr⟩
  · rw [h1] at hg; exact hg.elim
  · rw [h1] at hg ⊢; rw [h2]
    exact h s0 s b0 b hS' h1 h2 ht hr hg

theorem ESig_env {e e' : Signal} {t0 t t0' t' : St} (h : ESig p F L e e' t0 t) (he : t'.env = t.env) :
    ESig p F L e e' t0' t' := by
  cases L with
  | none => exact h
  | some ps =>
      rcases h with h | ⟨v, fins, eret, h1, h2, h3, h4, h5⟩
      · exact .inl h
      · exact .inr ⟨v, fins, eret, h1, h2, h3, he ▸ h4, h5⟩

/-- A bind whose first part leaves the rewritten frame alone: the continuation may use
what held of the frame before. -/
theorem SimAt.bindPres {x y : M α} {f g : α → M β} {s0 s : St} (hx : SS p F L x y) (hy : EnvPres y)
    (hS : (KS p F L).S s0 s)
    (hf : ∀ a t0 t, (KS p F L).S t0 t → t.env = s.env → SimAt (KS p F L) (fun a b : β => a = b) t0 t (f a) (g a)) :
    SimAt (KS p F L) (fun a b : β => a = b) s0 s (x >>= f) (y >>= g) := by
  intro hg
  rw [run_bind_eq] at hg ⊢
  rw [run_bind_eq]
  have key := hx s0 s hS
  have he := hy s
  unfold SimAt at key
  revert hg key he
  generalize (ExceptT.run x).run s0 = c0
  generalize (ExceptT.run y).run s = c1
  obtain ⟨r0, t0⟩ := c0
  obtain ⟨r1, t1⟩ := c1
  intro hg key he
  cases r0 with
  | ok a =>
      obtain ⟨hres, hS1⟩ := key trivial
      cases r1 with
      | error _ => exact hres.elim
      | ok b => cases hres; exact hf a t0 t1 hS1 he hg
  | error e =>
      obtain ⟨hres, hS1⟩ := key hg
      cases r1 with
      | ok _ => exact hres.elim
      | error e' => exact ⟨hres, hS1⟩

/-- Rebinding a variable to a value of its declared type. -/
theorem SimAt.setValSome {x : String} {v : Val} {s0 s : St} (hS : (KS p F L).S s0 s)
    (hty : ∀ b, (x, b) ∈ s.env → ∀ t, b.ty = some t → t.hasPosition = false → HasTy t v) :
    SimAt (KS p F L) (fun a b : PUnit => a = b) s0 s (setVal x (some v)) (setVal x (some v)) := by
  obtain ⟨⟨hsame, henv⟩, hI, hL⟩ := hS
  intro _
  rw [setVal_run, setVal_run]
  refine ⟨rfl, ⟨by rw [hsame], EnvRev.update x _ henv⟩, hI.update fun b w hb hw t ht hp => ?_,
    fun ps h => (hL ps h).update x v⟩
  cases hw; exact hty b hb t ht hp

/-- `SimAt.setValSome`, asking the value's type only of a typed name (`TypedName`). -/
theorem SimAt.setValSome' {x : String} {v : Val} {s0 s : St} (hS : (KS p F L).S s0 s)
    (hty : ∀ b, (x, b) ∈ s.env → TypedName p F x → ∀ t, b.ty = some t → t.hasPosition = false → HasTy t v) :
    SimAt (KS p F L) (fun a b : PUnit => a = b) s0 s (setVal x (some v)) (setVal x (some v)) := by
  obtain ⟨⟨hsame, henv⟩, hI, hL⟩ := hS
  intro _
  rw [setVal_run, setVal_run]
  refine ⟨rfl, ⟨by rw [hsame], EnvRev.update x _ henv⟩, hI.update' fun b w hb hy hw t ht hp => ?_,
    fun ps h => (hL ps h).update x v⟩
  cases hw; exact hty b hb hy t ht hp

/-- A bind whose first part is related at the current states. -/
theorem SimAt.bindAt {x y : M α} {f g : α → M β} {s0 s : St}
    (hx : SimAt (KS p F L) (fun a b : α => a = b) s0 s x y)
    (hf : ∀ a t0 t, (KS p F L).S t0 t → SimAt (KS p F L) (fun a b : β => a = b) t0 t (f a) (g a)) :
    SimAt (KS p F L) (fun a b : β => a = b) s0 s (x >>= f) (y >>= g) := by
  intro hg
  rw [run_bind_eq] at hg ⊢
  rw [run_bind_eq]
  have key := hx
  unfold SimAt at key
  revert hg key
  generalize (ExceptT.run x).run s0 = c0
  generalize (ExceptT.run y).run s = c1
  obtain ⟨r0, t0⟩ := c0
  obtain ⟨r1, t1⟩ := c1
  intro hg key
  cases r0 with
  | ok a =>
      obtain ⟨hres, hS1⟩ := key trivial
      cases r1 with
      | error _ => exact hres.elim
      | ok b => cases hres; exact hf a t0 t1 hS1 hg
  | error e =>
      obtain ⟨hres, hS1⟩ := key hg
      cases r1 with
      | ok _ => exact hres.elim
      | error e' => exact ⟨hres, hS1⟩

/-- Killing a variable that is not a parameter of a loan copy. -/
theorem SimAt.setValNone {x : String} {s0 s : St} (hS : (KS p F L).S s0 s)
    (hx : ∀ ps, L = some ps → x ∉ ps.map (·.name)) :
    SimAt (KS p F L) (fun a b : PUnit => a = b) s0 s (setVal x none) (setVal x none) := by
  obtain ⟨⟨hsame, henv⟩, hI, hL⟩ := hS
  intro _
  rw [setVal_run, setVal_run]
  refine ⟨rfl, ⟨by rw [hsame], EnvRev.update x _ henv⟩, hI.update fun b w hb hw => (by cases hw), fun ps h => ?_⟩
  intro q hq
  obtain ⟨c, w, h1, h2⟩ := hL ps h q hq
  have hne : q.name ≠ x := fun he => hx ps h (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq)
  exact ⟨c, w, by rw [t4_noAlias x q.name _ hne]; exact h1, h2⟩

theorem SimAt.conformBind {t : Ty} {v : Val} {k k' : Val → M β} {s0 s : St} (hS : (KS p F L).S s0 s)
    (h : ∀ v', ConformOk t v v' → SimAt (KS p F L) (fun a b : β => a = b) s0 s (k v') (k' v')) :
    SimAt (KS p F L) (fun a b : β => a = b) s0 s (conform t v >>= k) (conform t v >>= k') := by
  obtain ⟨r, hr⟩ := conform_const t v
  intro hg
  rw [run_bind_eq, hr] at hg ⊢
  rw [run_bind_eq, hr]
  cases r with
  | ok v' =>
      have hok : ConformOk t v v' := by
        have := conform_spec t v s0 s0 rfl
        rw [hr] at this
        exact this.2
      exact h v' hok hg
  | error e => exact ⟨ESig_noCtl (conform_nc t v s0 e (by rw [hr s0])) _ _, hS⟩

theorem checkPos_st' (t : Ty) (v : Val) : StPres (checkPos t v) := by
  intro s
  have := checkPos_sig t v s s rfl
  revert this
  generalize (ExceptT.run (checkPos t v)).run s = c
  obtain ⟨r, t'⟩ := c
  cases r <;> intro h <;> simp only [Post] at h
  · exact h.1
  · exact h

theorem SS.setValNone' {x : String} (hx : ∀ ps, L = some ps → x ∉ ps.map (·.name)) :
    SS p F L (setVal x none) (setVal x none) := fun s0 s hS => SimAt.setValNone hS hx

theorem liftExcept_run (r : Except Signal α) (st : St) : (ExceptT.run (liftExcept r)).run st = (r, st) := by
  cases r <;> rfl

theorem match_nonhandle {A : HandleId → M β} {B : M β} : ∀ {ov : Option Val}, (∀ id, ov ≠ some (.handle id)) →
    (match ov with
      | some (.handle id) => A id
      | _ => B) = B := by
  intro ov h
  cases ov with
  | none => rfl
  | some v => cases v <;> first | rfl | exact absurd rfl (h _)

/-- Leaving `with` (`withExit`): release what the owner still holds, then complete as the body
did, or with a release panic. The two runs read the same owner (it is not lent) and release the
same units over related steps; a returned value the rewrite changed releases the same units. -/
theorem SimAt.withExitThen {st0 st1 : RelUnit → M (Option Panic)} {h : String} {r r' : Except Signal Unit}
    {s0 s : St} (hstep : ∀ u, UnitIn p u → SS p F L (st0 u) (st1 u)) (hst1 : ∀ u, EnvPres (st1 u))
    (hS : (KS p F L).S s0 s)
    (hres : ResR (fun a b : Unit => a = b) (fun e e' => ESig p F L e e' s0 s) r r') (hhl : h ∉ loanedNames p)
    (hshape : r' = r ∨ ∃ v v', r = .error (.ret v) ∧ r' = .error (.ret v') ∧
      Val.relUnits p v' = Val.relUnits p v) :
    SimAt (KS p F L) (fun a b : PUnit => a = b) s0 s (withExit st0 (Val.relUnits p) h r)
      (withExit st1 (Val.relUnits p) h r') := by
  have hin : ∀ o : Option Val, ∀ u ∈ (o.map (Val.relUnits p)).getD [], UnitIn p u := by
    intro o u hu
    cases o with
    | none => cases hu
    | some v => exact relUnits_in p v u hu
  have hS' := hS
  obtain ⟨⟨hsame, henv⟩, hI, hLv⟩ := hS
  have hlift : ∀ t0' t', (KS p F L).S t0' t' → t'.env = s.env →
      SimAt (KS p F L) (fun a b : PUnit => a = b) t0' t' (liftExcept r) (liftExcept r') := by
    intro t0' t' hS2 he hg
    unfold SimAt at *
    rw [liftExcept_run] at hg ⊢
    rw [liftExcept_run]
    exact ⟨ResR.imp' (fun _ _ _ => rfl) (fun e e' _ hE => ESig_env hE he) hres, hS2⟩
  -- the owner's handles, read alike in both runs
  have hown : ∀ {β : Type} (k : Binding → M β) (k' : Binding → M β),
      (∀ b0 b : Binding, b.val = b0.val → SimAt (KS p F L) (fun a b : β => a = b) s0 s (k b0) (k' b)) →
      SimAt (KS p F L) (fun a b : β => a = b) s0 s (lookup h >>= k) (lookup h >>= k') := by
    intro β k k' hk hg
    simp only [run_bind_eq, lookup_run] at hg ⊢
    rcases EnvRev.lookup henv h with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _, ht, hr⟩
    · rw [h1] at hg; exact hg.elim
    · rw [h1] at hg ⊢; rw [h2]
      dsimp only at hg ⊢
      have hbv : b.val = b0.val := by
        rcases hr with hr | ⟨_, hn⟩
        · exact hr
        · exact absurd hn hhl
      exact hk b0 b hbv hg
  have hthrow : ∀ (q : Panic) t0 t, (KS p F L).S t0 t →
      SimAt (KS p F L) (fun a b : PUnit => a = b) t0 t (throw (.panic q)) (throw (.panic q)) :=
    fun q t0 t hS2 => SS.throw' (fun _ h => by cases h) t0 t hS2
  have hunw : ∀ (q : Panic) (hs : List RelUnit), (∀ u ∈ hs, UnitIn p u) → ∀ t0 t, (KS p F L).S t0 t →
      SimAt (KS p F L) (fun a b : PUnit => a = b) t0 t
        (releaseUnwind st0 q hs >>= fun p' => throw (.panic p'))
        (releaseUnwind st1 q hs >>= fun p' => throw (.panic p')) :=
    fun q hs hhs t0 t hS2 => SS.bind' (Sim.releaseUnwindG hs (fun u hu => hstep u (hhs u hu)) q)
      (fun _ => SS.throw' fun _ h => by cases h) t0 t hS2
  rcases withExit_cases st0 (Val.relUnits p) h r with ⟨hab, he⟩ | ⟨q, rfl, he⟩ | ⟨hnm, he⟩
  · have hr' : r' = r := by
      rcases hshape with h' | ⟨v, _, rfl, _, _⟩
      · exact h'
      · rcases hab with hab | ⟨_, hab⟩ | hab <;> cases hab
    subst hr'
    have he1 : withExit st1 (Val.relUnits p) h r' = liftExcept r' := by
      rcases hab with rfl | ⟨_, rfl⟩ | rfl <;> rfl
    rw [he, he1]; exact hlift s0 s hS' rfl
  · have hr' : r' = .error (.panic q) := by
      rcases hshape with h' | ⟨v, _, hv, _, _⟩
      · exact h'
      · cases hv
    subst hr'
    rw [he, show withExit st1 (Val.relUnits p) h (.error (.panic q)) = withUnwind st1 (Val.relUnits p) h q from rfl]
    unfold withUnwind
    refine hown _ _ fun b0 b hbv => ?_
    dsimp only
    rw [hbv]
    exact hunw q _ (hin _) s0 s hS'
  · have he' : withExit st1 (Val.relUnits p) h r' = withNormal st1 (Val.relUnits p) h r' := by
      rcases hshape with h' | ⟨v, v', rfl, rfl, _⟩
      · rw [h']
        rcases hnm with rfl | ⟨_, rfl⟩ | rfl | rfl <;> rfl
      · rfl
    rw [he, he']
    unfold withNormal
    refine hown _ _ fun b0 b hbv => ?_
    dsimp only
    rw [hbv]
    refine SimAt.bindPres (Sim.releaseAllG _ fun u hu => hstep u (hin _ u hu)) (releaseAll_envG hst1 _) hS'
      fun q t0 t hS2 het => ?_
    cases q with
    | none => exact hlift t0 t hS2 het
    | some q =>
        dsimp only
        rcases hshape with h' | ⟨v, v', rfl, rfl, hvv⟩
        · rw [h']
          rcases r with e | u
          · cases e
            all_goals first
              | exact hunw q _ (hin _) t0 t hS2
              | exact hunw q _ (relUnits_in p _) t0 t hS2
              | exact hthrow q t0 t hS2
          · exact hthrow q t0 t hS2
        · dsimp only
          rw [hvv]
          exact hunw q _ (relUnits_in p v) t0 t hS2

theorem ESig_ret_none {e e' : Signal} {t0 t : St} (h : ESig p F none e e' t0 t) : e = e' := h

/-- A related pair is related for any weaker relation of the results. -/
theorem Sim.weakenR {K : RelK} {R R' : α → β → Prop} {x : M α} {y : M β} (h : Sim K R x y)
    (hR : ∀ a b, R a b → R' a b) : Sim K R' x y := fun s0 s hS hg => by
  obtain ⟨hres, hS'⟩ := h s0 s hS hg
  exact ⟨ResR.imp' hR (fun _ _ _ h => h) hres, hS'⟩

/-- **The merge loop** (`mergeAll`, R-17-MAP-4): the same steps on both sides. Neither map owner is a
typed name (`TypedName`), so their new values need no type, and `a` is not lent, so both runs read
the same entries of it; the resolvers and the release steps are related. -/
theorem ss_mergeAll {a b : String} {r0 r1 : Val → Val → Val → M Val} {st0 st1 : RelUnit → M (Option Panic)}
    (ha : ¬ TypedName p F a) (hb : ¬ TypedName p F b) (hal : a ∉ loanedNames p)
    (hr : ∀ k va vb, SS p F L (r0 k va vb) (r1 k va vb))
    (hst : ∀ u, UnitIn p u → SS p F L (st0 u) (st1 (mapU p u))) :
    ∀ es, SS p F L (mergeAll a b r0 st0 (Val.relUnits p) es) (mergeAll a b r1 st1 (Val.relUnits (deloan p)) es)
  | [] => by rw [mergeAll, mergeAll]; exact SS.pure' _
  | (k, vb) :: es => by
      rw [mergeAll, mergeAll]
      refine SS.bind' ?_ fun _ => ss_mergeAll ha hb hal hr hst es
      have hset : ∀ x, ¬ TypedName p F x → ∀ w : Val, SS p F L (setVal x (some w)) (setVal x (some w)) :=
        fun x hx w t0 t hS' => SimAt.setValSome' hS' fun _ _ hy => absurd hy hx
      unfold mergeOne
      refine SS.lookupAt fun s0 s ba0 ba hS _ _ _ hv => ?_
      have hbv : ba.val = ba0.val := hv.elim id fun h => absurd h.2 hal
      rw [hbv]
      cases hb0 : ba0.val with
      | none => exact fun hg => hg.elim
      | some w0 =>
          cases w0 with
          | map esa =>
              dsimp only
              cases hre : removeEntry k esa with
              | none =>
                  exact (SS.bind' (SS.envFree (envFree_evalPrim _ _) (evalPrim_nc _ _)) fun mv =>
                    SS.bind' (hset b hb _) fun _ => hset a ha mv) s0 s hS
              | some pr =>
                  obtain ⟨va, rest⟩ := pr
                  dsimp only
                  refine (SS.bind' (hr k va vb) fun r => SS.bind' (hset b hb _) fun _ =>
                    SS.bind' (hset a ha _) fun _ => ?_) s0 s hS
                  rw [relUnits_deloan, relUnits_deloan, ← List.map_append, releaseAll_map]
                  refine SS.bind' (Sim.releaseAllG _ fun u hu => hst u ?_) fun q => ?_
                  · rcases List.mem_append.mp hu with hu | hu
                    · exact relUnits_in p va u hu
                    · exact relUnits_in p vb u hu
                  cases q with
                  | none => exact SS.pure' _
                  | some q => exact SS.throw' fun _ h => by cases h
          | _ => exact fun hg => hg.elim

end

theorem binder_of_match {q : Pat} {v : Val} {x : String} {pv : Val} (h : matchPat q v = some (some (x, pv))) :
    Pat.binder q = some x := by
  cases q <;> cases v <;> simp [matchPat] at h <;> (try split at h) <;> simp_all [Pat.binder]

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include hc ih hm

theorem ss_expr {F : Fn} {L : Option (List Param)} (e : Expr) :
    SS p F L (evalExpr (cx0 p o) n e) (evalExpr (cx1 p o) m e) :=
  SS.ofSX (ih.expr false m hm e) ((nc _ n).1 e) ((eval_env _ m).1 e)

theorem ss_block {F : Fn} (hF : F ∈ p.fns) {L : Option (List Param)} (hL : L = none ∨ L = some (muts F))
    {b : List Stmt} (hb : BOk p F b) :
    SS p F L (withScope (execBlock (cx0 p o) n b)) (withScope (execBlock (cx1 p o) m (rwB (keepNames p) L b))) :=
  SS.withScope' (ih.block F hF L hL m hm b hb) (frameP_rw _ m _)

/-- A move kills an owner (a binding of a `Releasable` type), never a `mutable` parameter (its
`LoanTy` type is handle-free). -/
theorem ss_moveOne {F : Fn} (hF : F ∈ p.fns) {L : Option (List Param)} (hL : L = none ∨ L = some (muts F))
    (x : String) : SS p F L (moveOne x) (moveOne x) := by
  unfold moveOne
  refine SS.lookupAt fun s0 s b0 b hS h0 h1 hty hv => ?_
  rw [hty]
  split
  · rename_i hk
    refine SS.setValNone' (fun ps hps hm' => ?_) s0 s hS
    rcases hL with hl | hl <;> rw [hl] at hps <;> cases hps
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm'
    have hqm := mem_muts hq
    have hlt := (((hc F hF).2.1 q hqm.1).2.2 hqm.2.1).resolve_right fun h' => by
      rw [hqm.2.2] at h'; exact Bool.false_ne_true h'.1
    have hbt := hS.2.1.params x b (mem_of_lookup h1) q hqm.1 he.symm
    rw [← hty, hbt] at hk
    simp [hlt.2] at hk
  · exact SS.pure' () s0 s hS

theorem ss_moveAll {F : Fn} (hF : F ∈ p.fns) {L : Option (List Param)} (hL : L = none ∨ L = some (muts F)) :
    ∀ (xs : List String), SS p F L (moveAll xs) (moveAll xs)
  | [] => by rw [moveAll]; exact SS.pure' _
  | x :: xs => by
      rw [moveAll]
      exact SS.bind' (ss_moveOne hc ih hm hF hL x) fun _ => ss_moveAll hF hL xs

/-- The tail of a `with`-style scope (`with`, `mapTake`): the owner's declaration, the body and its
release on exit simulate step for step (R-15-WITH-8, R-15-WITH-13). -/
theorem ss_withTail {F : Fn} (hF : F ∈ p.fns) {L : Option (List Param)} (hL : L = none ∨ L = some (muts F))
    {h : String} {t : Ty} {v : Val} {body : List Stmt} (hbb : BOk p F body) (hhn : NameOK h)
    (hhp : h ∉ F.params.map (·.name)) (hhl : h ∉ loanedNames p) (hhm : ∀ q ∈ muts F, q.ty.inert = true)
    (hrf : ∀ q ∈ muts F, q.ty.relFree p = true) (hpos : TypedName p F h → t.hasPosition = false → HasTy t v) :
    SS p F L (withScope do
        declare h (some t) v
        let r ← attempt (execBlock (cx0 p o) n body)
        withExit (relStepOf (cx0 p o) (callRelease (cx0 p o) n)) (Val.relUnits (cx0 p o).prog) h r)
      (withScope do
        declare h (some t) v
        let r ← attempt (execBlock (cx1 p o) m (rwB (keepNames p) L body))
        withExit (relStepOf (cx1 p o) (callRelease (cx1 p o) m)) (Val.relUnits (cx1 p o).prog) h r) := by
  have hFr : FrameP (assignedIn (rwB (keepNames p) L body)) (do
      declare h (some t) v
      let r ← attempt (execBlock (cx1 p o) m (rwB (keepNames p) L body))
      withExit (relStepOf (cx1 p o) (callRelease (cx1 p o) m)) (Val.relUnits (cx1 p o).prog) h r) :=
    FrameP.bind' FrameP.declare' fun _ => FrameP.bind' (FrameP.attempt' (frameP_rw _ m _)) fun _ =>
      FrameP.withExitR'
  refine SS.withScope' (SS.bind' ?_ fun _ => ?_) hFr
  · refine SS.declareU' ⟨hhn.1, hhn.2.2⟩ (fun hT t' ht hp0 => by cases ht; exact hpos hT hp0)
      (fun h' => absurd h' hhl)
      (fun q hq he => absurd (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq) hhp) ?_
    intro ps hps hxps
    rcases hL with hl | hl <;> rw [hl] at hps <;> cases hps
    obtain ⟨q', hq', he⟩ := List.mem_map.mp hxps
    exact hhp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq').1)
  · refine Sim.attemptBind (ih.block F hF L hL m hm body hbb) (fun r r' hg => .inr fun s0 s hS hr => ?_)
      (fun e he => ?_)
    · have hres : ResR (fun a b : Unit => a = b) (fun e e' => ESig p F L e e' s0 s) r r' := hr
      rw [show Val.relUnits (cx1 p o).prog = fun v => (Val.relUnits p v).map (mapU p) from
        funext (relUnits_deloan p), withExit_map]
      refine SimAt.withExitThen (fun u hu => ss_step ih hm u hu)
        (fun u => relStep_env (cx1 p o) m (mapU p u)) hS hres hhl ?_
      cases r with
      | ok a =>
          cases r' with
          | error _ => exact hr.elim
          | ok b => exact .inl rfl
      | error e0 =>
          cases r' with
          | ok _ => exact hr.elim
          | error e1 =>
              have hee : ESig p F L e0 e1 s0 s := hr
              rcases hL with hl | hl
              · subst hl; exact .inl (congrArg _ hee.symm)
              · subst hl
                rcases hee with ⟨h1, _⟩ | ⟨v, fins, eret, h1, h2, hIr, _, hfins⟩
                · exact .inl (congrArg _ h1.symm)
                · -- the finals are values of the `mutable` parameters' types, inert where
                  -- a function has a `with` (`Clean`), so they hold no handle (#481)
                  subst h1; subst h2
                  refine .inr ⟨v, _, rfl, rfl, recV_relUnits hc fun w hw => ?_⟩
                  obtain ⟨hlen, hat⟩ := readAll_inv hfins
                  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
                  have hi' : i < (muts F).length := by
                    have := (List.getElem?_eq_some_iff.mp hi).1; omega
                  obtain ⟨b, hb, hbv⟩ := hat i _ w (List.getElem?_eq_getElem hi') hi
                  have hq : (muts F)[i] ∈ muts F := List.getElem_mem hi'
                  have hqF : (muts F)[i] ∈ F.params := (mem_muts hq).1
                  have hqm : (muts F)[i].isMutable = true := (mem_muts hq).2.1
                  have hty := hIr.params _ b (mem_of_lookup hb) _ hqF rfl
                  have hlt : LoanTy (muts F)[i].ty := (((hc F hF).2.1 _ hqF).2.2 hqm).resolve_right fun h' => by
                    rw [(mem_muts hq).2.2] at h'; exact Bool.false_ne_true h'.1
                  exact HasTy.relUnits_free (hIr.typed _ b (mem_of_lookup hb) (.inr ⟨_, hqF, hqm, (mem_muts hq).2.2, rfl⟩) _ w hty hlt.1 hbv) (hrf _ hq)
    · cases e <;> first | exact absurd trivial he | exact Bad.liftExcept' he

theorem ss_stmt_succ {F : Fn} (hF : F ∈ p.fns) {L : Option (List Param)} (hL : L = none ∨ L = some (muts F))
    (hmC : φ p n + fuelC p ≤ m + 1) (st : Stmt) (hb : BOk p F [st])
    (hlc : ∀ f args, st = .loanCall f args →
      SS p F L (execStmt (cx0 p o) (n + 1) st) (execStmt (cx1 p o) (m + 1) (rwS (keepNames p) L st))) :
    SS p F L (execStmt (cx0 p o) (n + 1) st) (execStmt (cx1 p o) (m + 1) (rwS (keepNames p) L st)) := by
  obtain ⟨⟨hok, hmemF⟩, hw⟩ := hb.head
  cases st with
  | decl x t e =>
      obtain ⟨hname, hnp, hlent⟩ := hok
      rw [rwS, execStmt, execStmt]
      refine SS.bind' (ss_expr hc ih hm e) fun v => SS.bindConform fun v' hcf => ?_
      refine SS.bind' (SS.checkPos' _ _) fun _ => SS.declare' ⟨hname.1, hname.2.2⟩ ?_ ?_ ?_ ?_
      · intro t' ht hpos; cases ht; exact hcf.1 hpos
      · intro hx t' ht; cases ht; exact hlent hx
      · intro q hq hx; exact absurd (hx ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq) hnp
      · intro ps hps hx
        rcases hL with h | h <;> rw [h] at hps <;> cases hps
        obtain ⟨q, hq, he⟩ := List.mem_map.mp hx
        exact hnp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq).1)
  | cond c t f =>
      rw [rwS, execStmt, execStmt]
      refine SS.bind' (ss_expr hc ih hm c) fun v => ?_
      split
      · exact ss_block hc ih hm hF hL (hb.sub (fun x hx => by simp [Stmt.flatten, hx]) (by simp [stmtWidth]; omega))
      · exact ss_block hc ih hm hF hL (hb.sub (fun x hx => by simp [Stmt.flatten, hx]) (by simp [stmtWidth]; omega))
      · exact SS.stuck' _
  | «while» c invs body =>
      rw [rwS, execStmt, execStmt]
      exact ih.loop F hF L hL m hm c invs body (hb.sub (fun x hx => by simp [Stmt.flatten, hx]) (by simp [stmtWidth]))
  | exit => rw [rwS, execStmt, execStmt]; exact SS.throw' fun _ h => by cases h
  | next => rw [rwS, execStmt, execStmt]; exact SS.throw' fun _ h => by cases h
  | raise g => rw [rwS, execStmt, execStmt]; unfold raise; exact SS.throw' fun _ h => by cases h
  | panic e r site =>
      rw [rwS, execStmt, execStmt]
      unfold payloadAt
      exact SS.bind' (ss_expr hc ih hm e) fun v => SS.throw' fun _ h => by
        rcases payloadSig_cases r v with hp | ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] at h <;> cases h
  | assign x e =>
      rw [rwS, execStmt, execStmt]
      refine SS.lookupAt fun s0 s b0 b hS h0 h1 hty hv => ?_
      have hrest : ∀ t, b.ty = some t → SimAt (KS p F L) (fun a b : PUnit => a = b) s0 s
          (do let v ← conform t (← evalExpr (cx0 p o) n e); checkPos t v; setVal x (some v))
          (do let v ← conform t (← evalExpr (cx1 p o) m e); checkPos t v; setVal x (some v)) := by
        intro t hbt
        refine SimAt.bindPres (ss_expr hc ih hm e) ((eval_env _ m).1 e) hS fun v t0 t1 hS1 he1 => ?_
        refine SimAt.conformBind hS1 fun v' hok => ?_
        refine SimAt.bindPres (SS.checkPos' t v') (EnvPres.ofSt (checkPos_st' t v')) hS1 fun _ t0' t1' hS2 he2 => ?_
        refine SimAt.setValSome hS2 fun b' hb' t' ht' hp' => ?_
        rw [he2, he1] at hb'
        have : b' = b := by
          have := lookup_of_mem_nd hS.2.1.nd hb'
          rw [h1] at this; exact (Option.some.inj this).symm
        subst this
        rw [hbt] at ht'; cases ht'
        exact hok.1 hp'
      rw [hty]
      cases hbt : b0.ty with
      | none => exact fun hg => hg.elim
      | some t =>
          dsimp only
          rcases hv with hv | ⟨hn, hxl⟩
          · rw [hv]
            split
            · exact fun hg => hg.elim
            · exact hrest t (by rw [hty, hbt])
          · rw [hn]
            dsimp only
            split
            · rename_i i heq
              exfalso
              exact hS.2.1.notHandle (mem_of_lookup h1) (by rw [hty, hbt]) (hS.2.1.lent x b (mem_of_lookup h1) hxl t
                (by rw [hty, hbt])) heq hxl i rfl
            · exact hrest t (by rw [hty, hbt])
  | loanCall f args => exact hlc f args rfl
  | case scr arms =>
      rw [rwS, execStmt, execStmt]
      refine SS.bind' (ss_expr hc ih hm scr) fun v => ?_
      rw [findSome_rwArms]
      cases hfs : arms.findSome? (fun (q, body) => (matchPat q v).map (·, body)) with
      | none => exact SS.stuck' _
      | some r =>
          obtain ⟨bound, body⟩ := r
          obtain ⟨⟨q, b⟩, hmem, hq⟩ := List.exists_of_findSome?_eq_some hfs
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hq
          obtain ⟨bd, hbd, rfl, rfl⟩ := hq
          have hbb : BOk p F b := hb.sub (fun x hx => by
              simp only [Stmt.flatten, List.mem_cons]; exact .inr (flattenArms_mem hmem x hx))
            (by simp only [stmtWidth]; exact armsWidth_mem hmem)
          dsimp only
          cases bd with
          | none => exact SS.withScope' (ih.block F hF L hL m hm b hbb) (frameP_rw _ m _)
          | some xp =>
            obtain ⟨x, pv⟩ := xp
            dsimp only
            have hx := binder_of_match hbd
            obtain ⟨hxn, hxp⟩ := hok (q, b) hmem x hx
            refine SS.withScope' (SS.bind' ?_ fun _ => ih.block F hF L hL m hm b hbb)
              (FrameP.bind' FrameP.declare' fun _ => frameP_rw _ m _)
            refine SS.declare' ⟨hxn.1, hxn.2.2⟩ (fun _ h => by cases h) (fun _ _ h => by cases h) ?_ ?_
            · intro q' hq' he; exact absurd (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq') hxp
            · intro ps hps hxps
              rcases hL with h | h <;> rw [h] at hps <;> cases hps
              obtain ⟨q', hq', he⟩ := List.mem_map.mp hxps
              exact hxp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq').1)
  | ret e =>
      rcases hL with rfl | rfl
      · rw [rwS, execStmt, execStmt]
        exact SS.bind' (ss_expr hc ih hm e) fun _ => SS.throwPlain _
      · rw [rwS, execStmt, execStmt]
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by have := fuelC_pos p; unfold φ at hm; omega⟩
        have hk1 : φ p n ≤ k + 1 := by have := fuelC_pos p; omega
        have hmw : (muts F).length ≤ width p := Nat.le_trans (muts_length_le F) (width_fn hF).1
        have hk2 : 3 * (muts F).length + 2 ≤ k := by
          have hC : fuelC p = 4 * width p + 16 := rfl
          have hφ : fuelC p ≤ φ p n := Nat.le_mul_of_pos_right _ (by omega)
          omega
        intro s0 s hS hg
        obtain ⟨⟨hsame, henv⟩, hI, hLv⟩ := hS
        obtain ⟨fins, hfins⟩ := readAll_live (hLv _ rfl)
        rw [run_bind_eq] at hg
        rw [run_bind_eq, run_bind_eq, eval_recE _ e (muts F) fins k s hfins hk2]
        have key := ih.expr false (k + 1) hk1 e s0 s ⟨hsame, henv⟩
        change SimAt (KX (loanedNames p) false) _ s0 s (evalExpr (cx0 p o) n e) (evalExpr (cx1 p o) (k + 1) e) at key
        have henvp := (eval_env (cx1 p o) (k + 1)).1 e s
        have hnc := (nc (cx0 p o) n).1 e s0
        unfold SimAt at key
        revert hg key henvp hnc
        generalize (ExceptT.run (evalExpr (cx0 p o) n e)).run s0 = c0
        generalize (ExceptT.run (evalExpr (cx1 p o) (k + 1) e)).run s = c1
        obtain ⟨r0, t0⟩ := c0
        obtain ⟨r1, t1⟩ := c1
        intro hg key henvp hnc
        simp only at henvp
        cases r0 with
        | ok v =>
            obtain ⟨hres, hS1⟩ := key trivial
            cases r1 with
            | error _ => exact hres.elim
            | ok v' =>
                cases hres
                dsimp only
                refine ⟨.inr ⟨v, fins, t1.env, rfl, rfl, henvp ▸ hI, List.suffix_refl _, henvp ▸ hfins⟩,
                  hS1, henvp ▸ hI, fun ps h => henvp ▸ hLv ps h⟩
        | error x =>
            obtain ⟨hres, hS1⟩ := key hg
            cases r1 with
            | ok _ => exact hres.elim
            | error x' =>
                have hxx : x = x' := hres
                subst hxx
                dsimp only
                exact ⟨(ESig_noCtl (hnc x rfl) t0 t1 : ESig p F (some (muts F)) x x t0 t1), hS1, henvp ▸ hI,
                  fun ps h => henvp ▸ hLv ps h⟩
  | «try» body hs =>
      rw [rwS, execStmt, execStmt]
      have hbb : BOk p F body := hb.sub (fun x hx => by simp [Stmt.flatten, hx]) (by simp [stmtWidth]; omega)
      refine Sim.attemptBind (ss_block hc ih hm hF hL hbb) (fun r r' hg => .inr fun s0 s hS hr => ?_)
        (fun e he => ?_)
      · cases r with
        | ok a =>
            cases r' with
            | ok b => exact fun _ => ⟨rfl, hS⟩
            | error _ => exact hr.elim
        | error e =>
            cases r' with
            | ok _ => exact hr.elim
            | error e' =>
                have hee : (KS p F L).E e e' s0 s := hr
                by_cases hp : ∃ q, e = .panic q
                · obtain ⟨q, rfl⟩ := hp
                  have : e' = .panic q := by
                    rcases hL with h | h
                    · subst h; exact hee.symm
                    · subst h
                      rcases hee with ⟨h1, _⟩ | ⟨v, _, _, h1, _⟩
                      · exact h1.symm
                      · cases h1
                  subst this
                  dsimp only
                  rw [findHandler_rwHs]
                  cases hfh : findHandler q hs with
                  | none => exact SimAt.throwRel hS (ESig_nr (fun _ h => by cases h) _ _)
                  | some xb =>
                      obtain ⟨c, x, hbody⟩ := xb
                      have hmem := findHandler_mem hfh
                      have hbh : BOk p F hbody := hb.sub (fun y hy => by
                          simp only [Stmt.flatten, List.mem_cons, List.mem_append]
                          exact .inr (.inr (flattenHandlers_mem hmem y hy)))
                        (by simp only [stmtWidth]; have := hsWidth_mem hmem; omega)
                      obtain ⟨hxn, hxp⟩ := hok (c, x, hbody) hmem
                      dsimp only
                      refine SS.withScope' (SS.bind' ?_ fun _ => ih.block F hF L hL m hm hbody hbh)
                        (FrameP.bind' FrameP.declare' fun _ => frameP_rw _ m _) s0 s hS
                      refine SS.declare' ⟨hxn.1, hxn.2.2⟩ (fun _ h => by cases h) (fun _ _ h => by cases h) ?_ ?_
                      · intro q' hq' he; exact absurd (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq') hxp
                      · intro ps hps hxps
                        rcases hL with h | h <;> rw [h] at hps <;> cases hps
                        obtain ⟨q', hq', he⟩ := List.mem_map.mp hxps
                        exact hxp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq').1)
                · have h1 : ∀ q, e ≠ .panic q := fun q h => hp ⟨q, h⟩
                  have h2 : ∀ q, e' ≠ .panic q := by
                    intro q h; subst h
                    rcases hL with hl | hl
                    · subst hl; exact h1 q hee
                    · subst hl
                      rcases hee with ⟨h3, _⟩ | ⟨v, _, _, h3, h4, _⟩
                      · exact h1 q h3
                      · cases h4
                  revert hee
                  cases e <;> cases e' <;> first
                    | exact (h1 _ rfl).elim
                    | exact (h2 _ rfl).elim
                    | exact fun hee => SimAt.throwRel hS hee
      · cases e <;> first | exact absurd trivial he | exact Bad.throw' he
  | «with» h t e body =>
      obtain ⟨hhn, hhp, hhl, hhm, hrf⟩ := hok
      rw [rwS, execStmt, execStmt]
      have hbb : BOk p F body := hb.sub (fun x hx => by simp [Stmt.flatten, hx]) (by simp [stmtWidth])
      refine SS.bind' (ss_expr hc ih hm e) fun v0 => SS.bindConform fun v hcf =>
        SS.bind' (ss_moveAll hc ih hm hF hL (withTransit t e)) fun _ => ss_withTail hc ih hm hF hL hbb hhn hhp hhl hhm hrf fun _ => hcf.1
  | move d src =>
      obtain ⟨hdn, hdp, hdl, hsp⟩ := hok
      rw [rwS, execStmt, execStmt]
      refine SS.lookupAt fun s0 s b0 b hS h0 h1 hty hv => ?_
      cases hb0 : b0.val with
      | none => exact fun hg => hg.elim
      | some v =>
          have hbv : b.val = some v := by
            rcases hv with hv | ⟨hn, _⟩
            · rw [hv, hb0]
            · rw [hb0] at hn; cases hn
          rw [hbv]
          dsimp only
          rw [hty]
          have hdecl := SS.declareU' (p := p) (F := F) (L := L) (x := d) (ty := b0.ty) (v := v) ⟨hdn.1, hdn.2.2⟩
            (fun hT t ht hp => ?_) (fun h => absurd h hdl) (fun q hq he => absurd (he ▸ List.mem_map_of_mem
              (f := fun q : Param => q.name) hq) hdp) (fun ps hps hd => ?_)
          · refine SS.bind' hdecl (fun _ => SS.setValNone' fun ps hps hm' => ?_) s0 s hS
            rcases hL with h | h <;> rw [h] at hps <;> cases hps
            obtain ⟨q, hq, he⟩ := List.mem_map.mp hm'
            exact hsp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq).1)
          · exfalso
            rcases hT with h | ⟨q, hq, _, _, he⟩
            · exact hdl h
            · exact hdp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq)
          · rcases hL with h | h <;> rw [h] at hps <;> cases hps
            obtain ⟨q, hq, he⟩ := List.mem_map.mp hd
            exact hdp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq).1)
  | mapRelease mm k =>
      rw [rwS, execStmt, execStmt]
      refine SS.bind' (ss_expr hc ih hm k) fun kv => ?_
      refine SS.lookupAt fun s0 s b0 b hS h0 h1 hty hv => ?_
      cases hb0 : b0.val with
      | none => exact fun hg => hg.elim
      | some w0 =>
          have hbv : b.val = some w0 := by
            rcases hv with hv | ⟨hn, _⟩
            · rw [hv, hb0]
            · rw [hb0] at hn; cases hn
          rw [hbv]
          cases w0 with
          | map es =>
              dsimp only
              cases hre : removeEntry kv es with
              | none => exact SS.pure' _ s0 s hS
              | some pr =>
                  obtain ⟨w, rest⟩ := pr
                  dsimp only
                  obtain ⟨_, _, hsub⟩ := removeEntry_spec hre
                  refine SimAt.bindAt (SimAt.setValSome' hS fun b' hb' hy t ht hp => ?_) fun _ t0 t hS1 => ?_
                  · have : b' = b := by
                      have := lookup_of_mem_nd hS.2.1.nd hb'
                      rw [h1] at this; exact (Option.some.inj this).symm
                    subst this
                    have h0 := hS.2.1.typed mm b' hb' hy t _ ht hp hbv
                    cases h0 with
                    | map h1 h2 => exact .map (fun kv h => h1 kv (hsub kv h)) (fun kv h => h2 kv (hsub kv h))
                  · rw [show Val.relUnits (cx1 p o).prog w = (Val.relUnits p w).map (mapU p) from relUnits_deloan p w,
                      releaseAll_map]
                    refine SS.bind' (Sim.releaseAllG _ fun u hu => ss_step ih hm u (relUnits_in p w u hu))
                      (fun q => ?_) t0 t hS1
                    cases q with
                    | none => exact SS.pure' _
                    | some q => exact SS.throw' fun _ h => by cases h
          | _ => exact fun hg => hg.elim
  | mapClear mm =>
      rw [rwS, execStmt, execStmt]
      refine SS.lookupAt fun s0 s b0 b hS h0 h1 hty hv => ?_
      cases hb0 : b0.val with
      | none => exact fun hg => hg.elim
      | some w0 =>
          have hbv : b.val = some w0 := by
            rcases hv with hv | ⟨hn, _⟩
            · rw [hv, hb0]
            · rw [hb0] at hn; cases hn
          rw [hbv]
          cases w0 with
          | map es =>
              dsimp only
              refine SimAt.bindAt (SimAt.setValSome' hS fun b' hb' hy t ht hp => ?_) fun _ t0 t hS1 => ?_
              · have : b' = b := by
                  have := lookup_of_mem_nd hS.2.1.nd hb'
                  rw [h1] at this; exact (Option.some.inj this).symm
                subst this
                have h0 := hS.2.1.typed mm b' hb' hy t _ ht hp hbv
                cases h0 with
                | map h1 h2 => exact .map (fun kv h => by simp at h) (fun kv h => by simp at h)
              · rw [show Val.relUnits (cx1 p o).prog (Val.map es) = (Val.relUnits p (Val.map es)).map (mapU p) from relUnits_deloan p (Val.map es),
                  releaseAll_map]
                refine SS.bind' (Sim.releaseAllG _ fun u hu => ss_step ih hm u (relUnits_in p (Val.map es) u hu))
                  (fun q => ?_) t0 t hS1
                cases q with
                | none => exact SS.pure' _
                | some q => exact SS.throw' fun _ h => by cases h
          | _ => exact fun hg => hg.elim
  | mapPut mm k x =>
      -- `put(m, k, x)`: the same steps on both sides; `m` is not a typed name, so its new value needs
      -- no type, and `x` is not a parameter
      obtain ⟨hml, hmp, hxp⟩ := hok
      have hnT : ¬ TypedName p F mm := by
        rintro (h | ⟨q, hq, _, hkF, he⟩)
        · exact hml h
        · rcases hmp with hmp | hmp
          · exact hmp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq)
          · rw [hkF] at hmp; cases hmp
      have hxL : ∀ ps, L = some ps → x ∉ ps.map (·.name) := fun ps hps hm' => by
        rcases hL with h | h <;> rw [h] at hps <;> cases hps
        obtain ⟨q, hq, he⟩ := List.mem_map.mp hm'
        exact hxp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq).1)
      have hsetM : ∀ w : Val, SS p F L (setVal mm (some w)) (setVal mm (some w)) := fun w t0 t hS' =>
        SimAt.setValSome' hS' fun _ _ hy => absurd hy hnT
      rw [rwS, execStmt, execStmt]
      refine SS.bind' (ss_expr hc ih hm k) fun k0 => ?_
      refine SS.lookupAt fun s0 s b0 b hS h0 h1 hty hv => ?_
      cases hb0 : b0.val with
      | none => exact fun hg => hg.elim
      | some w0 =>
          have hbv : b.val = some w0 := by
            rcases hv with hv | ⟨hn, _⟩
            · rw [hv, hb0]
            · rw [hb0] at hn; cases hn
          rw [hbv]
          cases w0 with
          | map es =>
              dsimp only
              rw [hty]
              cases hbt : b0.ty with
              | none => exact fun hg => hg.elim
              | some T =>
                  cases T with
                  | map kt vt =>
                      dsimp only
                      refine (SS.bind' (SS.conform' kt k0) fun kv => SS.lookupAt (x := x)
                        fun t0 t c0 c hT _ _ hcty hcv => ?_) s0 s hS
                      cases hc0 : c0.val with
                      | none => exact fun hg => hg.elim
                      | some v =>
                          have hcv' : c.val = some v := by
                            rcases hcv with hcv | ⟨hn, _⟩
                            · rw [hcv, hc0]
                            · rw [hc0] at hn; cases hn
                          rw [hcv']
                          dsimp only
                          cases hre : removeEntry kv es with
                          | none =>
                              exact (SS.bind' (SS.envFree (envFree_evalPrim _ _) (evalPrim_nc _ _)) fun mv =>
                                SS.bind' (SS.setValNone' hxL) fun _ => hsetM mv) t0 t hT
                          | some pr =>
                              obtain ⟨w, rest⟩ := pr
                              dsimp only
                              refine SS.bind' (SS.setValNone' hxL) (fun _ => SS.bind' (hsetM _) fun _ => ?_) t0 t hT
                              rw [show Val.relUnits (cx1 p o).prog w = (Val.relUnits p w).map (mapU p) from
                                relUnits_deloan p w, releaseAll_map]
                              refine SS.bind' (Sim.releaseAllG _ fun u hu => ss_step ih hm u (relUnits_in p w u hu))
                                fun q => ?_
                              cases q with
                              | none => exact SS.pure' _
                              | some q => exact SS.throw' fun _ h => by cases h
                  | _ => exact fun hg => hg.elim
          | _ => exact fun hg => hg.elim
  | mapMerge a b f =>
      -- `a = merge(a, b, resolve = f)`: the same steps on both sides (`ss_mergeAll`); neither map
      -- owner is lent or a parameter, the resolver's call is related (`N5.call`), and `b` is killed
      obtain ⟨hal, hap, hbl, hbp⟩ := hok
      have hnT : ∀ x, x ∉ loanedNames p → x ∉ F.params.map (·.name) → ¬ TypedName p F x := by
        rintro x hxl hxp (h | ⟨q, hq, _, he⟩)
        · exact hxl h
        · exact hxp (he.2 ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq)
      have hbL : ∀ ps, L = some ps → b ∉ ps.map (·.name) := fun ps hps hm' => by
        rcases hL with h | h <;> rw [h] at hps <;> cases hps
        obtain ⟨q, hq, he⟩ := List.mem_map.mp hm'
        exact hbp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq).1)
      rw [rwS, execStmt, execStmt]
      refine SS.lookupAt fun s0 s ba0 ba hS _ _ _ hv => ?_
      have hbv : ba.val = ba0.val := hv.elim id fun h => absurd h.2 hal
      rw [hbv]
      cases hb0 : ba0.val with
      | none => exact fun hg => hg.elim
      | some w0 =>
          cases w0 with
          | map _ =>
              dsimp only
              refine SS.lookupAt (fun t0 t bb0 bb hT _ _ _ hv' => ?_) s0 s hS
              have hbv' : bb.val = bb0.val := hv'.elim id fun h => absurd h.2 hbl
              rw [hbv']
              cases hbb0 : bb0.val with
              | none => exact fun hg => hg.elim
              | some w1 =>
                  cases w1 with
                  | map esb =>
                      dsimp only
                      refine (Sim.bind' (findFn_rel hc (K := KS p F L) f fun _ h => h) fun fn fn' ⟨hmem, he⟩ => ?_) t0 t hT
                      subst he
                      -- a resolver taking a loan is stuck in the first run (Eval); otherwise its
                      -- plain copy takes no loan either (`plain_noMut`, #811 keeps only such loans)
                      by_cases ht : fn.params.any (·.isMutable) = true
                      · simp only [ht, ↓reduceIte]
                        exact Sim.ofBad (bad_stuck _)
                      have hnm : fn.params.any (·.isMutable) = false := by simpa using ht
                      rw [plain_noMut hnm]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      split
                      · exact Sim.ofBad (bad_stuck _)
                      · refine Sim.weakenR (SS.bind' (ss_mergeAll (hnT a hal hap) (hnT b hbl hbp) hal (fun k va vb => ?_)
                          (fun u hu => ss_step ih hm u hu) esb) fun _ => SS.setValNone' hbL) fun _ _ _ => trivial
                        exact SS.ofSX (Sim.bind' (ih.call false m hm fn hmem [k, va, vb])
                            fun x x' hrc => sx_callResult hc ih hm f x x' hrc)
                          (NC.bind' ((nc _ n).2.2.2 fn _) fun x => by
                            rcases x with ⟨r, _⟩; cases r <;> dsimp only <;> first | exact NC.pure' _ | exact NC.stuck' _)
                          (EnvPres.bind' (callFn_env _ m _ _) fun x => by
                            rcases x with ⟨r, _⟩; cases r <;> dsimp only <;> first | exact EnvPres.pure' _ | exact EnvPres.throw' _)
                  | _ => exact fun hg => hg.elim
          | _ => exact fun hg => hg.elim
  | withMatch src x ts error fs =>
      obtain ⟨hxn, hxp, hxl, hmI, hmR, hsp, hsl, he⟩ := hok
      have hnT : ¬ TypedName p F x := by
        rintro (h | ⟨q, hq, _, _, he⟩)
        · exact hxl h
        · exact hxp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq)
      have sourceLive : ∀ ps, L = some ps → src ∉ ps.map (·.name) := by
        intro ps hps hxps
        rcases hL with h | h <;> rw [h] at hps <;> cases hps
        obtain ⟨q, hq, hqname⟩ := List.mem_map.mp hxps
        exact hsp (hqname ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq).1)
      rw [rwS, execStmt, execStmt]
      have hbT : BOk p F ts := hb.sub (fun y hy => by simp [Stmt.flatten, hy])
        (by simp only [stmtWidth]; omega)
      have hbF : BOk p F fs := hb.sub (fun y hy => by simp [Stmt.flatten, hy])
        (by simp only [stmtWidth]; omega)
      refine SS.lookupAt fun s0 s b0 b hS h0 h1 hty hv => ?_
      have hval : b0.val = b.val := by
        rcases hv with hv | ⟨_, hln⟩
        · exact hv.symm
        · exact (hsl hln).elim
      rw [← hval, hty]
      cases b0.ty
      · exact fun hg => hg.elim
      · cases b0.val
        · exact fun hg => hg.elim
        · dsimp only
          split
          · rename_i arm hsplit
            refine SS.bind' (SS.setValNone' sourceLive) (fun _ => ?_) s0 s hS
            cases arm with
            | inl payload =>
                obtain ⟨ty, w⟩ := payload
                exact ss_withTail hc ih hm hF hL hbT hxn hxp hxl hmI hmR (fun hT => absurd hT hnT)
            | inr w =>
                cases error with
                | none =>
                    cases w
                    · exact SS.withScope' (ih.block F hF L hL m hm fs hbF) (frameP_rw _ m _)
                    · exact SS.withScope' (SS.bind' (SS.stuck' _) fun _ =>
                        ih.block F hF L hL m hm fs hbF)
                        (FrameP.bind' (FrameP.stuck' _) fun _ => frameP_rw _ m _)
                | some name =>
                    cases w
                    · exact SS.withScope' (SS.bind' (SS.stuck' _) fun _ =>
                        ih.block F hF L hL m hm fs hbF)
                        (FrameP.bind' (FrameP.stuck' _) fun _ => frameP_rw _ m _)
                    · obtain ⟨hfn, hfp⟩ := he name rfl
                      refine SS.withScope' (SS.bind' ?_ fun _ => ih.block F hF L hL m hm fs hbF)
                        (FrameP.bind' FrameP.declare' fun _ => frameP_rw _ m _)
                      refine SS.declare' ⟨hfn.1, hfn.2.2⟩ (fun _ h => by cases h) (fun _ _ h => by cases h) ?_ ?_
                      · intro q hq hqname
                        exact absurd (hqname ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq) hfp
                      · intro ps hps hxps
                        rcases hL with h | h <;> rw [h] at hps <;> cases hps
                        obtain ⟨q, hq, hqname⟩ := List.mem_map.mp hxps
                        exact hfp (hqname ▸ List.mem_map_of_mem (f := fun q : Param => q.name) (mem_muts hq).1)
          · exact fun hg => hg.elim
  | mapTake x mm k b =>
      -- R-17-MAP-10: the same step on both sides, then a `with` scope's tail; `x` is neither lent
      -- nor a parameter, so the invariant asks no type of its value
      obtain ⟨hhn, hhp, hhl, hhm, hrf⟩ := hok
      have hnT : ¬ TypedName p F x := by
        rintro (h | ⟨q, hq, _, _, he⟩)
        · exact hhl h
        · exact hhp (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq)
      rw [rwS, execStmt, execStmt]
      have hbb : BOk p F b := hb.sub (fun x hx => by simp [Stmt.flatten, hx]) (by simp [stmtWidth])
      refine SS.bind' (ss_expr hc ih hm k) fun kv => ?_
      refine SS.lookupAt fun s0 s b0 b' hS h0 h1 hty hv => ?_
      cases hb0 : b0.val with
      | none => exact fun hg => hg.elim
      | some w0 =>
          have hbv : b'.val = some w0 := by
            rcases hv with hv | ⟨hn, _⟩
            · rw [hv, hb0]
            · rw [hb0] at hn; cases hn
          rw [hbv]
          cases w0 with
          | map es =>
              dsimp only
              rw [hty]
              cases hbt : b0.ty with
              | none => exact fun hg => hg.elim
              | some T =>
                  cases T with
                  | map kt vt =>
                      dsimp only
                      cases hre : removeEntry kv es with
                      | none =>
                          exact ss_withTail hc ih hm hF hL hbb hhn hhp hhl hhm hrf (fun hT => absurd hT hnT) s0 s hS
                      | some pr =>
                          obtain ⟨w, rest⟩ := pr
                          dsimp only
                          obtain ⟨_, _, hsub⟩ := removeEntry_spec hre
                          refine SimAt.bindAt (SimAt.setValSome' hS fun b'' hb'' hy t ht hp => ?_) fun _ t0 t hS1 => ?_
                          · have : b'' = b' := by
                              have := lookup_of_mem_nd hS.2.1.nd hb''
                              rw [h1] at this; exact (Option.some.inj this).symm
                            subst this
                            have h0 := hS.2.1.typed mm b'' hb'' hy t _ ht hp hbv
                            cases h0 with
                            | map h1 h2 => exact .map (fun kv h => h1 kv (hsub kv h)) (fun kv h => h2 kv (hsub kv h))
                          · exact ss_withTail hc ih hm hF hL hbb hhn hhp hhl hhm hrf (fun hT => absurd hT hnT) t0 t hS1
                  | _ => exact fun hg => hg.elim
          | _ => exact fun hg => hg.elim
  | release h =>
      rw [rwS, execStmt, execStmt]
      refine SS.lookupAt fun s0 s b0 b hS h0 h1 hty hv => ?_
      cases hb0 : b0.val with
      | none => exact fun hg => hg.elim
      | some w =>
          have hbv : b.val = some w := by
            rcases hv with hv | ⟨hn, _⟩
            · rw [hv, hb0]
            · rw [hb0] at hn; cases hn
          rw [hbv, hty]
          dsimp only
          split
          · rename_i hk
            rw [show Val.relUnits (cx1 p o).prog w = (Val.relUnits p w).map (mapU p) from relUnits_deloan p w,
              releaseAll_map]
            refine SS.bind' (Sim.releaseAllG _ fun u hu => ss_step ih hm u (relUnits_in p w u hu)) (fun q => SS.bind' (SS.setValNone' fun ps hps hm' => ?_)
              fun _ => ?_) s0 s hS
            · rcases hL with hl | hl <;> rw [hl] at hps <;> cases hps
              obtain ⟨q, hq, he⟩ := List.mem_map.mp hm'
              have hqm := mem_muts hq
              have hlt := (((hc F hF).2.1 q hqm.1).2.2 hqm.2.1).resolve_right fun h' => by
                rw [hqm.2.2] at h'; exact Bool.false_ne_true h'.1
              have hbt := hS.2.1.params h b (mem_of_lookup h1) q hqm.1 he.symm
              rw [← hty, hbt] at hk
              simp [hlt.2] at hk
            · cases q with
              | none => exact SS.pure' _
              | some q => exact SS.throw' fun _ h => by cases h
          · exact fun hg => hg.elim
  | «opaque» es as w => rw [rwS, execStmt]; exact SS.stuck' _
  | opaqueBlock b => rw [rwS, execStmt]; exact SS.stuck' _

end succ

end Deloan
end Core
