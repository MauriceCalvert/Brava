/-
Featherweight Brava — what a statement does to the frame (towards T7).

Running a statement, a block or a loop keeps every binding of the frame it
started in: the same names, in the same order, with the same declared types.
New bindings appear only in front of them (and a scope drops its own). A
binding's value changes only if the block assigns or lends that name
(`assignedIn`); otherwise it is unchanged or dead (`none`: a panicked loan, a
release or a move). The `while` and `try` rules of the proof layer rely on
this (`havoc` of `assignedIn`).
-/
import Featherweight.Hoare
import Featherweight.ExprSound

namespace Core

open Core.Proof

/-! ## The relation -/

/-- One binding, later: same name and declared type; the value unchanged, dead,
or the name is in `A`. -/
def VRel (A : List String) (p q : String × Binding) : Prop :=
  q.1 = p.1 ∧ q.2.ty = p.2.ty ∧ (q.2.val = p.2.val ∨ q.2.val = none ∨ p.1 ∈ A)

/-- A frame's names are distinct (`declare` is stuck on a duplicate). -/
def ND (env : List (String × Binding)) : Prop := (env.map Prod.fst).Nodup

/-- A frame, later: new bindings in front of the old ones, each related; the
names stay distinct. -/
def Frame (A : List String) (e env : List (String × Binding)) : Prop :=
  (∃ pre rest, env = pre ++ rest ∧ All2 (VRel A) e rest) ∧ ND env

/-- `x` keeps every frame relation it starts in. -/
def FrameP (A : List String) (x : M α) : Prop :=
  ∀ e, Hoare (fun s => Frame A e s.env) x (fun _ s => Frame A e s.env) (fun _ s => Frame A e s.env)

theorem VRel.refl (A : List String) (p : String × Binding) : VRel A p p := ⟨rfl, rfl, .inl rfl⟩

theorem VRel.trans {A : List String} {p q r : String × Binding} (h1 : VRel A p q) (h2 : VRel A q r) :
    VRel A p r := by
  obtain ⟨n1, t1, v1⟩ := h1
  obtain ⟨n2, t2, v2⟩ := h2
  refine ⟨n2.trans n1, t2.trans t1, ?_⟩
  rcases v2 with v2 | v2 | v2
  · rcases v1 with v1 | v1 | v1
    · exact .inl (v2.trans v1)
    · exact .inr (.inl (v2.trans v1))
    · exact .inr (.inr v1)
  · exact .inr (.inl v2)
  · exact .inr (.inr (n1 ▸ v2))

theorem VRel.mono {A B : List String} (hAB : ∀ x ∈ A, x ∈ B) {p q : String × Binding} (h : VRel A p q) :
    VRel B p q := by
  obtain ⟨n, t, v⟩ := h
  exact ⟨n, t, by rcases v with v | v | v <;> first | exact .inl v | exact .inr (.inl v) | exact .inr (.inr (hAB _ v))⟩

theorem All2.refl' {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, All2 R l l
  | [] => .nil
  | a :: l => .cons (h a) (All2.refl' h l)

theorem All2.trans' {R : α → α → Prop} (h : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l1 l2 l3 : List α}, All2 R l1 l2 → All2 R l2 l3 → All2 R l1 l3
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons r1 rs1, .cons r2 rs2 => .cons (h _ _ _ r1 r2) (All2.trans' h rs1 rs2)

theorem All2.imp' {R S : α → β → Prop} (h : ∀ {a b}, R a b → S a b) :
    ∀ {l1 : List α} {l2 : List β}, All2 R l1 l2 → All2 S l1 l2
  | _, _, .nil => .nil
  | _, _, .cons r rs => .cons (h r) (All2.imp' h rs)

theorem All2.length' {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β}, All2 R l1 l2 → l1.length = l2.length
  | _, _, .nil => rfl
  | _, _, .cons _ rs => by simp [All2.length' rs]

/-- Split the right-hand list of an `All2` along a split of the left. -/
theorem All2.append_left {R : α → β → Prop} : ∀ {l1 l2 : List α} {r : List β}, All2 R (l1 ++ l2) r →
    ∃ r1 r2, r = r1 ++ r2 ∧ All2 R l1 r1 ∧ All2 R l2 r2
  | [], _, r, h => ⟨[], r, rfl, .nil, h⟩
  | _ :: l1, _, _, .cons h hs => by
      obtain ⟨r1, r2, rfl, h1, h2⟩ := All2.append_left hs
      exact ⟨_ :: r1, r2, rfl, .cons h h1, h2⟩

theorem Frame.refl (A : List String) {e : List (String × Binding)} (h : ND e) : Frame A e e :=
  ⟨⟨[], e, rfl, All2.refl' (VRel.refl A) e⟩, h⟩

theorem ND.drop {env : List (String × Binding)} (h : ND env) (k : Nat) : ND (env.drop k) := by
  unfold ND at *
  rw [List.map_drop]
  exact h.sublist (List.drop_sublist _ _)

theorem Frame.mono {A B : List String} (hAB : ∀ x ∈ A, x ∈ B) {e env : List (String × Binding)}
    (h : Frame A e env) : Frame B e env := by
  obtain ⟨⟨pre, rest, rfl, hr⟩, hn⟩ := h
  exact ⟨⟨pre, rest, rfl, All2.imp' (VRel.mono hAB) hr⟩, hn⟩

/-- Relating the old bindings of a frame later on keeps the frame relation. -/
theorem Frame.then {A : List String} {e e1 r : List (String × Binding)} (h1 : Frame A e e1)
    (h2 : All2 (VRel A) e1 r) (hn : ND r) : Frame A e r := by
  obtain ⟨⟨pre, rest, rfl, hr⟩, _⟩ := h1
  obtain ⟨r1, r2, rfl, _, h22⟩ := All2.append_left h2
  exact ⟨⟨r1, r2, rfl, All2.trans' (R := VRel A) (fun _ _ _ => VRel.trans) hr h22⟩, hn⟩

/-- A scope ends: dropping what it pushed leaves the old bindings, related. -/
theorem Frame.drop {A : List String} {e1 e2 : List (String × Binding)} (h : Frame A e1 e2) :
    All2 (VRel A) e1 (e2.drop (e2.length - e1.length)) := by
  obtain ⟨⟨pre, rest, rfl, hr⟩, _⟩ := h
  have hl := All2.length' hr
  have : (pre ++ rest).length - e1.length = pre.length := by simp [hl]
  rw [this, List.drop_left]
  exact hr

theorem List.lookup_isSome_of_mem' {β : Type} : ∀ {l : List (String × β)} {x : String} {b : β},
    (x, b) ∈ l → (l.lookup x).isSome
  | [], _, _, h => by cases h
  | (y, c) :: l, x, b, h => by
      simp only [List.lookup_cons]
      split
      · rfl
      · rename_i hne
        cases h with
        | head => simp at hne
        | tail _ h => exact List.lookup_isSome_of_mem' h

/-! ## Updating a binding -/

theorem updateEnv_fst (x : String) (f : Binding → Binding) :
    ∀ l : List (String × Binding), (updateEnv x f l).map Prod.fst = l.map Prod.fst
  | [] => rfl
  | (y, b) :: l => by
      simp only [updateEnv]
      split
      · rfl
      · simp [updateEnv_fst x f l]

theorem updateEnv_append (x : String) (f : Binding → Binding) :
    ∀ (l1 l2 : List (String × Binding)),
      updateEnv x f (l1 ++ l2) = updateEnv x f l1 ++ l2 ∨ updateEnv x f (l1 ++ l2) = l1 ++ updateEnv x f l2
  | [], l2 => .inr rfl
  | (y, b) :: l1, l2 => by
      simp only [List.cons_append, updateEnv]
      split
      · exact .inl rfl
      · rcases updateEnv_append x f l1 l2 with h | h
        · exact .inl (by rw [h]; rfl)
        · exact .inr (by rw [h])

theorem updateEnv_vrel {A : List String} {x : String} {f : Binding → Binding}
    (hf : ∀ b, (f b).ty = b.ty ∧ ((f b).val = none ∨ x ∈ A)) :
    ∀ l : List (String × Binding), All2 (VRel A) l (updateEnv x f l)
  | [] => .nil
  | (y, b) :: l => by
      simp only [updateEnv]
      split
      · rename_i hy
        have hy : y = x := by simpa using hy
        subst hy
        obtain ⟨ht, hv⟩ := hf b
        exact .cons ⟨rfl, ht, by rcases hv with hv | hv; exact .inr (.inl hv); exact .inr (.inr hv)⟩
          (All2.refl' (VRel.refl A) l)
      · exact .cons (VRel.refl A _) (updateEnv_vrel hf l)

theorem Frame.update {A : List String} {x : String} {f : Binding → Binding}
    (hf : ∀ b, (f b).ty = b.ty ∧ ((f b).val = none ∨ x ∈ A)) {e env : List (String × Binding)}
    (h : Frame A e env) : Frame A e (updateEnv x f env) := by
  obtain ⟨⟨pre, rest, rfl, hr⟩, hn⟩ := h
  refine ⟨?_, by unfold ND at *; rw [updateEnv_fst]; exact hn⟩
  rcases updateEnv_append x f pre rest with h | h
  · exact ⟨_, rest, h, hr⟩
  · exact ⟨pre, _, h, All2.trans' (R := VRel A) (fun _ _ _ => VRel.trans) hr (updateEnv_vrel hf rest)⟩

/-! ## Closure rules -/

namespace FrameP

variable {A : List String}

theorem ofEnvPres {x : M α} (h : EnvPres x) : FrameP A x := by
  intro e s hs
  have he := h s
  revert he
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  intro he
  cases r <;> (show Frame A e s'.env; rw [he]; exact hs)

theorem ofStPres {x : M α} (h : StPres x) : FrameP A x :=
  ofEnvPres fun s => by rw [h s]

theorem pure' (a : α) : FrameP A (pure a : M α) := ofEnvPres (EnvPres.pure' a)
theorem throw' (e : Signal) : FrameP A (throw e : M α) := ofEnvPres (EnvPres.throw' e)
theorem stuck' (m : String) : FrameP A (stuck m : M α) := throw' _
theorem raise' (g : Catalogue) : FrameP A (raise g : M α) := throw' _

theorem bind' {x : M α} {f : α → M β} (hx : FrameP A x) (hf : ∀ a, FrameP A (f a)) : FrameP A (x >>= f) :=
  fun e => Hoare.bind' (hx e) fun a => hf a e

theorem get' : FrameP A (get : M St) := fun _ => Hoare.post Hoare.get' fun _ _ h => h.2 ▸ h.1

theorem attempt' {x : M α} (h : FrameP A x) : FrameP A (attempt x) :=
  fun e => Hoare.attempt' (Q := fun _ s => Frame A e s.env) (h e)

theorem liftExcept' {r : Except Signal α} : FrameP A (liftExcept r) := by
  cases r
  · exact throw' _
  · exact pure' _

theorem forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a ∈ l, FrameP A (f a ⟨⟩)) :
    FrameP A (forIn l ⟨⟩ f) :=
  fun e => Hoare.forIn' fun a ha => hf a ha e

theorem mapM' {l : List α} {f : α → M β} (hf : ∀ a ∈ l, FrameP A (f a)) : FrameP A (l.mapM f) := by
  intro e
  exact Hoare.post (Hoare.mapM' (R := fun _ => True) fun a ha =>
    Hoare.post (hf a ha e) fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1

theorem setVal' {x : String} {o : Option Val} (h : o = none ∨ x ∈ A) : FrameP A (setVal x o) := by
  intro e
  unfold setVal
  exact Hoare.post Hoare.modify' fun _ _ ⟨s0, h0, he⟩ => by
    subst he; exact Frame.update (f := fun b => { b with val := o }) (fun _ => ⟨rfl, h⟩) h0

theorem declare' {x : String} {ty : Option Ty} {v : Val} : FrameP A (declare x ty v) := by
  intro e
  unfold declare
  refine Hoare.bind' Hoare.get' fun st => ?_
  dsimp only
  split
  · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => h.2 ▸ h.1) fun _ _ h => h.elim
  next hx =>
    refine Hoare.post Hoare.modify' fun _ _ ⟨s0, ⟨h0, e0⟩, he⟩ => ?_
    subst he; subst e0
    obtain ⟨⟨pre, rest, h1, h2⟩, hn⟩ := h0
    refine ⟨⟨(x, ⟨ty, some v⟩) :: pre, rest, by simp [h1], h2⟩, ?_⟩
    unfold ND at *
    refine List.nodup_cons.mpr ⟨fun hm => hx ?_, hn⟩
    obtain ⟨⟨y, b⟩, hb, rfl⟩ := List.mem_map.mp hm
    simpa using List.lookup_isSome_of_mem' hb

theorem withScope' {x : M α} (h : FrameP A x) : FrameP A (withScope x) := by
  intro e
  unfold withScope
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst e1
  refine Hoare.bind' (R := fun _ s => Frame A st.env s.env)
    (Hoare.pre (Hoare.attempt' (Q := fun _ s => Frame A st.env s.env) (h st.env))
      fun _ h => by subst h; exact Frame.refl A h1.2) fun r => ?_
  refine Hoare.bind' (R := fun _ s => Frame A e s.env)
    (Hoare.post Hoare.modify' fun _ _ ⟨s0, h0, he⟩ => by
      subst he; exact Frame.then h1 (Frame.drop h0) (h0.2.drop _)) fun _ => ?_
  exact liftExcept' e

theorem lookup' {x : String} : FrameP A (lookup x) := ofStPres (lookup_st x)
theorem readVar' {x : String} : FrameP A (readVar x) := ofStPres (readVar_st x)

theorem releaseId' {cx : Ctx} {h : HandleId} : FrameP A (releaseId cx h) := ofEnvPres (releaseId_env cx h)

theorem gateway' {cx : Ctx} {g : String} {vs : List Val} : FrameP A (gatewayStep cx g vs) :=
  ofEnvPres (gatewayStep_env cx g vs)

theorem releaseAll' {cx : Ctx} {hs : List HandleId} : FrameP A (releaseAll (releaseId cx) hs) :=
  ofEnvPres (releaseAll_env cx hs)

theorem releaseUnwind' {cx : Ctx} {p : Panic} {hs : List HandleId} : FrameP A (releaseUnwind (releaseId cx) p hs) :=
  ofEnvPres (releaseUnwind_env cx p hs)

theorem withExit' {cx : Ctx} {h : String} {r : Except Signal Unit} : FrameP A (withExit (releaseId cx) Val.handles h r) :=
  ofEnvPres (withExit_env cx h r)

theorem releaseAllR' {cx : Ctx} {n : Nat} {us : List RelUnit} :
    FrameP A (releaseAll (relStepOf cx (callRelease cx n)) us) :=
  ofEnvPres (releaseAll_envG (relStep_env cx n) us)

theorem withExitR' {cx : Ctx} {n : Nat} {h : String} {r : Except Signal Unit} :
    FrameP A (withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r) :=
  ofEnvPres (withExit_envG (relStep_env cx n) _ h r)

/-- The merge loop rebinds only its two map owners. -/
theorem mergeAll' {a b : String} {resolve : Val → Val → Val → M Val} {step : RelUnit → M (Option Panic)}
    {units : Val → List RelUnit} (ha : a ∈ A) (hb : b ∈ A) (hr : ∀ k va vb, FrameP A (resolve k va vb))
    (hs : ∀ us, FrameP A (releaseAll step us)) : ∀ es, FrameP A (mergeAll a b resolve step units es)
  | [] => by rw [mergeAll]; exact pure' _
  | (k, vb) :: es => by
      rw [mergeAll]
      refine bind' ?_ fun _ => mergeAll' ha hb hr hs es
      unfold mergeOne
      refine bind' lookup' fun _ => ?_
      split
      · split
        · refine bind' (ofStPres (evalPrim_st _ _)) fun _ => ?_
          exact bind' (setVal' (.inr hb)) fun _ => setVal' (.inr ha)
        · refine bind' (hr _ _ _) fun _ => ?_
          refine bind' (setVal' (.inr hb)) fun _ => bind' (setVal' (.inr ha)) fun _ => ?_
          refine bind' (hs _) fun q => ?_
          cases q with
          | none => exact pure' _
          | some p => exact throw' _
      · exact stuck' _

/-- Moving an owner kills it: a binding dies, which a frame allows. -/
theorem moveAll' : ∀ {xs : List String}, FrameP A (moveAll xs)
  | [] => by rw [moveAll]; exact pure' _
  | _ :: _ => by
      rw [moveAll]
      refine bind' ?_ fun _ => moveAll'
      unfold moveOne
      refine bind' lookup' fun _ => ?_
      split
      · exact setVal' (.inl rfl)
      · exact pure' _

end FrameP

/-- Close a `FrameP` goal built from the closure rules. -/
macro "frp0" : tactic => `(tactic| repeat' (first
  | exact FrameP.pure' _
  | exact FrameP.throw' _
  | exact FrameP.stuck' _
  | exact FrameP.raise' _
  | exact FrameP.get'
  | exact FrameP.lookup'
  | exact FrameP.readVar'
  | exact FrameP.declare'
  | exact FrameP.releaseId'
  | exact FrameP.liftExcept'
  | exact FrameP.gateway'
  | exact FrameP.setVal' (.inl rfl)
  | exact FrameP.ofStPres (conform_st _ _)
  | exact FrameP.ofStPres (findFn_st _ _)
  | exact FrameP.ofEnvPres (callFn_env _ _ _ _)
  | exact FrameP.ofEnvPres ((eval_env _ _).1 _)
  | exact FrameP.ofEnvPres ((eval_env _ _).2.1 _)
  | apply FrameP.attempt'
  | apply FrameP.withScope'
  | (apply FrameP.forIn'; intro _ _)
  | (apply FrameP.mapM'; intro _ _)
  | refine FrameP.bind' ?_ (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

namespace FrameP
variable {A : List String}

theorem checkPos' : ∀ (t : Ty) (v : Val), FrameP A (checkPos t v)
  | .position xs, .int n => by
      unfold checkPos
      frp0
  | .opt t, .some v => by unfold checkPos; exact checkPos' t v
  | t, v => by
      unfold checkPos
      split
      · frp0
      · exact checkPos' _ _
      · frp0

theorem checkModes' {fn : Fn} {args : List Arg} : FrameP A (checkModes fn args) := by
  unfold checkModes
  frp0

end FrameP

theorem callArgs_frame {A : List String} (cx : Ctx) : ∀ (n : Nat) (as : List Arg), FrameP A (evalCallArgs cx n as)
  | 0, _ => by unfold evalCallArgs; exact FrameP.throw' _
  | n + 1, [] => by unfold evalCallArgs; exact FrameP.pure' _
  | n + 1, a :: as => by
      unfold evalCallArgs
      dsimp only
      split <;> exact FrameP.bind' (by frp0) fun _ =>
        FrameP.bind' (callArgs_frame cx n as) fun _ => FrameP.pure' _


macro "frp" : tactic => `(tactic| repeat' (first
  | exact FrameP.pure' _
  | exact FrameP.throw' _
  | exact FrameP.stuck' _
  | exact FrameP.raise' _
  | exact FrameP.get'
  | exact FrameP.lookup'
  | exact FrameP.readVar'
  | exact FrameP.declare'
  | exact FrameP.releaseId'
  | exact FrameP.releaseAll'
  | exact FrameP.releaseUnwind'
  | exact FrameP.withExit'
  | exact FrameP.releaseAllR'
  | exact FrameP.withExitR'
  | exact FrameP.moveAll'
  | exact FrameP.liftExcept'
  | exact FrameP.gateway'
  | exact FrameP.checkPos' _ _
  | exact FrameP.checkModes'
  | exact callArgs_frame _ _ _
  | exact FrameP.setVal' (.inl rfl)
  | exact FrameP.ofStPres (conform_st _ _)
  | exact FrameP.ofStPres (findFn_st _ _)
  | exact FrameP.ofEnvPres (callFn_env _ _ _ _)
  | exact FrameP.ofEnvPres ((eval_env _ _).1 _)
  | exact FrameP.ofEnvPres ((eval_env _ _).2.1 _)
  | apply FrameP.attempt'
  | apply FrameP.withScope'
  | (apply FrameP.forIn'; intro _ _)
  | (apply FrameP.mapM'; intro _ _)
  | refine FrameP.bind' ?_ (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

/-! ## What a block assigns -/

theorem assignedIn_cons (s : Stmt) (ss : List Stmt) :
    assignedIn (s :: ss) = assignedIn [s] ++ assignedIn ss := by
  simp [assignedIn, flattenBlock, List.flatMap_append]

theorem flattenArms_mem : ∀ {arms : List (Pat × List Stmt)} {p : Pat} {b : List Stmt}, (p, b) ∈ arms →
    ∀ s ∈ flattenBlock b, s ∈ flattenArms arms
  | _ :: _, _, _, .head _, s, hs => by simp [flattenArms, hs]
  | (_, _) :: _, _, _, .tail _ h, s, hs => by simp [flattenArms, flattenArms_mem h s hs]

theorem flattenHandlers_mem : ∀ {hs : List (Catch × String × List Stmt)} {c : Catch} {x : String}
    {b : List Stmt}, (c, x, b) ∈ hs → ∀ s ∈ flattenBlock b, s ∈ flattenHandlers hs
  | _ :: _, _, _, _, .head _, s, h => by simp [flattenHandlers, h]
  | (_, _, _) :: _, _, _, _, .tail _ h, s, hs => by simp [flattenHandlers, flattenHandlers_mem h s hs]

section assigned
variable {x : String}

theorem asg_cond_t {c : Expr} {t f : List Stmt} (h : x ∈ assignedIn t) : x ∈ assignedIn [.cond c t f] := by
  simp only [assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s, hs, hx⟩ := h
  exact ⟨s, by simp [flattenBlock, Stmt.flatten, hs], hx⟩

theorem asg_cond_f {c : Expr} {t f : List Stmt} (h : x ∈ assignedIn f) : x ∈ assignedIn [.cond c t f] := by
  simp only [assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s, hs, hx⟩ := h
  exact ⟨s, by simp [flattenBlock, Stmt.flatten, hs], hx⟩

theorem asg_while {c : Expr} {invs : List Expr} {b : List Stmt} (h : x ∈ assignedIn b) :
    x ∈ assignedIn [.while c invs b] := by
  simp only [assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s, hs, hx⟩ := h
  exact ⟨s, by simp [flattenBlock, Stmt.flatten, hs], hx⟩

theorem asg_with {h' : String} {t : Ty} {e : Expr} {b : List Stmt} (h : x ∈ assignedIn b) :
    x ∈ assignedIn [.with h' t e b] := by
  simp only [assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s, hs, hx⟩ := h
  exact ⟨s, by simp [flattenBlock, Stmt.flatten, hs], hx⟩

theorem asg_mapTake {x' m : String} {k : Expr} {b : List Stmt} (h : x ∈ assignedIn b) :
    x ∈ assignedIn [.mapTake x' m k b] := by
  simp only [assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s, hs, hx⟩ := h
  exact ⟨s, by simp [flattenBlock, Stmt.flatten, hs], hx⟩

theorem asg_try {b : List Stmt} {hs : List (Catch × String × List Stmt)} (h : x ∈ assignedIn b) :
    x ∈ assignedIn [.try b hs] := by
  simp only [assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s, hs', hx⟩ := h
  exact ⟨s, by simp [flattenBlock, Stmt.flatten, hs'], hx⟩

theorem asg_handler {b hb : List Stmt} {hs : List (Catch × String × List Stmt)} {c : Catch} {y : String}
    (hm : (c, y, hb) ∈ hs) (h : x ∈ assignedIn hb) : x ∈ assignedIn [.try b hs] := by
  simp only [assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s, hs', hx⟩ := h
  exact ⟨s, by simp [flattenBlock, Stmt.flatten, flattenHandlers_mem hm s hs'], hx⟩

theorem asg_arm {scr : Expr} {arms : List (Pat × List Stmt)} {p : Pat} {b : List Stmt}
    (hm : (p, b) ∈ arms) (h : x ∈ assignedIn b) : x ∈ assignedIn [.case scr arms] := by
  simp only [assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s, hs', hx⟩ := h
  exact ⟨s, by simp [flattenBlock, Stmt.flatten, flattenArms_mem hm s hs'], hx⟩

theorem asg_assign {e : Expr} : x ∈ assignedIn [.assign x e] := by
  simp [assignedIn, flattenBlock, Stmt.flatten]

theorem asg_loan {f : String} {args : List Arg} (h : Arg.loan x ∈ args) : x ∈ assignedIn [.loanCall f args] := by
  simp only [assignedIn, flattenBlock, Stmt.flatten, List.append_nil, List.flatMap_cons, List.flatMap_nil,
    List.mem_filterMap]
  exact ⟨_, h, rfl⟩

end assigned

theorem findHandler_mem {p : Panic} : ∀ {hs : List (Catch × String × List Stmt)} {c : Catch}
    {x : String} {b : List Stmt}, findHandler p hs = some (c, x, b) → (c, x, b) ∈ hs
  | [], _, _, _, h => by simp [findHandler] at h
  | hd :: hs, c, x, b, h => by
      unfold findHandler at h
      split at h
      · cases h; exact .head _
      · exact .tail _ (findHandler_mem h)

/-! ## The fuel induction -/

structure FrameAt (cx : Ctx) (n : Nat) : Prop where
  block : ∀ (A : List String) b, (∀ x ∈ assignedIn b, x ∈ A) → FrameP A (execBlock cx n b)
  loop : ∀ (A : List String) c invs body, (∀ x ∈ assignedIn body, x ∈ A) →
    FrameP A (execWhile cx n c invs body)
  stmt : ∀ (A : List String) st, (∀ x ∈ assignedIn [st], x ∈ A) → FrameP A (execStmt cx n st)

theorem frameAt_zero (cx : Ctx) : FrameAt cx 0 where
  block _ _ _ := by unfold execBlock; exact FrameP.throw' _
  loop _ _ _ _ _ := by unfold execWhile; exact FrameP.throw' _
  stmt _ _ _ := by unfold execStmt; exact FrameP.throw' _

section succ
variable {cx : Ctx} {n : Nat} (ih : FrameAt cx n)
include ih

attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar releaseId
  releaseAll releaseUnwind withExit moveAll callRelease
  checkPos checkModes evalExpr evalArgs callFn gatewayStep stuck raise findFn evalCallArgs

theorem frame_block_succ (A : List String) (b : List Stmt) (hA : ∀ x ∈ assignedIn b, x ∈ A) :
    FrameP A (execBlock cx (n + 1) b) := by
  cases b with
  | nil => unfold execBlock; exact FrameP.pure' _
  | cons s ss =>
      unfold execBlock
      rw [assignedIn_cons] at hA
      exact FrameP.bind' (ih.stmt A s fun x hx => hA x (List.mem_append_left _ hx))
        fun _ => ih.block A ss fun x hx => hA x (List.mem_append_right _ hx)

theorem frame_loop_succ (A : List String) (c : Expr) (invs : List Expr) (body : List Stmt)
    (hA : ∀ x ∈ assignedIn body, x ∈ A) : FrameP A (execWhile cx (n + 1) c invs body) := by
  rw [execWhile]
  frp
  all_goals first
    | exact ih.block A body hA
    | exact ih.loop A c invs body hA

set_option maxHeartbeats 1000000 in
theorem frame_stmt_succ (A : List String) (st : Stmt) (hA : ∀ x ∈ assignedIn [st], x ∈ A) :
    FrameP A (execStmt cx (n + 1) st) := by
  cases st with
  | decl x t e => rw [execStmt]; frp
  | assign x e =>
      rw [execStmt]; frp
      all_goals exact FrameP.setVal' (.inr (hA x asg_assign))
  | loanCall f args =>
      rw [execStmt]; frp
      all_goals
        refine FrameP.setVal' (.inr (hA _ (asg_loan ?_)))
        have hm := List.of_mem_zip ‹_ ∈ List.zip _ _›
        obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hm.1
        cases a with
        | loan y => simp only [Option.some.injEq] at he; rw [← he]; exact ha
        | value _ => simp at he
  | cond c t f =>
      rw [execStmt]; frp
      · exact ih.block A t fun x hx => hA x (asg_cond_t hx)
      · exact ih.block A f fun x hx => hA x (asg_cond_f hx)
  | case scr arms =>
      rw [execStmt]; frp
      all_goals
        obtain ⟨⟨p, b⟩, hm, hp⟩ := List.exists_of_findSome?_eq_some ‹_ = some _›
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
        obtain ⟨_, _, _, rfl⟩ := hp
        exact ih.block A b fun x hx => hA x (asg_arm hm hx)
  | «while» c invs body => rw [execStmt]; exact ih.loop A c invs body fun x hx => hA x (asg_while hx)
  | exit => rw [execStmt]; frp
  | next => rw [execStmt]; frp
  | ret e => rw [execStmt]; frp
  | panic e => rw [execStmt]; frp
  | raise g => rw [execStmt]; unfold raise; frp
  | «try» body hs =>
      rw [execStmt]; frp
      · exact ih.block A body fun x hx => hA x (asg_try hx)
      · have hm := findHandler_mem ‹_ = some _›
        exact ih.block A _ fun x hx => hA x (asg_handler hm hx)
  | «with» h t e body =>
      rw [execStmt]; frp
      all_goals exact ih.block A body fun x hx => hA x (asg_with hx)
  | move dst src => rw [execStmt]; frp
  | release h => rw [execStmt]; frp
  | mapRelease m k =>
      rw [execStmt]; frp
      all_goals exact FrameP.setVal' (.inr (hA m (by simp [assignedIn, flattenBlock, Stmt.flatten])))
  | mapClear m =>
      rw [execStmt]; frp
      all_goals exact FrameP.setVal' (.inr (hA m (by simp [assignedIn, flattenBlock, Stmt.flatten])))
  | mapPut m k x =>
      rw [execStmt]; frp
      all_goals first
        | exact FrameP.ofStPres (evalPrim_st _ _)
        | exact FrameP.setVal' (.inr (hA m (by simp [assignedIn, flattenBlock, Stmt.flatten])))
  | mapMerge a b f =>
      have ha : a ∈ A := hA a (by simp [assignedIn, flattenBlock, Stmt.flatten])
      have hb : b ∈ A := hA b (by simp [assignedIn, flattenBlock, Stmt.flatten])
      rw [execStmt]
      refine FrameP.bind' FrameP.lookup' fun _ => ?_
      split
      · refine FrameP.bind' FrameP.lookup' fun _ => ?_
        split
        · refine FrameP.bind' (FrameP.ofStPres (findFn_st _ _)) fun fn => ?_
          have tail : ∀ es, FrameP A (do
              mergeAll a b (fun k va vb => do
                  let (r, _) ← callFn cx n fn [k, va, vb]
                  match r with
                  | some v => pure v
                  | none => stuck s!"{f} returns no value")
                (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) es
              setVal b none) := fun es =>
            FrameP.bind' (FrameP.mergeAll' ha hb (fun _ _ _ => FrameP.bind' (FrameP.ofEnvPres (callFn_env _ _ _ _))
              fun _ => by frp) (fun _ => FrameP.releaseAllR') es) fun _ =>
              FrameP.setVal' (.inl rfl)
          dsimp only
          split
          · exact FrameP.bind' (FrameP.stuck' _) fun _ => tail _
          · exact tail _
        · exact FrameP.stuck' _
      · exact FrameP.stuck' _
  | withMatch src x t error f =>
      rw [execStmt]; frp
      all_goals first
        | exact ih.block A t fun x hx => hA x (by simp [assignedIn, flattenBlock, Stmt.flatten, List.mem_flatMap] at hx ⊢; exact .inl hx)
        | exact ih.block A f fun x hx => hA x (by simp [assignedIn, flattenBlock, Stmt.flatten, List.mem_flatMap] at hx ⊢; exact .inr hx)
  | mapTake x m k body =>
      rw [execStmt]; frp
      all_goals first
        | exact FrameP.setVal' (.inr (hA m (by simp [assignedIn, flattenBlock, Stmt.flatten])))
        | exact ih.block A body fun x hx => hA x (asg_mapTake hx)
  | «opaque» es as w => rw [execStmt]; frp
  | opaqueBlock b => rw [execStmt]; frp

theorem frameAt_succ : FrameAt cx (n + 1) where
  block := frame_block_succ ih
  loop := frame_loop_succ ih
  stmt := frame_stmt_succ ih

end succ

/-- **Statements keep the frame**: at every fuel, for every completion. -/
theorem frameAt (cx : Ctx) : ∀ n, FrameAt cx n
  | 0 => frameAt_zero cx
  | n + 1 => frameAt_succ (frameAt cx n)

end Core
