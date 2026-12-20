/-
Featherweight Brava — lists a block only grows (finding #820, towards T7).

The grow-only analogue of `Frame.lean`. For a set `G` of names that a block
rebinds only by `x = append(x, _)` and never lends or uses as a map owner
(`stmtGrowSafe`), running the block keeps each binding of `G` as it was, dead,
or a list at least as long as the one it started with (`GRel`). Every other
name is unconstrained here (`Frame` covers it). The `while` rule of the proof
layer relies on this: at the head of every iteration such a list keeps the
lower bound of its entry length (`loopHead0`, `covers_growHead`).
-/
import Featherweight.Frame
import Featherweight.FlowShape

namespace Core

open Core.Proof

/-! ## The relation -/

/-- A list binding, later: a list at least as long. -/
def Grows (o o' : Option Val) : Prop :=
  ∃ vs vs', o = some (.list vs) ∧ o' = some (.list vs') ∧ vs.length ≤ vs'.length

/-- One binding, later: same name and declared type; the value unchanged, dead, grown, or
the name is outside `G`. -/
def GRel (G : List String) (p q : String × Binding) : Prop :=
  q.1 = p.1 ∧ q.2.ty = p.2.ty ∧ (q.2.val = p.2.val ∨ q.2.val = none ∨ p.1 ∉ G ∨ Grows p.2.val q.2.val)

/-- A frame, later: new bindings in front of the old ones, each related by `GRel`. -/
def GFrame (G : List String) (e env : List (String × Binding)) : Prop :=
  (∃ pre rest, env = pre ++ rest ∧ All2 (GRel G) e rest) ∧ ND env

/-- `x` keeps every grow-frame relation it starts in. -/
def GrowP (G : List String) (x : M α) : Prop :=
  ∀ e, Hoare (fun s => GFrame G e s.env) x (fun _ s => GFrame G e s.env) (fun _ s => GFrame G e s.env)

theorem GRel.refl (G : List String) (p : String × Binding) : GRel G p p := ⟨rfl, rfl, .inl rfl⟩

theorem GRel.trans {G : List String} {p q r : String × Binding} (h1 : GRel G p q) (h2 : GRel G q r) :
    GRel G p r := by
  obtain ⟨n1, t1, v1⟩ := h1
  obtain ⟨n2, t2, v2⟩ := h2
  refine ⟨n2.trans n1, t2.trans t1, ?_⟩
  rcases v2 with v2 | v2 | v2 | ⟨ws, ws', hq, hr, hl⟩
  · rcases v1 with v1 | v1 | v1 | g1
    · exact .inl (v2.trans v1)
    · exact .inr (.inl (v2.trans v1))
    · exact .inr (.inr (.inl v1))
    · exact .inr (.inr (.inr (by rw [v2]; exact g1)))
  · exact .inr (.inl v2)
  · exact .inr (.inr (.inl (by rw [← n1]; exact v2)))
  · rcases v1 with v1 | v1 | v1 | ⟨us, us', hp, hq', hl'⟩
    · exact .inr (.inr (.inr ⟨ws, ws', v1.symm.trans hq, hr, hl⟩))
    · rw [v1] at hq; cases hq
    · exact .inr (.inr (.inl v1))
    · rw [hq'] at hq
      cases hq
      exact .inr (.inr (.inr ⟨us, ws', hp, hr, Nat.le_trans hl' hl⟩))

theorem All2.grel_names {G : List String} : ∀ {e e' : List (String × Binding)}, All2 (GRel G) e e' →
    e'.map Prod.fst = e.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons r rs => by simp [r.1, All2.grel_names rs]

theorem All2.lookup_grel {G : List String} : ∀ {e e' : List (String × Binding)}, All2 (GRel G) e e' →
    ∀ {x : String} {b' : Binding}, e'.lookup x = some b' → ∃ b, e.lookup x = some b ∧ GRel G (x, b) (x, b')
  | _, _, .nil, _, _, h => by simp at h
  | (y, b) :: _, (y', b') :: _, .cons hv rs, x, c, h => by
      obtain ⟨hn, ht, hval⟩ := hv
      have hn : y' = y := hn
      subst y'
      simp only [List.lookup_cons] at h ⊢
      split at h
      · rename_i hx
        have hx : x = y := by simpa using hx
        subst hx
        cases h
        exact ⟨b, by simp, rfl, ht, hval⟩
      · exact All2.lookup_grel rs h

theorem GFrame.refl (G : List String) {e : List (String × Binding)} (h : ND e) : GFrame G e e :=
  ⟨⟨[], e, rfl, All2.refl' (GRel.refl G) e⟩, h⟩

/-- Relating the old bindings of a frame later on keeps the relation. -/
theorem GFrame.then {G : List String} {e e1 r : List (String × Binding)} (h1 : GFrame G e e1)
    (h2 : All2 (GRel G) e1 r) (hn : ND r) : GFrame G e r := by
  obtain ⟨⟨pre, rest, rfl, hr⟩, _⟩ := h1
  obtain ⟨r1, r2, rfl, _, h22⟩ := All2.append_left h2
  exact ⟨⟨r1, r2, rfl, All2.trans' (R := GRel G) (fun _ _ _ => GRel.trans) hr h22⟩, hn⟩

/-- A scope ends: dropping what it pushed leaves the old bindings, related. -/
theorem GFrame.drop {G : List String} {e1 e2 : List (String × Binding)} (h : GFrame G e1 e2) :
    All2 (GRel G) e1 (e2.drop (e2.length - e1.length)) := by
  obtain ⟨⟨pre, rest, rfl, hr⟩, _⟩ := h
  have hl := All2.length' hr
  have : (pre ++ rest).length - e1.length = pre.length := by simp [hl]
  rw [this, List.drop_left]
  exact hr

/-- Updating the binding of `x` in a way `GRel` admits. -/
theorem updateEnv_grel {G : List String} {x : String} {f : Binding → Binding} :
    ∀ l : List (String × Binding), (∀ b, l.lookup x = some b → GRel G (x, b) (x, f b)) →
      All2 (GRel G) l (updateEnv x f l)
  | [], _ => .nil
  | (y, b) :: l, h => by
      simp only [updateEnv]
      split
      · rename_i hy
        have hy : y = x := by simpa using hy
        subst hy
        exact .cons (h b (by simp only [List.lookup, beq_self_eq_true])) (All2.refl' (GRel.refl G) l)
      · rename_i hy
        have hy : y ≠ x := by simpa using hy
        refine .cons (GRel.refl G _) (updateEnv_grel l fun b' hb' => h b' ?_)
        have hne : (x == y) = false := by simp [Ne.symm hy]
        simp only [List.lookup_cons, hne]
        exact hb'

theorem GFrame.update {G : List String} {x : String} {f : Binding → Binding} {e env : List (String × Binding)}
    (h : GFrame G e env) (hf : ∀ b, env.lookup x = some b → GRel G (x, b) (x, f b)) :
    GFrame G e (updateEnv x f env) :=
  GFrame.then h (updateEnv_grel env hf) (by unfold ND at *; rw [updateEnv_fst]; exact h.2)

/-! ## Closure rules -/

namespace GrowP

variable {G : List String}

theorem ofEnvPres {x : M α} (h : EnvPres x) : GrowP G x := by
  intro e s hs
  have he := h s
  revert he
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  intro he
  cases r <;> (show GFrame G e s'.env; rw [he]; exact hs)

theorem ofStPres {x : M α} (h : StPres x) : GrowP G x :=
  ofEnvPres fun s => by rw [h s]

theorem pure' (a : α) : GrowP G (pure a : M α) := ofEnvPres (EnvPres.pure' a)
theorem throw' (e : Signal) : GrowP G (throw e : M α) := ofEnvPres (EnvPres.throw' e)
theorem stuck' (m : String) : GrowP G (stuck m : M α) := throw' _
theorem raise' (g : Catalogue) : GrowP G (raise g : M α) := throw' _

theorem bind' {x : M α} {f : α → M β} (hx : GrowP G x) (hf : ∀ a, GrowP G (f a)) : GrowP G (x >>= f) :=
  fun e => Hoare.bind' (hx e) fun a => hf a e

theorem get' : GrowP G (get : M St) := fun _ => Hoare.post Hoare.get' fun _ _ h => h.2 ▸ h.1

theorem attempt' {x : M α} (h : GrowP G x) : GrowP G (attempt x) :=
  fun e => Hoare.attempt' (Q := fun _ s => GFrame G e s.env) (h e)

theorem liftExcept' {r : Except Signal α} : GrowP G (liftExcept r) := by
  cases r
  · exact throw' _
  · exact pure' _

theorem forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a ∈ l, GrowP G (f a ⟨⟩)) :
    GrowP G (forIn l ⟨⟩ f) :=
  fun e => Hoare.forIn' fun a ha => hf a ha e

theorem mapM' {l : List α} {f : α → M β} (hf : ∀ a ∈ l, GrowP G (f a)) : GrowP G (l.mapM f) := by
  intro e
  exact Hoare.post (Hoare.mapM' (R := fun _ => True) fun a ha =>
    Hoare.post (hf a ha e) fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1

theorem setVal' {x : String} {o : Option Val} (h : o = none ∨ x ∉ G) : GrowP G (setVal x o) := by
  intro e
  unfold setVal
  exact Hoare.post Hoare.modify' fun _ _ ⟨s0, h0, he⟩ => by
    subst he
    exact GFrame.update h0 fun b _ => ⟨rfl, rfl, by
      rcases h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))⟩

theorem declare' {x : String} {ty : Option Ty} {v : Val} : GrowP G (declare x ty v) := by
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

theorem withScope' {x : M α} (h : GrowP G x) : GrowP G (withScope x) := by
  intro e
  unfold withScope
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst e1
  refine Hoare.bind' (R := fun _ s => GFrame G st.env s.env)
    (Hoare.pre (Hoare.attempt' (Q := fun _ s => GFrame G st.env s.env) (h st.env))
      fun _ h => by subst h; exact GFrame.refl G h1.2) fun r => ?_
  refine Hoare.bind' (R := fun _ s => GFrame G e s.env)
    (Hoare.post Hoare.modify' fun _ _ ⟨s0, h0, he⟩ => by
      subst he; exact GFrame.then h1 (GFrame.drop h0) (h0.2.drop _)) fun _ => ?_
  exact liftExcept' e

theorem lookup' {x : String} : GrowP G (lookup x) := ofStPres (lookup_st x)
theorem readVar' {x : String} : GrowP G (readVar x) := ofStPres (readVar_st x)

theorem releaseId' {cx : Ctx} {h : HandleId} : GrowP G (releaseId cx h) := ofEnvPres (releaseId_env cx h)

theorem gateway' {cx : Ctx} {g : String} {vs : List Val} : GrowP G (gatewayStep cx g vs) :=
  ofEnvPres (gatewayStep_env cx g vs)

theorem releaseAll' {cx : Ctx} {hs : List HandleId} : GrowP G (releaseAll (releaseId cx) hs) :=
  ofEnvPres (releaseAll_env cx hs)

theorem releaseUnwind' {cx : Ctx} {p : Panic} {hs : List HandleId} : GrowP G (releaseUnwind (releaseId cx) p hs) :=
  ofEnvPres (releaseUnwind_env cx p hs)

theorem withExit' {cx : Ctx} {h : String} {r : Except Signal Unit} : GrowP G (withExit (releaseId cx) Val.handles h r) :=
  ofEnvPres (withExit_env cx h r)

theorem releaseAllR' {cx : Ctx} {n : Nat} {us : List RelUnit} :
    GrowP G (releaseAll (relStepOf cx (callRelease cx n)) us) :=
  ofEnvPres (releaseAll_envG (relStep_env cx n) us)

theorem withExitR' {cx : Ctx} {n : Nat} {h : String} {r : Except Signal Unit} :
    GrowP G (withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r) :=
  ofEnvPres (withExit_envG (relStep_env cx n) _ h r)

/-- The merge loop rebinds only its two map owners. -/
theorem mergeAll' {a b : String} {resolve : Val → Val → Val → M Val} {step : RelUnit → M (Option Panic)}
    {units : Val → List RelUnit} (ha : a ∉ G) (hb : b ∉ G) (hr : ∀ k va vb, GrowP G (resolve k va vb))
    (hs : ∀ us, GrowP G (releaseAll step us)) : ∀ es, GrowP G (mergeAll a b resolve step units es)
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

/-- Moving an owner kills it: a binding dies, which the relation allows. -/
theorem moveAll' : ∀ {xs : List String}, GrowP G (moveAll xs)
  | [] => by rw [moveAll]; exact pure' _
  | _ :: _ => by
      rw [moveAll]
      refine bind' ?_ fun _ => moveAll'
      unfold moveOne
      refine bind' lookup' fun _ => ?_
      split
      · exact setVal' (.inl rfl)
      · exact pure' _

theorem checkPos' (t : Ty) (v : Val) : GrowP G (checkPos t v) := ofStPres (checkPos_stp t v)

theorem checkModes' {fn : Fn} {args : List Arg} : GrowP G (checkModes fn args) := by
  unfold checkModes
  repeat' (first
    | exact pure' _
    | exact stuck' _
    | (apply forIn'; intro _ _)
    | refine bind' ?_ (fun _ => ?_)
    | split
    | dsimp only)

end GrowP

theorem callArgs_grow {G : List String} (cx : Ctx) : ∀ (n : Nat) (as : List Arg), GrowP G (evalCallArgs cx n as)
  | 0, _ => by unfold evalCallArgs; exact GrowP.throw' _
  | n + 1, [] => by unfold evalCallArgs; exact GrowP.pure' _
  | n + 1, a :: as => by
      unfold evalCallArgs
      dsimp only
      split <;> exact GrowP.bind' (by first
          | exact GrowP.ofEnvPres ((eval_env _ _).1 _)
          | exact GrowP.readVar') fun _ =>
        GrowP.bind' (callArgs_grow cx n as) fun _ => GrowP.pure' _

macro "grp" : tactic => `(tactic| repeat' (first
  | exact GrowP.pure' _
  | exact GrowP.throw' _
  | exact GrowP.stuck' _
  | exact GrowP.raise' _
  | exact GrowP.get'
  | exact GrowP.lookup'
  | exact GrowP.readVar'
  | exact GrowP.declare'
  | exact GrowP.releaseId'
  | exact GrowP.releaseAll'
  | exact GrowP.releaseUnwind'
  | exact GrowP.withExit'
  | exact GrowP.releaseAllR'
  | exact GrowP.withExitR'
  | exact GrowP.moveAll'
  | exact GrowP.liftExcept'
  | exact GrowP.gateway'
  | exact GrowP.checkPos' _ _
  | exact GrowP.checkModes'
  | exact callArgs_grow _ _ _
  | exact GrowP.setVal' (.inl rfl)
  | exact GrowP.ofStPres (conform_st _ _)
  | exact GrowP.ofStPres (findFn_st _ _)
  | exact GrowP.ofEnvPres (callFn_env _ _ _ _)
  | exact GrowP.ofEnvPres ((eval_env _ _).1 _)
  | exact GrowP.ofEnvPres ((eval_env _ _).2.1 _)
  | apply GrowP.attempt'
  | apply GrowP.withScope'
  | (apply GrowP.forIn'; intro _ _)
  | (apply GrowP.mapM'; intro _ _)
  | refine GrowP.bind' ?_ (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

/-! ## Growing a list -/

/-- `conform` keeps a list a list of the same length (or fails). -/
theorem conform_list_any {t : Ty} {ws : List Val} {v' : Val} {s s' : St}
    (h : (ExceptT.run (conform t (.list ws))).run s = (.ok v', s')) :
    ∃ ws', v' = .list ws' ∧ ws'.length = ws.length := by
  cases t with
  | list el => exact conform_list_length h
  | _ => simp [conform, stuck] at h <;> cases h

/-- The run of a computation that keeps the frame's bindings, from a related frame. -/
theorem post_env {G : List String} {e : List (String × Binding)} {s s' : St} {r : Except Signal α}
    (hs : GFrame G e s.env) (he : s'.env = s.env) :
    Post (fun _ s => GFrame G e s.env) (fun _ s => GFrame G e s.env) (r, s') := by
  cases r <;> (show GFrame G e s'.env; rw [he]; exact hs)

/-- `x = append(x, w)` for `x ∈ G`: the list one element longer. -/
theorem grow_assign {G : List String} {x : String} {w : Expr} (cx : Ctx) (n : Nat) (hx : x ∈ G) :
    GrowP G (execStmt cx (n + 1) (.assign x (.prim .append [.var x, w]))) := by
  intro e s hs
  have : execStmt cx (n + 1) (.assign x (.prim .append [.var x, w])) = (do
      let b ← lookup x
      let some t := b.ty | stuck s!"{x} is read-only"
      if let some (.handle _) := b.val then
        stuck s!"rebinding {x} would drop the handle it owns"
      let v ← conform t (← evalExpr cx n (.prim .append [.var x, w]))
      checkPos t v
      setVal x (some v)) := by rw [execStmt]; rfl
  rw [this]
  refine run_bind_cases (fun b s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · exact post_env hs (by rw [← lookup_st x s, h1])
  have hs1 : s1 = s := by rw [← lookup_st x s, h1]
  subst hs1
  have hlk := lookup_post (x := x) s1 s1 rfl
  rw [h1] at hlk
  obtain ⟨_, hb0⟩ := hlk
  cases hbt : b.ty with
  | none => exact post_env hs rfl
  | some t =>
    dsimp only
    split
    · exact post_env hs rfl
    refine run_bind_cases (fun v0 s2 h2 => ?_) (fun e2 s2 h2 => ?_)
    rotate_left
    · exact post_env hs (by rw [← (eval_env cx n).1 _ s1, h2])
    have e2 : s2.env = s1.env := by rw [← (eval_env cx n).1 _ s1, h2]
    obtain ⟨b', vs, vs', hb', hbv, rfl, hlen⟩ := eval_append_length h2
    rw [hb0] at hb'
    cases hb'
    refine run_bind_cases (fun v s3 h3 => ?_) (fun e3 s3 h3 => ?_)
    rotate_left
    · exact post_env hs (by have := conform_st t (.list vs') s2; rw [h3] at this; exact (congrArg St.env this).trans e2)
    have hs3 : s3 = s2 := by have := conform_st t (.list vs') s2; rw [h3] at this; exact this
    have e3 : s3.env = s1.env := by rw [hs3]; exact e2
    obtain ⟨ws', rfl, hlen'⟩ := conform_list_any h3
    refine run_bind_cases (fun u s4 h4 => ?_) (fun e4 s4 h4 => ?_)
    rotate_left
    · exact post_env hs (by have := checkPos_stp t (.list ws') s3; rw [h4] at this; exact (congrArg St.env this).trans e3)
    have hs4 : s4 = s3 := by have := checkPos_stp t (.list ws') s3; rw [h4] at this; exact this
    have e4 : s4.env = s1.env := by rw [hs4]; exact e3
    apply run_hoare (setVal_post (x := x) (o := some (.list ws')) s4) _ (fun _ _ h => h.elim)
    intro _ s5 he5
    show GFrame G e s5.env
    rw [he5, e4]
    refine GFrame.update hs fun b'' hb'' => ?_
    rw [hb0] at hb''
    cases hb''
    exact ⟨rfl, rfl, .inr (.inr (.inr ⟨vs, ws', hbv, rfl, by omega⟩))⟩

/-! ## A block that only grows `G` -/

/-- A statement rebinds every name of `G` only by growing it. -/
def GSafe (G : List String) (s : Stmt) : Prop := ∀ x ∈ G, stmtGrowSafe x s = true

theorem flat_mapTake' {x m : String} {k : Expr} {b : List Stmt} (h : s' ∈ flattenBlock b) :
    s' ∈ flattenBlock [.mapTake x m k b] := by simp [flattenBlock, Stmt.flatten, h]

theorem flat_self (st : Stmt) : st ∈ flattenBlock [st] := by
  cases st <;> simp [flattenBlock, Stmt.flatten]

/-- The name a statement-level map step rebinds is outside `G`. -/
theorem gsafe_owner {G : List String} {st : Stmt} {m : String} (hG : GSafe G st)
    (h : ∀ x, stmtGrowSafe x st = true → m ≠ x) : m ∉ G :=
  fun hm => h m (hG m hm) rfl

structure GrowAt (cx : Ctx) (n : Nat) : Prop where
  block : ∀ (G : List String) b, (∀ s ∈ flattenBlock b, GSafe G s) → GrowP G (execBlock cx n b)
  loop : ∀ (G : List String) c invs body, (∀ s ∈ flattenBlock body, GSafe G s) →
    GrowP G (execWhile cx n c invs body)
  stmt : ∀ (G : List String) st, (∀ s ∈ flattenBlock [st], GSafe G s) → GrowP G (execStmt cx n st)

theorem growAt_zero (cx : Ctx) : GrowAt cx 0 where
  block _ _ _ := by unfold execBlock; exact GrowP.throw' _
  loop _ _ _ _ _ := by unfold execWhile; exact GrowP.throw' _
  stmt _ _ _ := by unfold execStmt; exact GrowP.throw' _

section succ
variable {cx : Ctx} {n : Nat} (ih : GrowAt cx n)
include ih

attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar releaseId
  releaseAll releaseUnwind withExit moveAll callRelease
  checkPos checkModes evalExpr evalArgs callFn gatewayStep stuck raise findFn evalCallArgs

theorem grow_block_succ (G : List String) (b : List Stmt) (hG : ∀ s ∈ flattenBlock b, GSafe G s) :
    GrowP G (execBlock cx (n + 1) b) := by
  cases b with
  | nil => unfold execBlock; exact GrowP.pure' _
  | cons s ss =>
      unfold execBlock
      exact GrowP.bind' (ih.stmt G s fun x hx => hG x (flat_cons_l hx))
        fun _ => ih.block G ss fun x hx => hG x (flat_cons_r hx)

theorem grow_loop_succ (G : List String) (c : Expr) (invs : List Expr) (body : List Stmt)
    (hG : ∀ s ∈ flattenBlock body, GSafe G s) : GrowP G (execWhile cx (n + 1) c invs body) := by
  rw [execWhile]
  grp
  all_goals first
    | exact ih.block G body hG
    | exact ih.loop G c invs body hG

set_option maxHeartbeats 1000000 in
theorem grow_stmt_succ (G : List String) (st : Stmt) (hG : ∀ s ∈ flattenBlock [st], GSafe G s) :
    GrowP G (execStmt cx (n + 1) st) := by
  have hst := hG st (flat_self st)
  cases st with
  | decl x t e => rw [execStmt]; grp
  | assign x e =>
      by_cases hx : x ∈ G
      · have hg := hst x hx
        simp only [stmtGrowSafe, bne_self_eq_false, Bool.false_or] at hg
        obtain ⟨w, rfl⟩ := growOf_inv hg
        exact grow_assign cx n hx
      · rw [execStmt]; grp
        all_goals exact GrowP.setVal' (.inr hx)
  | loanCall f args =>
      rw [execStmt]; grp
      all_goals
        refine GrowP.setVal' (.inr ?_)
        have hm := List.of_mem_zip ‹_ ∈ List.zip _ _›
        obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hm.1
        cases a with
        | loan y =>
            simp only [Option.some.injEq] at he
            rw [← he]
            intro hy
            have := hst y hy
            simp only [stmtGrowSafe, List.all_eq_true] at this
            have := this _ ha
            simp at this
        | value _ => simp at he
  | cond c t f =>
      rw [execStmt]; grp
      · exact ih.block G t fun x hx => hG x (flat_cond_t hx)
      · exact ih.block G f fun x hx => hG x (flat_cond_f hx)
  | case scr arms =>
      rw [execStmt]; grp
      all_goals
        obtain ⟨⟨p, b⟩, hm, hp⟩ := List.exists_of_findSome?_eq_some ‹_ = some _›
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
        obtain ⟨_, _, _, rfl⟩ := hp
        exact ih.block G b fun x hx => hG x (flat_arm hm hx)
  | «while» c invs body => rw [execStmt]; exact ih.loop G c invs body fun x hx => hG x (flat_while hx)
  | exit => rw [execStmt]; grp
  | next => rw [execStmt]; grp
  | ret e => rw [execStmt]; grp
  | panic e => rw [execStmt]; grp
  | raise g => rw [execStmt]; unfold raise; grp
  | «try» body hs =>
      rw [execStmt]; grp
      · exact ih.block G body fun x hx => hG x (flat_try_b hx)
      · have hm := findHandler_mem ‹_ = some _›
        exact ih.block G _ fun x hx => hG x (flat_try_h hm hx)
  | «with» h t e body =>
      rw [execStmt]; grp
      all_goals exact ih.block G body fun x hx => hG x (flat_with hx)
  | move dst src => rw [execStmt]; grp
  | release h => rw [execStmt]; grp
  | mapRelease m k =>
      have hm : m ∉ G := gsafe_owner hst fun x h => by simpa [stmtGrowSafe] using h
      rw [execStmt]; grp
      all_goals exact GrowP.setVal' (.inr hm)
  | mapClear m =>
      have hm : m ∉ G := gsafe_owner hst fun x h => by simpa [stmtGrowSafe] using h
      rw [execStmt]; grp
      all_goals exact GrowP.setVal' (.inr hm)
  | mapPut m k x =>
      have hm : m ∉ G := gsafe_owner hst fun x h => by simpa [stmtGrowSafe] using h
      rw [execStmt]; grp
      all_goals first
        | exact GrowP.ofStPres (evalPrim_st _ _)
        | exact GrowP.setVal' (.inr hm)
  | mapMerge a b f =>
      have ha : a ∉ G := gsafe_owner hst fun x h => by simp [stmtGrowSafe] at h; exact h.1
      have hb : b ∉ G := gsafe_owner hst fun x h => by simp [stmtGrowSafe] at h; exact h.2
      rw [execStmt]
      refine GrowP.bind' GrowP.lookup' fun _ => ?_
      split
      · refine GrowP.bind' GrowP.lookup' fun _ => ?_
        split
        · refine GrowP.bind' (GrowP.ofStPres (findFn_st _ _)) fun fn => ?_
          have tail : ∀ es, GrowP G (do
              mergeAll a b (fun k va vb => do
                  let (r, _) ← callFn cx n fn [k, va, vb]
                  match r with
                  | some v => pure v
                  | none => stuck s!"{f} returns no value")
                (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) es
              setVal b none) := fun es =>
            GrowP.bind' (GrowP.mergeAll' ha hb (fun _ _ _ => GrowP.bind' (GrowP.ofEnvPres (callFn_env _ _ _ _))
              fun _ => by grp) (fun _ => GrowP.releaseAllR') es) fun _ =>
              GrowP.setVal' (.inl rfl)
          dsimp only
          split
          · exact GrowP.bind' (GrowP.stuck' _) fun _ => tail _
          · exact tail _
        · exact GrowP.stuck' _
      · exact GrowP.stuck' _
  | withMatch src x t error f =>
      rw [execStmt]; grp
      all_goals first
        | exact ih.block G t fun x hx => hG x (by simp [flattenBlock, Stmt.flatten, hx])
        | exact ih.block G f fun x hx => hG x (by simp [flattenBlock, Stmt.flatten, hx])
  | mapTake x m k body =>
      have hm : m ∉ G := gsafe_owner hst fun x h => by simpa [stmtGrowSafe] using h
      rw [execStmt]; grp
      all_goals first
        | exact GrowP.setVal' (.inr hm)
        | exact ih.block G body fun x hx => hG x (flat_mapTake' hx)
  | «opaque» es as w => rw [execStmt]; grp
  | opaqueBlock b => rw [execStmt]; grp

theorem growAt_succ : GrowAt cx (n + 1) where
  block := grow_block_succ ih
  loop := grow_loop_succ ih
  stmt := grow_stmt_succ ih

end succ

/-- **Statements keep the grow frame**: at every fuel, for every completion. -/
theorem growAt (cx : Ctx) : ∀ n, GrowAt cx n
  | 0 => growAt_zero cx
  | n + 1 => growAt_succ (growAt cx n)

/-- The names a loop body only grows satisfy `GSafe` at every statement of it. -/
theorem growSet_safe (body : List Stmt) : ∀ s ∈ flattenBlock body, GSafe (growSet body) s := by
  intro s hs x hx
  simp only [growSet, List.mem_filter] at hx
  simp only [growSafe, List.all_eq_true] at hx
  exact hx.2 s hs

/-! ## The head of a loop -/

theorem AVal.grow_conc {old new : AVal} {v0 v : Val} (h0 : Conc old v0) (h : Conc new v)
    (hg : v0 = v ∨ ∃ vs0 vs, v0 = .list vs0 ∧ v = .list vs ∧ vs0.length ≤ vs.length) :
    Conc (old.grow new) v := by
  cases old with
  | coll l e0 =>
    cases new with
    | coll l' e =>
      simp only [AVal.grow]
      cases h with
      | list hm he =>
          refine .list ⟨fun lo hlo => ?_, fun hi hhi => hm.2 hi hhi⟩ he
          rcases hg with rfl | ⟨vs0, vs, rfl, hv, hle⟩
          · cases h0 with | list hm0 _ => exact hm0.1 lo hlo
          · cases hv
            cases h0 with | list hm0 _ => exact Int.le_trans (hm0.1 lo hlo) (by exact_mod_cast hle)
      | set hm he =>
          rcases hg with rfl | ⟨_, _, _, hv, _⟩
          · cases h0 with | set hm0 _ => exact .set ⟨hm0.1, hm.2⟩ he
          · cases hv
      | iter he => exact .iter he
    | _ => exact h
  | _ => exact h

theorem AState.lookup_growHead (h st0 : AState) (G : List String) (x : String) :
    (h.growHead st0 G).lookup x =
      (h.lookup x).map fun (t, v) => if G.contains x then (t, (st0.get x).grow v) else (t, v) := by
  induction h with
  | nil => rfl
  | cons p h ih =>
      obtain ⟨y, t, v⟩ := p
      unfold AState.growHead at *
      simp only [List.map_cons, List.lookup_cons]
      by_cases hxy : x = y
      · subst hxy; split <;> simp_all
      · have hne : (x == y) = false := by simpa using hxy
        simp only [hne]
        split <;> (simp only [List.lookup_cons, hne]; exact ih)

/-- The head covers a frame that only grew the lists of `G` since the loop's entry. -/
theorem covers_growHead {H st0 : AState} {G : List String} {env0 env : List (String × Binding)}
    (hH : Covers H env) (h0 : Covers st0 env0) (hg : All2 (GRel G) env0 env) :
    Covers (H.growHead st0 G) env := by
  intro x b w hb hw
  have hHx := hH x b w hb hw
  unfold AState.get at hHx ⊢
  rw [AState.lookup_growHead]
  cases hx : H.lookup x with
  | none => exact .top _
  | some ta =>
      obtain ⟨t, a⟩ := ta
      rw [hx] at hHx
      simp only [Option.map_some]
      split
      · rename_i hG
        have hG : x ∈ G := by simpa using hG
        obtain ⟨b0, hb0, _, _, hv⟩ := All2.lookup_grel hg hb
        simp only at hv
        rcases hv with hv | hv | hv | ⟨vs0, vs, hv0, hv1, hle⟩
        · exact AVal.grow_conc (h0 x b0 w hb0 (hv ▸ hw)) hHx (.inl rfl)
        · rw [hv] at hw; cases hw
        · exact absurd hG hv
        · rw [hv1] at hw; cases hw
          exact AVal.grow_conc (h0 x b0 _ hb0 hv0) hHx (.inr ⟨vs0, vs, rfl, rfl, hle⟩)
      · exact hHx

/-- The invariant at a loop head whose grown lists keep their entry lower bound. -/
theorem SInv.growAt {H st0 : AState} {Γ : Env} {G : List String} {env0 env : List (String × Binding)}
    (h : SInv pg H Γ env) (h0 : Covers st0 env0) (hg : All2 (GRel G) env0 env) :
    SInv pg (H.growHead st0 G) Γ env :=
  h.reshape' (AState.shape_growHead H st0 G) (covers_growHead h.covers h0 hg)

end Core
