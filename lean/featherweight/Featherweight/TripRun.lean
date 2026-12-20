/-
Featherweight Brava — one iteration of a counted loop, at run time (T7, finding #451).

The trip-count rule (R-10-INVARIANT-1, `tripHead` in `Proof.lean`) bounds a counted loop's
accumulators by its maximal trip count. Its soundness is relational: over the iterations, the
counter grows by its step exactly once per completed iteration, and each accumulator by one
increment, which the interval analysis cannot express. This file proves what one completed
iteration does to them, from the run alone: the body `pre; if h < i exit; i = i + k` that the
translation of `for` emits, with `i` and each accumulator assigned once.
-/
import Featherweight.StmtCases
import Featherweight.NoExit

namespace Core

open Core.Proof

theorem AState.lookup_forget (st : AState) (xs : List String) (x : String) :
    (st.forget xs).lookup x = (st.lookup x).map fun (t, v) => if xs.contains x then (t, .top) else (t, v) := by
  induction st with
  | nil => rfl
  | cons p st ih =>
      obtain ⟨y, t, v⟩ := p
      unfold AState.forget at *
      simp only [List.map_cons, List.lookup_cons]
      by_cases h : x = y
      · subst h; split <;> simp_all
      · have hne : (x == y) = false := by simpa using h
        simp only [hne]
        split <;> (simp only [List.lookup_cons, hne]; exact ih)

/-! ## Runs, split -/

theorem bind_ok_of {α β : Type} {x : M α} {f : α → M β} {s s1 s2 : St} {a : α} {b : β}
    (h1 : (ExceptT.run x).run s = (.ok a, s1)) (h2 : (ExceptT.run (f a)).run s1 = (.ok b, s2)) :
    (ExceptT.run (x >>= f)).run s = (.ok b, s2) := by
  simp only [ExceptT.run_bind, StateT.run_bind, h1]
  exact h2

/-- A block that ends normally: its first part ends normally, then the rest does. -/
theorem execBlock_append_ok {cx : Ctx} : ∀ (l1 l2 : List Stmt) (m : Nat) (s s' : St),
    (ExceptT.run (execBlock cx m (l1 ++ l2))).run s = (.ok (), s') →
    ∃ m' s1, (ExceptT.run (execBlock cx m l1)).run s = (.ok (), s1) ∧
      (ExceptT.run (execBlock cx m' l2)).run s1 = (.ok (), s')
  | [], l2, m, s, s', h => by
      cases m with
      | zero => rw [execBlock] at h; cases h
      | succ m => exact ⟨m + 1, s, by rw [execBlock] <;> first | rfl | omega, h⟩
  | x :: l1, l2, m, s, s', h => by
      cases m with
      | zero => rw [execBlock] at h; cases h
      | succ m =>
          rw [List.cons_append, execBlock] at h
          obtain ⟨u, s1, h1, h2⟩ := bind_ok h
          obtain ⟨m', s2, h3, h4⟩ := execBlock_append_ok l1 l2 m s1 s' h2
          exact ⟨m', s2, by rw [execBlock]; exact bind_ok_of h1 h3, h4⟩

/-- A one-statement-headed block that ends normally. -/
theorem execBlock_cons_ok {cx : Ctx} {x : Stmt} {l : List Stmt} {m : Nat} {s s' : St}
    (h : (ExceptT.run (execBlock cx m (x :: l))).run s = (.ok (), s')) :
    ∃ m' s1, (ExceptT.run (execStmt cx m' x)).run s = (.ok (), s1) ∧
      (ExceptT.run (execBlock cx m' l)).run s1 = (.ok (), s') := by
  cases m with
  | zero => rw [execBlock] at h; cases h
  | succ m =>
      rw [execBlock] at h
      obtain ⟨u, s1, h1, h2⟩ := bind_ok h
      exact ⟨m, s1, h1, h2⟩

/-! ## Frames -/

/-- A name of the earlier frame that a run did not assign: the same binding value, or dead. -/
theorem frame_lookup {A : List String} {env1 env : List (String × Binding)} (hfr : Frame A env1 env)
    {x : String} (hx : x ∈ env1.map Prod.fst) {b : Binding} (hb : env.lookup x = some b) :
    ∃ b0, env1.lookup x = some b0 ∧ VRel A (x, b0) (x, b) := by
  obtain ⟨⟨pre, rest, rfl, hall⟩, hnd⟩ := hfr
  have hxr : x ∈ rest.map Prod.fst := by rw [hall.vrel_names]; exact hx
  have hxp : x ∉ pre.map Prod.fst := by
    intro hp
    have hnd' : ((pre ++ rest).map Prod.fst).Nodup := hnd
    rw [List.map_append] at hnd'
    exact (List.nodup_append.mp hnd').2.2 x hp x hxr rfl
  rw [lookup_append_of_not_mem hxp] at hb
  exact All2.lookup_vrel hall hb

/-- A name of the earlier frame that a run did not assign keeps its value, if it has one later. -/
theorem frame_keep {A : List String} {env1 env : List (String × Binding)} (hfr : Frame A env1 env)
    {x : String} (hxA : x ∉ A) (hx : x ∈ env1.map Prod.fst) {b : Binding} {w : Val}
    (hb : env.lookup x = some b) (hw : b.val = some w) :
    ∃ b0, env1.lookup x = some b0 ∧ b0.val = some w := by
  obtain ⟨b0, hb0, _, _, hv⟩ := frame_lookup hfr hx hb
  refine ⟨b0, hb0, ?_⟩
  rcases hv with hv | hv | hv
  · rw [← hv, hw]
  · rw [hw] at hv; cases hv
  · exact absurd hv hxA

theorem frame_names_sub {A : List String} {env1 env : List (String × Binding)} (hfr : Frame A env1 env) :
    ∀ x ∈ env1.map Prod.fst, x ∈ env.map Prod.fst := by
  obtain ⟨⟨pre, rest, rfl, hall⟩, _⟩ := hfr
  intro x hx
  rw [List.map_append]
  exact List.mem_append_right _ (by rw [hall.vrel_names]; exact hx)

/-- The analysis's state with `xs` forgotten covers a later frame of the one it covered, in which
only `xs` was assigned: a name it knows of is one of the earlier frame's. -/
theorem covers_forget {st : AState} {A xs : List String} {env1 env : List (String × Binding)}
    (hc : Covers st env1) (hfr : Frame A env1 env) (hA : ∀ x ∈ A, x ∈ xs)
    (hnames : ∀ x, (st.lookup x).isSome → x ∈ env1.map Prod.fst) :
    Covers (st.forget xs) env := by
  intro x b v hb hv
  unfold AState.get
  rw [AState.lookup_forget]
  cases hl : st.lookup x with
  | none => exact .top v
  | some p =>
      obtain ⟨t, a⟩ := p
      simp only [Option.map_some]
      by_cases hxs : xs.contains x = true
      · simp only [hxs, ↓reduceIte]; exact .top v
      · simp only [hxs, Bool.false_eq_true, ↓reduceIte]
        have hx1 := hnames x (by rw [hl]; rfl)
        have hxA : x ∉ A := fun h => hxs (List.contains_iff_mem.mpr (hA x h))
        obtain ⟨b0, hb0, hv0⟩ := frame_keep hfr hxA hx1 hb hv
        have := hc x b0 v hb0 hv0
        unfold AState.get at this
        rw [hl] at this
        exact this

/-- A name of the frame a block started in, seen after it, through the scope. -/
theorem kept_lookup {A : List String} {env1 env : List (String × Binding)} (hfr : Frame A env1 env)
    {x : String} (hx : x ∈ env1.map Prod.fst) : (kept env1 env).lookup x = env.lookup x := by
  obtain ⟨⟨pre, rest, rfl, hall⟩, hnd⟩ := hfr
  have hlen : rest.length = env1.length := (All2.length_eq hall)
  have hk : kept env1 (pre ++ rest) = rest := by
    unfold kept; rw [List.length_append, ← hlen, Nat.add_sub_cancel, List.drop_left]
  rw [hk]
  have hxr : x ∈ rest.map Prod.fst := by rw [hall.vrel_names]; exact hx
  have hxp : x ∉ pre.map Prod.fst := by
    intro hp
    have hnd' : ((pre ++ rest).map Prod.fst).Nodup := hnd
    rw [List.map_append] at hnd'
    exact (List.nodup_append.mp hnd').2.2 x hp x hxr rfl
  rw [lookup_append_of_not_mem hxp]


/-! ## Statements of a counted loop -/

theorem Hoare.run_ok {α : Type} {P : St → Prop} {x : M α} {Q : α → St → Prop} {E : Signal → St → Prop}
    (h : Hoare P x Q E) {s s' : St} {a : α} (hs : P s) (hr : (ExceptT.run x).run s = (.ok a, s')) : Q a s' := by
  have := h s hs; rw [hr] at this; exact this

theorem assign_run {cx : Ctx} {m : Nat} {x : String} {ex : Expr} {s s' : St}
    (h : (ExceptT.run (execStmt cx m (.assign x ex))).run s = (.ok (), s')) :
    ∃ n b t v0 v s1, m = n + 1 ∧ s.env.lookup x = some b ∧ b.ty = some t ∧
      (ExceptT.run (evalExpr cx n ex)).run s = (.ok v0, s1) ∧ s1.env = s.env ∧
      (ExceptT.run (conform t v0)).run s1 = (.ok v, s1) ∧
      s'.env = updateEnv x (fun b => { b with val := some v }) s.env := by
  cases m with
  | zero => rw [execStmt] at h; cases h
  | succ n =>
    have e : execStmt cx (n + 1) (.assign x ex) = (do
        let b ← lookup x
        let some t := b.ty | stuck s!"{x} is read-only"
        if let some (.handle _) := b.val then
          stuck s!"rebinding {x} would drop the handle it owns"
        let v ← conform t (← evalExpr cx n ex)
        checkPos t v
        setVal x (some v)) := by rw [execStmt]; rfl
    rw [e] at h
    obtain ⟨b, s0, hl, hr⟩ := bind_ok h
    obtain ⟨hs0, hb⟩ := Hoare.run_ok (lookup_post (x := x) s) rfl hl
    subst hs0
    split at hr
    · rename_i t ht
      have hj : ∀ sa s3, (ExceptT.run (do
            let v ← conform t (← evalExpr cx n ex)
            checkPos t v
            setVal x (some v) : M Unit)).run sa = (.ok (), s3) →
          ∃ v0 v s1, (ExceptT.run (evalExpr cx n ex)).run sa = (.ok v0, s1) ∧ s1.env = sa.env ∧
            (ExceptT.run (conform t v0)).run s1 = (.ok v, s1) ∧
            s3.env = updateEnv x (fun b => { b with val := some v }) sa.env := by
        intro sa s3 h0
        obtain ⟨v0, s1, hev, h1⟩ := bind_ok h0
        obtain ⟨v, s2, hcf, h2⟩ := bind_ok h1
        obtain ⟨u2, s4, hcp, h3⟩ := bind_ok h2
        have e1 : s1.env = sa.env := by have := (eval_env cx n).1 ex sa; rw [hev] at this; exact this
        have e2 : s2 = s1 := (Hoare.run_ok (conform_spec t v0 s1) rfl hcf).1
        subst e2
        have e3 : s4 = s2 := Hoare.run_ok (checkPos_sig t v s2) rfl hcp
        subst e3
        have e4 := Hoare.run_ok (setVal_post (x := x) (o := some v) s4) rfl h3
        exact ⟨v0, v, s4, hev, e1, hcf, by rw [e4, e1]⟩
      split at hr
      · obtain ⟨u, s4, hst, _⟩ := bind_ok hr
        simp [stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
          StateT.pure] at hst
        exact absurd (congrArg Prod.fst hst) (by simp)
      · obtain ⟨v0, v, s1, h1, h2, h3, h4⟩ := hj s0 s' hr
        exact ⟨n, b, t, v0, v, s1, rfl, hb, ht, h1, h2, h3, h4⟩
    · simp [stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
          StateT.pure] at hr
      exact absurd (congrArg Prod.fst hr) (by simp)

/-- A declaration that ends normally: the value it binds conforms to the declared type. -/
theorem decl_run {cx : Ctx} {m : Nat} {x : String} {t : Ty} {ex : Expr} {s s' : St}
    (h : (ExceptT.run (execStmt cx m (.decl x t ex))).run s = (.ok (), s')) :
    ∃ v0 v, ConformOk t v0 v ∧ s'.env = (x, ⟨some t, some v⟩) :: s.env := by
  cases m with
  | zero => rw [execStmt] at h; cases h
  | succ n =>
    have e : execStmt cx (n + 1) (.decl x t ex) = (do
        let v ← conform t (← evalExpr cx n ex)
        checkPos t v
        declare x (some t) v) := by rw [execStmt]
    rw [e] at h
    obtain ⟨v0, s1, hev, h1⟩ := bind_ok h
    obtain ⟨v, s2, hcf, h2⟩ := bind_ok h1
    obtain ⟨u2, s4, hcp, h3⟩ := bind_ok h2
    have e1 : s1.env = s.env := by have := (eval_env cx n).1 ex s; rw [hev] at this; exact this
    obtain ⟨e2, hok⟩ := Hoare.run_ok (conform_spec t v0 s1) rfl hcf
    subst e2
    have e3 : s4 = s2 := Hoare.run_ok (checkPos_sig t v s2) rfl hcp
    subst e3
    obtain ⟨_, hs'⟩ := declare_run h3
    exact ⟨v0, v, hok, by rw [hs', e1]⟩

theorem exitTest_run {cx : Ctx} {m : Nat} {c : Expr} {s s' : St}
    (h : (ExceptT.run (execStmt cx m (.cond c [.exit] []))).run s = (.ok (), s')) :
    ∃ n s1, (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool false), s1) ∧ s'.env = s.env := by
  cases m with
  | zero => rw [execStmt] at h; cases h
  | succ n =>
    have e : execStmt cx (n + 1) (.cond c [.exit] []) = (do
        match ← evalExpr cx n c with
        | .bool true => withScope (execBlock cx n [.exit])
        | .bool false => withScope (execBlock cx n [])
        | _ => stuck "if condition is not Boolean") := by rw [execStmt]; rfl
    rw [e] at h
    obtain ⟨v, s1, hev, hr⟩ := bind_ok h
    have e1 : s1.env = s.env := by have := (eval_env cx n).1 c s; rw [hev] at this; exact this
    split at hr
    · rw [withScope_run] at hr
      generalize hq : (ExceptT.run (execBlock cx n [.exit])).run s1 = q at hr
      obtain ⟨r, s2⟩ := q
      cases r with
      | error _ => exact absurd (congrArg Prod.fst hr) (by simp)
      | ok u =>
          exfalso
          cases n with
          | zero => rw [execBlock] at hq; exact absurd (congrArg Prod.fst hq) (by simp [throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure, StateT.pure])
          | succ k =>
              rw [execBlock] at hq
              obtain ⟨_, _, hx, _⟩ := bind_ok hq
              cases k <;> rw [execStmt] at hx <;>
                exact absurd (congrArg Prod.fst hx) (by simp [throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure, StateT.pure])
    · refine ⟨n, s1, hev, ?_⟩
      rw [withScope_run] at hr
      cases n with
      | zero => simp [execBlock, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk,
          pure, StateT.pure] at hr; exact absurd (congrArg Prod.fst hr) (by simp)
      | succ k =>
        have : (ExceptT.run (execBlock cx (k + 1) [])).run s1 = (.ok (), s1) := by
          rw [execBlock]; rfl; omega
        rw [this] at hr
        have := congrArg Prod.snd hr
        simp only at this
        rw [← this, ← e1]; simp [kept]
    · simp [stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
          StateT.pure] at hr
      exact absurd (congrArg Prod.fst hr) (by simp)

/-- An `if` that ends normally: one of its branches ran in a scope of its own. -/
theorem cond_run {cx : Ctx} {m : Nat} {c : Expr} {t f : List Stmt} {s s' : St}
    (h : (ExceptT.run (execStmt cx m (.cond c t f))).run s = (.ok (), s')) :
    ∃ n s1 se, s1.env = s.env ∧ ((ExceptT.run (execBlock cx n t)).run s1 = (.ok (), se) ∨
      (ExceptT.run (execBlock cx n f)).run s1 = (.ok (), se)) ∧ s'.env = kept s.env se.env := by
  cases m with
  | zero => rw [execStmt] at h; cases h
  | succ n =>
    have e : execStmt cx (n + 1) (.cond c t f) = (do
        match ← evalExpr cx n c with
        | .bool true => withScope (execBlock cx n t)
        | .bool false => withScope (execBlock cx n f)
        | _ => stuck "if condition is not Boolean") := by rw [execStmt]; rfl
    rw [e] at h
    obtain ⟨v, s1, hev, hr⟩ := bind_ok h
    have e1 : s1.env = s.env := by have := (eval_env cx n).1 c s; rw [hev] at this; exact this
    split at hr
    · rw [withScope_run] at hr
      generalize hq : (ExceptT.run (execBlock cx n t)).run s1 = q at hr
      obtain ⟨r, s3⟩ := q
      cases r with
      | error _ => exact absurd (congrArg Prod.fst hr) (by simp)
      | ok u =>
          cases u
          refine ⟨n, s1, s3, e1, .inl hq, ?_⟩
          have := congrArg Prod.snd hr
          simp only at this
          rw [← this]
          show kept s1.env s3.env = kept s.env s3.env
          rw [e1]
    · rw [withScope_run] at hr
      generalize hq : (ExceptT.run (execBlock cx n f)).run s1 = q at hr
      obtain ⟨r, s3⟩ := q
      cases r with
      | error _ => exact absurd (congrArg Prod.fst hr) (by simp)
      | ok u =>
          cases u
          refine ⟨n, s1, s3, e1, .inr hq, ?_⟩
          have := congrArg Prod.snd hr
          simp only at this
          rw [← this]
          show kept s1.env s3.env = kept s.env s3.env
          rw [e1]
    · simp [stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
          StateT.pure] at hr
      exact absurd (congrArg Prod.fst hr) (by simp)

theorem assignedIn_append (l1 l2 : List Stmt) : assignedIn (l1 ++ l2) = assignedIn l1 ++ assignedIn l2 := by
  have : ∀ l1 l2 : List Stmt, flattenBlock (l1 ++ l2) = flattenBlock l1 ++ flattenBlock l2 := by
    intro l1 l2; induction l1 with
    | nil => rfl
    | cons s l ih => simp [flattenBlock, ih]
  unfold assignedIn; rw [this, List.flatMap_append]

/-- The exit test and the step of a counted loop (`countedLoop`). -/
def tripTest (h : Expr) (i : String) (down : Bool) : Expr :=
  if down then .prim .lt [.var i, h] else .prim .lt [h, .var i]

def tripIncr (i : String) (k : Int) (down : Bool) : Expr :=
  if down then .prim .sub [.var i, .val (.int k)] else .prim .add [.var i, .val (.int k)]

theorem countedLoop_eq {body pre : List Stmt} {h : Expr} {i : String} {k : Int} {down : Bool}
    (hc : countedLoop body = some (pre, h, i, k, down)) :
    body = pre ++ [.cond (tripTest h i down) [.exit] [], .assign i (tripIncr i k down)] ∧
      0 < k ∧ (assignedIn pre).contains i = false := by
  unfold countedLoop at hc
  split at hc
  · rename_i i0 i' k0 h0 i'' rpre heq
    split at hc
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcond
      subst h1; subst h2
      refine ⟨?_, h3, h4⟩
      have := congrArg List.reverse heq
      simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc] at this
      rw [this]; simp [tripTest, tripIncr]
    · cases hc
  · rename_i i0 i' k0 i'' h0 rpre heq
    split at hc
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcond
      subst h1; subst h2
      refine ⟨?_, h3, h4⟩
      have := congrArg List.reverse heq
      simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc] at this
      rw [this]; simp [tripTest, tripIncr]
    · cases hc
  · cases hc

/-- The operation of an additive update: `+`, or `-` for a subtraction. -/
def accOp : Bool → Prim
  | true => .sub
  | false => .add

/-- An additive update: `acc = acc + e`, or `acc = acc - e`. -/
def accUpd (a : String) (e : Expr) (g : Bool) : Stmt :=
  .assign a (.prim (accOp g) [.var a, e])

theorem accTop_mem : ∀ (B l : List Stmt) {a : String} {e : Expr} {g : Bool} {before : List Stmt},
    (a, e, g, before) ∈ accTop B l → ∃ mid after, before = B ++ mid ∧
      l = mid ++ accUpd a e g :: after ∧
      (assignedIn before).contains a = false ∧ (assignedIn after).contains a = false
  | B, [], _, _, _, _, h => by simp [accTop] at h
  | B, s :: after, a, e, g, before, h => by
      unfold accTop at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · split at h
          · rename_i hc
            simp only [List.mem_singleton, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            obtain ⟨⟨rfl, h1⟩, h2⟩ := hc
            exact ⟨[], after, by simp, by simp [accUpd, accOp], h1, h2⟩
          · simp at h
        · split at h
          · rename_i hc
            simp only [List.mem_singleton, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            obtain ⟨⟨rfl, h1⟩, h2⟩ := hc
            exact ⟨[], after, by simp, by simp [accUpd, accOp], h1, h2⟩
          · simp at h
        · simp at h
      · obtain ⟨mid, after', h1, h2, h3, h4⟩ := accTop_mem (B ++ [s]) after h
        exact ⟨s :: mid, after', by simp [h1], by simp [h2], h3, h4⟩

/-- The element arm of the translation of `for x in c`: the `NONE` arm never completes. -/
def elemCase (scr : Expr) (p : Expr × Option String × Option PanicSite) (x : String) (arm : List Stmt) : Stmt :=
  .case scr [(.none, [.panic p.1 p.2.1 p.2.2]), (.some x, arm)]

theorem accumulators_mem : ∀ (B l : List Stmt) {a : String} {e : Expr} {g : Bool} {before : List Stmt},
    (a, e, g, before) ∈ accumulators B l →
    (∃ mid after, before = B ++ mid ∧ l = mid ++ accUpd a e g :: after ∧
      (assignedIn before).contains a = false ∧ (assignedIn after).contains a = false) ∨
    (∃ mid after scr p x arm amid aafter, before = B ++ mid ++ amid ∧
      l = mid ++ elemCase scr p x arm :: after ∧ arm = amid ++ accUpd a e g :: aafter ∧
      (assignedIn (B ++ mid)).contains a = false ∧ (assignedIn after).contains a = false ∧
      (assignedIn amid).contains a = false ∧ (assignedIn aafter).contains a = false ∧ a ≠ x)
  | B, [], _, _, _, _, h => by simp [accumulators] at h
  | B, s :: after, a, e, g, before, h => by
      unfold accumulators at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i scr p r site x arm h
          obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp h
          split at hqe
          · rename_i hc
            simp only [Option.some.injEq] at hqe
            obtain ⟨a', e', g', b'⟩ := q
            simp only [Prod.mk.injEq] at hqe
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hqe
            simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
            obtain ⟨⟨h1, h2⟩, h3⟩ := hc
            obtain ⟨amid, aafter, hb, harm, h4, h5⟩ := accTop_mem [] arm hq
            simp only [List.nil_append] at hb
            refine .inr ⟨[], after, scr, (p, r, site), x, arm, amid, aafter, by simp [hb], by simp [elemCase], harm,
              by simpa using h1, h2, hb ▸ h4, h5, h3⟩
          · cases hqe
        · obtain ⟨hq, hf⟩ := List.mem_filter.mp h
          obtain ⟨mid, aft, hb, hl, h1, _⟩ := accTop_mem B [s] hq
          simp only [decide_eq_true_eq, Bool.not_eq_true'] at hf
          rcases mid with _ | ⟨y, mid⟩
          · simp only [List.nil_append, List.cons.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            exact .inl ⟨[], after, by simpa using hb, by simp, by simpa using h1, hf⟩
          · simp only [List.cons_append, List.cons.injEq] at hl
            obtain ⟨_, hl⟩ := hl
            cases mid <;> cases hl
      · rcases accumulators_mem (B ++ [s]) after h with
          ⟨mid, after', h1, h2, h3, h4⟩ | ⟨mid, after', scr, p, x, arm, amid, aafter, h1, h2, h3, h4, h5, h6, h7, h8⟩
        · exact .inl ⟨s :: mid, after', by simp [h1], by simp [h2], h3, h4⟩
        · exact .inr ⟨s :: mid, after', scr, p, x, arm, amid, aafter, by simp [h1], by simp [h2], h3,
            by simpa using h4, h5, h6, h7, h8⟩

/-- A statement that, when it completes, ran exactly one of two blocks (`condTop`): `br` and
`other` are the branches of an `if`, or the arms of an optional `case`
(`[some x => t, none => f]`, `[none => t, some x => f]`: the translation of a narrowing `if x?`,
finding #2249), in either order. -/
inductive TwoWay : Stmt → List Stmt → List Stmt → Prop
  | condT (c : Expr) (t f : List Stmt) : TwoWay (.cond c t f) t f
  | condF (c : Expr) (t f : List Stmt) : TwoWay (.cond c t f) f t
  | someT (scr : Expr) (x : String) (t f : List Stmt) : TwoWay (.case scr [(.some x, t), (.none, f)]) t f
  | someF (scr : Expr) (x : String) (t f : List Stmt) : TwoWay (.case scr [(.some x, t), (.none, f)]) f t
  | noneT (scr : Expr) (x : String) (t f : List Stmt) : TwoWay (.case scr [(.none, t), (.some x, f)]) t f
  | noneF (scr : Expr) (x : String) (t f : List Stmt) : TwoWay (.case scr [(.none, t), (.some x, f)]) f t

/-- A conditional update (`condTop`): `cs` is a two-way statement (`TwoWay`) one block of which is
`tmid`, the update, then `tafter`, the variable assigned in neither `tmid`, `tafter` nor the other
block (`top`); or one block of which is `tmid`, a conditional update `cs'` (whose own statements
before the update are `tmid'`), then `tafter`, under the same conditions (`nest`, finding #880). -/
inductive CondUpd (a : String) (e : Expr) (g : Bool) : Stmt → List Stmt → Prop
  | top (cs : Stmt) (br other tmid tafter : List Stmt) :
      TwoWay cs br other → br = tmid ++ accUpd a e g :: tafter → (assignedIn other).contains a = false →
      (assignedIn tmid).contains a = false → (assignedIn tafter).contains a = false →
      CondUpd a e g cs tmid
  | nest (cs : Stmt) (br other tmid : List Stmt) (cs' : Stmt) (tmid' tafter : List Stmt) :
      CondUpd a e g cs' tmid' → TwoWay cs br other → br = tmid ++ cs' :: tafter →
      (assignedIn other).contains a = false →
      (assignedIn tmid).contains a = false → (assignedIn tafter).contains a = false →
      CondUpd a e g cs (tmid ++ tmid')

/-- One branch's entries of `condTop`: an update at the branch's top (`accTop`) or a nested
conditional update (`condTop`), kept by the filter of the enclosing `if`. -/
theorem condTop_branch {B br other after : List Stmt} {a : String} {e : Expr} {g : Bool}
    {before : List Stmt}
    (ih : ∀ {q : String × Expr × Bool × List Stmt}, q ∈ condTop [] br →
      ∃ mid cs after tmid, q.2.2.2 = [] ++ mid ++ tmid ∧ br = mid ++ cs :: after ∧
        CondUpd q.1 q.2.1 q.2.2.1 cs tmid ∧ (assignedIn ([] ++ mid)).contains q.1 = false ∧
        (assignedIn after).contains q.1 = false)
    (h : (a, e, g, before) ∈ (accTop [] br ++ condTop [] br).filterMap fun q =>
      if !(assignedIn other).contains q.1 && !(assignedIn B).contains q.1 &&
        !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, B ++ q.2.2.2) else none) :
    ∃ pfx X tafter tm, before = B ++ tm ∧ (assignedIn other).contains a = false ∧
      (assignedIn B).contains a = false ∧ (assignedIn after).contains a = false ∧
      br = pfx ++ X :: tafter ∧ (assignedIn tafter).contains a = false ∧
      (assignedIn pfx).contains a = false ∧
      ((X = accUpd a e g ∧ tm = pfx) ∨ ∃ tm2, tm = pfx ++ tm2 ∧ CondUpd a e g X tm2) := by
  obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp h
  split at hqe
  · rename_i hc
    obtain ⟨a', e', g', b'⟩ := q
    simp only [Option.some.injEq, Prod.mk.injEq] at hqe
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hqe
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨tmid, tafter, hb, ht, h4, h5⟩ := accTop_mem [] br hq
      simp only [List.nil_append] at hb
      exact ⟨tmid, _, tafter, tmid, by rw [hb], h1, h2, h3, ht, h5, hb ▸ h4, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨mid, cs, aft, tmid, hb, ht, hcu, h4, h5⟩ := ih hq
      simp only [List.nil_append] at hb h4
      exact ⟨mid, cs, aft, mid ++ tmid, by rw [hb], h1, h2, h3, ht, h5, h4, .inr ⟨tmid, rfl, hcu⟩⟩
  · cases hqe

/-- The entries of `condTop` at a two-way statement `cs` (`TwoWay`, both ways): those of either
block, kept by the filter, and those after it; `iht`, `ihf`, `iha` are `condTop_mem` on the
blocks and on the rest. -/
theorem condTop_two {B t f after : List Stmt} {cs : Stmt} {a : String} {e : Expr} {g : Bool}
    {before : List Stmt} (hT : TwoWay cs t f) (hF : TwoWay cs f t)
    (iht : ∀ {q : String × Expr × Bool × List Stmt}, q ∈ condTop [] t →
      ∃ mid cs after tmid, q.2.2.2 = [] ++ mid ++ tmid ∧ t = mid ++ cs :: after ∧
        CondUpd q.1 q.2.1 q.2.2.1 cs tmid ∧ (assignedIn ([] ++ mid)).contains q.1 = false ∧
        (assignedIn after).contains q.1 = false)
    (ihf : ∀ {q : String × Expr × Bool × List Stmt}, q ∈ condTop [] f →
      ∃ mid cs after tmid, q.2.2.2 = [] ++ mid ++ tmid ∧ f = mid ++ cs :: after ∧
        CondUpd q.1 q.2.1 q.2.2.1 cs tmid ∧ (assignedIn ([] ++ mid)).contains q.1 = false ∧
        (assignedIn after).contains q.1 = false)
    (iha : (a, e, g, before) ∈ condTop (B ++ [cs]) after →
      ∃ mid cs' after' tmid, before = B ++ [cs] ++ mid ++ tmid ∧ after = mid ++ cs' :: after' ∧
        CondUpd a e g cs' tmid ∧ (assignedIn (B ++ [cs] ++ mid)).contains a = false ∧
        (assignedIn after').contains a = false)
    (h : (a, e, g, before) ∈
      ((accTop [] t ++ condTop [] t).filterMap fun q =>
        if !(assignedIn f).contains q.1 && !(assignedIn B).contains q.1 &&
          !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, B ++ q.2.2.2) else none) ++
      ((accTop [] f ++ condTop [] f).filterMap fun q =>
        if !(assignedIn t).contains q.1 && !(assignedIn B).contains q.1 &&
          !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, B ++ q.2.2.2) else none) ++
      condTop (B ++ [cs]) after) :
    ∃ mid cs' after' tmid, before = B ++ mid ++ tmid ∧
      cs :: after = mid ++ cs' :: after' ∧ CondUpd a e g cs' tmid ∧
      (assignedIn (B ++ mid)).contains a = false ∧ (assignedIn after').contains a = false := by
  have mk : ∀ {pfx X tafter tm}, (assignedIn pfx).contains a = false →
      (assignedIn tafter).contains a = false →
      ((X = accUpd a e g ∧ tm = pfx) ∨ ∃ tm2, tm = pfx ++ tm2 ∧ CondUpd a e g X tm2) →
      ((t = pfx ++ X :: tafter ∧ (assignedIn f).contains a = false) ∨
       (f = pfx ++ X :: tafter ∧ (assignedIn t).contains a = false)) →
      CondUpd a e g cs tm := by
    intro pfx X tafter tm hp hta hX hside
    rcases hside with ⟨hbr, ho⟩ | ⟨hbr, ho⟩
    · rcases hX with ⟨rfl, rfl⟩ | ⟨tm2, rfl, hcu⟩
      · exact .top cs t f _ tafter hT hbr ho hp hta
      · exact .nest cs t f pfx X tm2 tafter hcu hT hbr ho hp hta
    · rcases hX with ⟨rfl, rfl⟩ | ⟨tm2, rfl, hcu⟩
      · exact .top cs f t _ tafter hF hbr ho hp hta
      · exact .nest cs f t pfx X tm2 tafter hcu hF hbr ho hp hta
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨pfx, X, tafter, tm, hb, ho, hB, haf, hbr, hta, hp, hX⟩ := condTop_branch iht h
      exact ⟨[], cs, after, tm, by simp [hb], by simp,
        mk hp hta hX (.inl ⟨hbr, ho⟩), by simpa using hB, haf⟩
    · obtain ⟨pfx, X, tafter, tm, hb, ho, hB, haf, hbr, hta, hp, hX⟩ := condTop_branch ihf h
      exact ⟨[], cs, after, tm, by simp [hb], by simp,
        mk hp hta hX (.inr ⟨hbr, ho⟩), by simpa using hB, haf⟩
  · obtain ⟨mid, cs', after', tmid, h1, h2, h3, h4, h5⟩ := iha h
    exact ⟨cs :: mid, cs', after', tmid, by simp [h1], by simp [h2], h3, by simpa using h4, h5⟩

theorem condTop_mem (B l : List Stmt) {a : String} {e : Expr} {g : Bool} {before : List Stmt}
    (h : (a, e, g, before) ∈ condTop B l) : ∃ mid cs after tmid, before = B ++ mid ++ tmid ∧
      l = mid ++ cs :: after ∧ CondUpd a e g cs tmid ∧
      (assignedIn (B ++ mid)).contains a = false ∧ (assignedIn after).contains a = false := by
  rw [condTop.eq_def] at h
  split at h
  · simp at h
  · rename_i c t f after
    exact condTop_two (.condT c t f) (.condF c t f) (fun {q} hq => condTop_mem [] t hq)
      (fun {q} hq => condTop_mem [] f hq) (fun hq => condTop_mem (B ++ [.cond c t f]) after hq) h
  · rename_i scr x t f after
    exact condTop_two (.someT scr x t f) (.someF scr x t f) (fun {q} hq => condTop_mem [] t hq)
      (fun {q} hq => condTop_mem [] f hq)
      (fun hq => condTop_mem (B ++ [.case scr [(.some x, t), (.none, f)]]) after hq) h
  · rename_i scr t x f after
    exact condTop_two (.noneT scr x t f) (.noneF scr x t f) (fun {q} hq => condTop_mem [] t hq)
      (fun {q} hq => condTop_mem [] f hq)
      (fun hq => condTop_mem (B ++ [.case scr [(.none, t), (.some x, f)]]) after hq) h
  · rename_i s after _ _ _
    obtain ⟨mid, cs, after', tmid, h1, h2, h3, h4, h5⟩ := condTop_mem (B ++ [s]) after h
    exact ⟨s :: mid, cs, after', tmid, by simp [h1], by simp [h2], h3, by simpa using h4, h5⟩
termination_by sizeOf l
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem condAccs_mem : ∀ (B l : List Stmt) {a : String} {e : Expr} {g : Bool} {before : List Stmt},
    (a, e, g, before) ∈ condAccs B l →
    (∃ mid cs after tmid, before = B ++ mid ++ tmid ∧ l = mid ++ cs :: after ∧ CondUpd a e g cs tmid ∧
      (assignedIn (B ++ mid)).contains a = false ∧ (assignedIn after).contains a = false) ∨
    (∃ mid after scr p x arm amid cs aafter tmid, before = B ++ mid ++ (amid ++ tmid) ∧
      l = mid ++ elemCase scr p x arm :: after ∧ arm = amid ++ cs :: aafter ∧ CondUpd a e g cs tmid ∧
      (assignedIn (B ++ mid)).contains a = false ∧ (assignedIn after).contains a = false ∧
      (assignedIn amid).contains a = false ∧ (assignedIn aafter).contains a = false ∧ a ≠ x)
  | B, [], _, _, _, _, h => by simp [condAccs] at h
  | B, s :: after, a, e, g, before, h => by
      unfold condAccs at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i scr p r site x arm h
          obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp h
          split at hqe
          · rename_i hc
            simp only [Option.some.injEq] at hqe
            obtain ⟨a', e', g', b'⟩ := q
            simp only [Prod.mk.injEq] at hqe
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hqe
            simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
            obtain ⟨⟨h1, h2⟩, h3⟩ := hc
            obtain ⟨amid, cs, aafter, tmid, hb, harm, hcu, h4, h5⟩ := condTop_mem [] arm hq
            simp only [List.nil_append] at hb h4
            refine .inr ⟨[], after, scr, (p, r, site), x, arm, amid, cs, aafter, tmid, by simp [hb], by simp [elemCase], harm,
              hcu, by simpa using h1, h2, h4, h5, h3⟩
          · cases hqe
        · obtain ⟨hq, hf⟩ := List.mem_filter.mp h
          obtain ⟨mid, cs, aft, tmid, hb, hl, hcu, h1, _⟩ := condTop_mem B [s] hq
          simp only [decide_eq_true_eq, Bool.not_eq_true'] at hf
          rcases mid with _ | ⟨y, mid⟩
          · simp only [List.nil_append, List.cons.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            exact .inl ⟨[], s, after, tmid, by simpa using hb, by simp, hcu, by simpa using h1, hf⟩
          · simp only [List.cons_append, List.cons.injEq] at hl
            obtain ⟨_, hl⟩ := hl
            cases mid <;> cases hl
      · rcases condAccs_mem (B ++ [s]) after h with
          ⟨mid, cs, after', tmid, h1, h2, h3, h4, h5⟩ |
          ⟨mid, after', scr, p, x, arm, amid, cs, aafter, tmid, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · exact .inl ⟨s :: mid, cs, after', tmid, by simp [h1], by simp [h2], h3, by simpa using h4, h5⟩
        · exact .inr ⟨s :: mid, after', scr, p, x, arm, amid, cs, aafter, tmid, by simp [h1], by simp [h2], h3,
            h4, by simpa using h5, h6, h7, h8, h9⟩

theorem assignedIn_elemCase {scr : Expr} {p : Expr × Option String × Option PanicSite} {x : String} {arm : List Stmt} {a : String}
    (h : a ∈ assignedIn arm) : a ∈ assignedIn [elemCase scr p x arm] := by
  unfold elemCase
  exact asg_arm (p := .some x) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h

/-- An accumulator is assigned in the statements before the test. -/
theorem acc_mem_pre {pre : List Stmt} {a : String} {e : Expr} {g : Bool} {before : List Stmt}
    (hm : (a, e, g, before) ∈ accumulators [] pre) : a ∈ assignedIn pre := by
  have hu : a ∈ assignedIn [accUpd a e g] := by simp [assignedIn, flattenBlock, Stmt.flatten, accUpd]
  rcases accumulators_mem [] pre hm with ⟨mid, after, _, hp, _, _⟩ | ⟨mid, after, scr, p, x, arm, amid, aafter, _, hp, harm, _⟩
  · subst hp
    rw [assignedIn_append]
    refine List.mem_append_right _ ?_
    rw [assignedIn_cons]; exact List.mem_append_left _ hu
  · subst hp
    rw [assignedIn_append]
    refine List.mem_append_right _ ?_
    rw [assignedIn_cons]
    refine List.mem_append_left _ (assignedIn_elemCase ?_)
    subst harm
    rw [assignedIn_append, assignedIn_cons]
    exact List.mem_append_right _ (List.mem_append_left _ hu)


/-- What a block of a two-way statement assigns, the statement assigns. -/
theorem twoWay_asg {cs : Stmt} {br other : List Stmt} {x : String} (htw : TwoWay cs br other)
    (h : x ∈ assignedIn br) : x ∈ assignedIn [cs] := by
  cases htw with
  | condT => exact asg_cond_t h
  | condF => exact asg_cond_f h
  | someT scr y t f => exact asg_arm (p := .some y) (List.mem_cons_self ..) h
  | someF scr y t f => exact asg_arm (p := .none) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h
  | noneT scr y t f => exact asg_arm (p := .none) (List.mem_cons_self ..) h
  | noneF scr y t f => exact asg_arm (p := .some y) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h

theorem condUpd_mem {a : String} {e : Expr} {g : Bool} {cs : Stmt} {tmid : List Stmt}
    (h : CondUpd a e g cs tmid) : a ∈ assignedIn [cs] := by
  have hu : a ∈ assignedIn [accUpd a e g] := by simp [assignedIn, flattenBlock, Stmt.flatten, accUpd]
  induction h with
  | top cs br other tmid tafter htw hbr _ _ _ =>
    subst hbr
    refine twoWay_asg htw ?_
    rw [assignedIn_append, assignedIn_cons]
    exact List.mem_append_right _ (List.mem_append_left _ hu)
  | nest cs br other tmid cs' tmid' tafter _ htw hbr _ _ _ ih =>
    subst hbr
    refine twoWay_asg htw ?_
    rw [assignedIn_append, assignedIn_cons]
    exact List.mem_append_right _ (List.mem_append_left _ ih)

/-- A conditional accumulator is assigned in the statements before the test. -/
theorem condAcc_mem_pre {pre : List Stmt} {a : String} {e : Expr} {g : Bool} {before : List Stmt}
    (hm : (a, e, g, before) ∈ condAccs [] pre) : a ∈ assignedIn pre := by
  rcases condAccs_mem [] pre hm with ⟨mid, cs, after, tmid, _, hp, hcu, _⟩ |
    ⟨mid, after, scr, p, x, arm, amid, cs, aafter, tmid, _, hp, harm, hcu, _⟩
  · subst hp
    rw [assignedIn_append]
    refine List.mem_append_right _ ?_
    rw [assignedIn_cons]; exact List.mem_append_left _ (condUpd_mem hcu)
  · subst hp
    rw [assignedIn_append]
    refine List.mem_append_right _ ?_
    rw [assignedIn_cons]
    refine List.mem_append_left _ (assignedIn_elemCase ?_)
    subst harm
    rw [assignedIn_append, assignedIn_cons]
    exact List.mem_append_right _ (List.mem_append_left _ (condUpd_mem hcu))

theorem declare_run {x : String} {ty : Option Ty} {v : Val} {s s' : St}
    (h : (ExceptT.run (declare x ty v)).run s = (.ok (), s')) :
    s.env.lookup x = none ∧ s'.env = (x, ⟨ty, some v⟩) :: s.env := by
  have H : Hoare (· = s) (declare x ty v)
      (fun _ s1 => s.env.lookup x = none ∧ s1.env = (x, ⟨ty, some v⟩) :: s.env) (fun _ _ => True) := by
    unfold declare
    refine Hoare.bind' Hoare.get' fun st => ?_
    dsimp only
    split
    · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ _ => trivial) fun _ _ h => h.elim
    next hx =>
      refine Hoare.post Hoare.modify' fun _ _ ⟨s0, ⟨h0, e0⟩, he⟩ => ?_
      subst h0; subst e0; subst he
      exact ⟨Option.not_isSome_iff_eq_none.mp hx, rfl⟩
  have := H s rfl
  rw [h] at this
  exact this

theorem panicBlock_err {cx : Ctx} {p : Expr} {r : Option String} {site : Option PanicSite} : ∀ (n : Nat) (s : St) (s' : St),
    (ExceptT.run (execBlock cx n [.panic p r site])).run s ≠ (.ok (), s') := by
  intro n s s' h
  cases n with
  | zero => rw [execBlock] at h; cases h
  | succ k =>
    rw [execBlock] at h
    obtain ⟨u, s1, h1, _⟩ := bind_ok h
    cases k with
    | zero => rw [execStmt] at h1; cases h1
    | succ j =>
      have e : execStmt cx (j + 1) (.panic p r site) = (do throw (payloadAt r site (← evalExpr cx j p)) : M Unit) := by
        rw [execStmt]
      rw [e] at h1
      obtain ⟨v, s2, _, h3⟩ := bind_ok h1
      cases h3

theorem case_some_run {cx : Ctx} (ho : OracleFits cx) {m : Nat} {scr : Expr} {p : Expr × Option String × Option PanicSite} {x : String} {arm : List Stmt}
    {s s' : St} (hfit : EnvFits s.env)
    (h : (ExceptT.run (execStmt cx m (elemCase scr p x arm))).run s = (.ok (), s')) :
    ∃ n sd se, s.env.lookup x = none ∧ (∃ pv, Fits pv ∧ sd.env = (x, ⟨none, some pv⟩) :: s.env) ∧
      (ExceptT.run (execBlock cx n arm)).run sd = (.ok (), se) ∧ s'.env = kept s.env se.env := by
  cases m with
  | zero => rw [execStmt] at h; cases h
  | succ n =>
    rw [elemCase, execStmt] at h
    obtain ⟨v, s1, hev, h2⟩ := bind_ok h
    have e1 : s1.env = s.env := by have := (eval_env cx n).1 scr s; rw [hev] at this; exact this
    have hfv : Fits v := runFits ho n scr s v s1 hfit hev
    cases v with
    | none =>
        simp only [List.findSome?, matchPat, Option.map] at h2
        rw [withScope_run] at h2
        generalize hq : (ExceptT.run (execBlock cx n [.panic p.1 p.2.1 p.2.2])).run s1 = q at h2
        obtain ⟨r, s3⟩ := q
        cases r with
        | error _ => cases h2
        | ok u => exact absurd hq (panicBlock_err (p := p.1) (r := p.2.1) (site := p.2.2) n s1 s3)
    | some pv =>
        simp only [List.findSome?, matchPat, Option.map] at h2
        rw [withScope_run] at h2
        generalize hq : (ExceptT.run (do declare x none pv; execBlock cx n arm : M Unit)).run s1 = q at h2
        obtain ⟨r, s3⟩ := q
        cases h2
        obtain ⟨u, sd, hd, hb⟩ := bind_ok hq
        obtain ⟨hx, hsd⟩ := declare_run hd
        refine ⟨n, sd, s3, e1 ▸ hx, ⟨pv, by cases hfv; assumption, by rw [hsd, e1]⟩, hb, by rw [e1]⟩
    | _ =>
        simp [List.findSome?, matchPat, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
          ExceptT.mk, pure, StateT.pure] at h2 <;> cases h2


/-- A block that ends abruptly: its first part does, or ends normally and then the rest does. -/
theorem bind_err' {α β : Type} {x : M α} {f : α → M β} {s s2 : St} {e : Signal}
    (h : (ExceptT.run (x >>= f)).run s = (.error e, s2)) :
    (ExceptT.run x).run s = (.error e, s2) ∨
    ∃ a s1, (ExceptT.run x).run s = (.ok a, s1) ∧ (ExceptT.run (f a)).run s1 = (.error e, s2) := by
  simp only [ExceptT.run_bind, StateT.run_bind] at h
  generalize hp : StateT.run (ExceptT.run x) s = p at h
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => exact .inr ⟨a, s1, rfl, h⟩
  | error e' => cases h; exact .inl rfl

theorem bind_err_of {α β : Type} {x : M α} {f : α → M β} {s s1 : St} {e : Signal}
    (h1 : (ExceptT.run x).run s = (.error e, s1)) : (ExceptT.run (x >>= f)).run s = (.error e, s1) := by
  simp only [ExceptT.run_bind, StateT.run_bind, h1]
  rfl

theorem bind_okerr {α β : Type} {x : M α} {f : α → M β} {s s1 s2 : St} {a : α} {e : Signal}
    (h1 : (ExceptT.run x).run s = (.ok a, s1)) (h2 : (ExceptT.run (f a)).run s1 = (.error e, s2)) :
    (ExceptT.run (x >>= f)).run s = (.error e, s2) := by
  simp only [ExceptT.run_bind, StateT.run_bind, h1]
  exact h2

theorem execBlock_append_err {cx : Ctx} : ∀ (l1 l2 : List Stmt) (m : Nat) (s s' : St) (e : Signal),
    (ExceptT.run (execBlock cx m (l1 ++ l2))).run s = (.error e, s') →
    (ExceptT.run (execBlock cx m l1)).run s = (.error e, s') ∨
    ∃ m' s1, (ExceptT.run (execBlock cx m l1)).run s = (.ok (), s1) ∧
      (ExceptT.run (execBlock cx m' l2)).run s1 = (.error e, s')
  | [], l2, m, s, s', e, h => by
      cases m with
      | zero => left; rw [execBlock] at h ⊢; exact h
      | succ m => exact .inr ⟨m + 1, s, by rw [execBlock] <;> first | rfl | omega, h⟩
  | x :: l1, l2, m, s, s', e, h => by
      cases m with
      | zero => left; rw [execBlock] at h ⊢; exact h
      | succ m =>
          rw [List.cons_append, execBlock] at h
          rcases bind_err' h with h1 | ⟨u, s1, h1, h2⟩
          · left; rw [execBlock]; exact bind_err_of h1
          · rcases execBlock_append_err l1 l2 m s1 s' e h2 with h3 | ⟨m', s2, h3, h4⟩
            · left; rw [execBlock]; exact bind_okerr h1 h3
            · right; exact ⟨m', s2, by rw [execBlock]; exact bind_ok_of h1 h3, h4⟩

/-- `[exit]` signals, and changes nothing. -/
theorem exitBlock_run {cx : Ctx} : ∀ (n : Nat) (s : St), ∃ e, (ExceptT.run (execBlock cx n [.exit])).run s = (.error e, s)
  | 0, s => ⟨.fuel, by rw [execBlock]; rfl⟩
  | k + 1, s => by
      rw [execBlock]
      cases k with
      | zero => exact ⟨.fuel, by rw [execStmt]; rfl⟩
      | succ j => exact ⟨.exit, by rw [execStmt]; rfl⟩

/-- The exit test, when it leaves: its condition held, and nothing changed. -/
theorem exitTest_exit {cx : Ctx} {m : Nat} {c : Expr} {s s' : St}
    (h : (ExceptT.run (execStmt cx m (.cond c [.exit] []))).run s = (.error .exit, s')) :
    ∃ n s1, (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool true), s1) ∧ s'.env = s.env := by
  cases m with
  | zero => rw [execStmt] at h; cases h
  | succ n =>
    have e : execStmt cx (n + 1) (.cond c [.exit] []) = (do
        match ← evalExpr cx n c with
        | .bool true => withScope (execBlock cx n [.exit])
        | .bool false => withScope (execBlock cx n [])
        | _ => stuck "if condition is not Boolean") := by rw [execStmt]; rfl
    rw [e] at h
    rcases bind_err' h with h1 | ⟨v, s1, hev, hr⟩
    · exfalso
      have := (nxAt cx n).expr c s trivial
      rw [h1] at this
      exact this rfl
    have e1 : s1.env = s.env := by have := (eval_env cx n).1 c s; rw [hev] at this; exact this
    split at hr
    · refine ⟨n, s1, hev, ?_⟩
      rw [withScope_run] at hr
      obtain ⟨e', he'⟩ := exitBlock_run (cx := cx) n s1
      rw [he'] at hr
      cases hr
      simp [kept, e1]
    · exfalso
      rw [withScope_run] at hr
      cases n with
      | zero =>
        have : (ExceptT.run (execBlock cx 0 [])).run s1 = (.error .fuel, s1) := by rw [execBlock]; rfl
        rw [this] at hr
        cases hr
      | succ k =>
        have : (ExceptT.run (execBlock cx (k + 1) [])).run s1 = (.ok (), s1) := by
          rw [execBlock]; rfl; omega
        rw [this] at hr
        cases hr
    · cases hr

theorem conform_int {t : Ty} {x : Int} {v : Val} {s s' : St}
    (h : (ExceptT.run (conform t (.int x))).run s = (.ok v, s')) : v = .int x := by
  cases t <;> simp [conform, stuck, raise, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
    ExceptT.mk, pure, StateT.pure, ExceptT.pure] at h
  all_goals (try split at h)
  all_goals (try simp at h)
  all_goals (try (obtain ⟨rfl, -⟩ := h; rfl))
  all_goals (try simp [StateT.pure, pure] at h)
  all_goals (try (obtain ⟨rfl, -⟩ := h; rfl))
  all_goals exact absurd (congrArg Prod.fst h) (by simp)

theorem conform_num {t : Ty} {I : Itv} {w v : Val} {s s' : St} (hw : Conc (.num I) w)
    (h : (ExceptT.run (conform t w)).run s = (.ok v, s')) : Conc (.num I) v := by
  cases hw with
  | int hm =>
    cases t <;> simp [conform, stuck, raise, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
      ExceptT.mk, pure, StateT.pure, ExceptT.pure] at h
    all_goals (try split at h)
    all_goals (try simp at h)
    all_goals (try (obtain ⟨rfl, -⟩ := h))
    all_goals (try exact .int hm)
  | dec p hm =>
    cases t <;> simp [conform, stuck, raise, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
      ExceptT.mk, pure, StateT.pure, ExceptT.pure] at h
    all_goals (try split at h)
    all_goals (try split at h)
    all_goals (try simp at h)
    all_goals (try (obtain ⟨rfl, -⟩ := h))
    all_goals (try exact .dec _ hm)
  | flt f b h1 h2 =>
    cases t <;> simp [conform, stuck, raise, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
      ExceptT.mk, pure, StateT.pure, ExceptT.pure] at h
    all_goals (try split at h)
    all_goals (try split at h)
    all_goals (try simp at h)
    all_goals (try (obtain ⟨rfl, -⟩ := h))
    all_goals (try exact .flt _ _ h1 h2)
    all_goals (cases hn : normFloat b <;> simp only [hn] at h)
    all_goals (try simp [StateT.pure, pure] at h)
    all_goals (try (split at h <;> simp [StateT.pure, pure] at h))
    all_goals (try (obtain ⟨rfl, -⟩ := h; exact .flt _ _ h1 h2))
    all_goals exact absurd (congrArg Prod.fst h) (by simp)

theorem add_int_k {w v : Val} {k : Int} {s s' : St}
    (h : (ExceptT.run (evalPrim .add [w, .int k])).run s = (.ok v, s')) : ∃ a, w = .int a ∧ v = .int (a + k) := by
  cases w <;> prim_cases h
  exact ⟨_, rfl, rfl⟩

theorem lt_false {vh : Val} {a : Int} {s s' : St}
    (h : (ExceptT.run (evalPrim .lt [vh, .int a])).run s = (.ok (.bool false), s')) : ∃ c, vh = .int c ∧ a ≤ c := by
  cases vh with
  | int c =>
      simp [evalPrim, orderResult, cmpVal, ExceptT.run, StateT.run, pure, StateT.pure, ExceptT.pure] at h
      refine ⟨c, rfl, ?_⟩
      have h1 := congrArg Prod.fst h
      rcases Int.lt_or_le c a with hl | hl
      · have hc : compare c a = .lt := by simp [compare, compareOfLessAndEq, hl]
        simp [hc, ExceptT.mk, StateT.pure, pure] at h1
      · exact hl
  | _ =>
      simp [evalPrim, orderResult, cmpVal, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
        ExceptT.mk, pure, StateT.pure, ExceptT.pure] at h
      exact absurd (congrArg Prod.fst h) (by simp)

theorem lt_int_right {vh : Val} {a : Int} {b : Bool} {s s' : St}
    (h : (ExceptT.run (evalPrim .lt [vh, .int a])).run s = (.ok (.bool b), s')) :
    ∃ c, vh = .int c ∧ (b = true ↔ c < a) := by
  cases vh with
  | int c =>
      refine ⟨c, rfl, ?_⟩
      have h1 : (ExceptT.run (evalPrim .lt [.int c, .int a])).run s = (.ok (.bool (compare c a == .lt)), s) := rfl
      rw [h1] at h
      have hb := congrArg (fun p => p.1) h
      simp only [Except.ok.injEq, Val.bool.injEq] at hb
      subst hb
      simp [beq_iff_eq, Int.compare_eq_lt]
  | _ =>
      simp [evalPrim, orderResult, cmpVal, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
        ExceptT.mk, pure, StateT.pure] at h
      exact absurd (congrArg Prod.fst h) (by simp)

theorem lt_int_left {vh : Val} {a : Int} {b : Bool} {s s' : St}
    (h : (ExceptT.run (evalPrim .lt [.int a, vh])).run s = (.ok (.bool b), s')) :
    ∃ c, vh = .int c ∧ (b = true ↔ a < c) := by
  cases vh with
  | int c =>
      refine ⟨c, rfl, ?_⟩
      have h1 : (ExceptT.run (evalPrim .lt [.int a, .int c])).run s = (.ok (.bool (compare a c == .lt)), s) := rfl
      rw [h1] at h
      have hb := congrArg (fun p => p.1) h
      simp only [Except.ok.injEq, Val.bool.injEq] at hb
      subst hb
      simp [beq_iff_eq, Int.compare_eq_lt]
  | _ =>
      simp [evalPrim, orderResult, cmpVal, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
        ExceptT.mk, pure, StateT.pure] at h
      exact absurd (congrArg Prod.fst h) (by simp)

theorem sub_int_k {w v : Val} {k : Int} {s s' : St}
    (h : (ExceptT.run (evalPrim .sub [w, .int k])).run s = (.ok v, s')) : ∃ a, w = .int a ∧ v = .int (a - k) := by
  cases w <;> prim_cases h
  exact ⟨_, rfl, rfl⟩

/-- The units of a number: an integer, or a decimal's count of its smallest unit. -/
def Val.numUnits : Val → Option Int
  | .int n => Option.some n
  | .dec u _ => Option.some u
  | _ => Option.none

theorem lt_cmp {x y : Val} {b : Bool} {s s' : St}
    (h : (ExceptT.run (evalPrim .lt [x, y])).run s = (.ok (.bool b), s')) :
    ∃ o, cmpVal x y = some o ∧ b = (o == .lt) := by
  have e : evalPrim .lt [x, y] = orderResult (· == .lt) x y := by simp [evalPrim]
  rw [e] at h
  unfold orderResult at h
  split at h
  · rename_i o ho
    refine ⟨o, ho, ?_⟩
    have hb := congrArg (fun p => p.1) h
    simp only [run_pure, Except.ok.injEq, Val.bool.injEq] at hb
    exact hb.symm
  · cases h

theorem cmp_units {x y : Val} {o : Ordering} (ho : cmpVal x y = some o)
    (hx : x.numUnits.isSome ∨ y.numUnits.isSome) :
    ∃ cx cy, x.numUnits = some cx ∧ y.numUnits = some cy ∧ o = compare cx cy := by
  cases x <;> cases y <;> simp [Val.numUnits, cmpVal] at ho hx ⊢
  all_goals first
    | exact ho.symm
    | (obtain ⟨_, ho⟩ := ho; exact ho.symm)
    | skip

/-- `x < y` on numbers with units, one of them known. -/
theorem lt_units {x y : Val} {b : Bool} {s s' : St}
    (h : (ExceptT.run (evalPrim .lt [x, y])).run s = (.ok (.bool b), s'))
    (hx : x.numUnits.isSome ∨ y.numUnits.isSome) :
    ∃ cx cy, x.numUnits = some cx ∧ y.numUnits = some cy ∧ (b = true ↔ cx < cy) := by
  obtain ⟨o, ho, rfl⟩ := lt_cmp h
  obtain ⟨cx, cy, h1, h2, rfl⟩ := cmp_units ho hx
  exact ⟨cx, cy, h1, h2, by simp [beq_iff_eq, Int.compare_eq_lt]⟩

theorem conc_units_itv {a : AVal} {w : Val} {c : Int} (h : Conc a w) (hu : w.numUnits = some c) : a.itv.mem c := by
  cases w <;> simp [Val.numUnits] at hu
  · subst hu; exact conc_int_itv h
  · subst hu; exact conc_dec_itv h

theorem conc_num_units {X : Itv} {w : Val} (h : Conc (.num X) w) (hx : X.lo ≠ none ∨ X.hi ≠ none) :
    ∃ a, w.numUnits = some a ∧ X.mem a := by
  cases h with
  | int hm => exact ⟨_, rfl, hm⟩
  | dec p hm => exact ⟨_, rfl, hm⟩
  | flt f b h1 h2 => rcases hx with hx | hx <;> contradiction

/-! ## Intervals of a counted loop -/

namespace Proof.Itv

theorem join_pt0_lo {E : Itv} {l : Int} (h : (E.join (pt 0)).lo = some l) : l ≤ 0 := by
  simp only [join, pt] at h
  cases hl : E.lo <;> simp_all [Option.bind] <;> omega

theorem join_pt0_hi {E : Itv} {u : Int} (h : (E.join (pt 0)).hi = some u) : 0 ≤ u := by
  simp only [join, pt] at h
  cases hu : E.hi <;> simp_all [Option.bind] <;> omega

theorem join_pt0_lo_none {E : Itv} : (E.join (pt 0)).lo = none ↔ E.lo = none := by
  simp only [join, pt]; cases E.lo <;> simp [Option.bind]

theorem join_pt0_hi_none {E : Itv} : (E.join (pt 0)).hi = none ↔ E.hi = none := by
  simp only [join, pt]; cases E.hi <;> simp [Option.bind]

theorem join_pt0_lo_le {E : Itv} {l l0 : Int} (h : E.lo = some l) (h0 : (E.join (pt 0)).lo = some l0) :
    l0 ≤ l := by
  simp only [join, pt, h] at h0; simp [Option.bind] at h0; omega

theorem join_pt0_hi_ge {E : Itv} {u u0 : Int} (h : E.hi = some u) (h0 : (E.join (pt 0)).hi = some u0) :
    u ≤ u0 := by
  simp only [join, pt, h] at h0; simp [Option.bind] at h0; omega

theorem join_pt0_lo_eq {E : Itv} {c : Int} (h : E.lo = some c) : (E.join (pt 0)).lo = some (min c 0) := by
  simp [join, pt, h, Option.bind]

theorem join_pt0_hi_eq {E : Itv} {c : Int} (h : E.hi = some c) : (E.join (pt 0)).hi = some (max c 0) := by
  simp [join, pt, h, Option.bind]

theorem natCast_succ_mul (j : Nat) (m : Int) : ((j + 1 : Nat) : Int) * m = (j : Int) * m + m := by
  rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

/-- One more increment: `init + j * E0`, plus an increment of `E`, lies in `init + (j + 1) * E0`. -/
theorem trip_step_mem {init E : Itv} {j : Nat} {n : Int}
    (h : ((init.add ((E.join (pt 0)).scale j)).add E).mem n) :
    (init.add ((E.join (pt 0)).scale (j + 1))).mem n := by
  obtain ⟨hl, hh⟩ := h
  constructor
  · intro l hl'
    cases hi : init.lo with
    | none => simp [add, hi, Option.bind] at hl'
    | some a =>
      cases he : E.lo with
      | none => simp [add, scale, join_pt0_lo_none.mpr he, hi, Option.bind] at hl'
      | some c =>
        simp [add, scale, join_pt0_lo_eq he, hi, Option.bind] at hl'
        have := hl (a + (j : Int) * min c 0 + c) (by simp [add, scale, join_pt0_lo_eq he, hi, he, Option.bind])
        subst hl'
        rw [Int.add_mul, Int.one_mul]
        have : min c 0 ≤ c := Int.min_le_left c 0
        generalize (j : Int) * min c 0 = P at *
        omega
  · intro u hu'
    cases hi : init.hi with
    | none => simp [add, hi, Option.bind] at hu'
    | some a =>
      cases he : E.hi with
      | none => simp [add, scale, join_pt0_hi_none.mpr he, hi, Option.bind] at hu'
      | some c =>
        simp [add, scale, join_pt0_hi_eq he, hi, Option.bind] at hu'
        have := hh (a + (j : Int) * max c 0 + c) (by simp [add, scale, join_pt0_hi_eq he, hi, he, Option.bind])
        subst hu'
        rw [Int.add_mul, Int.one_mul]
        have : c ≤ max c 0 := Int.le_max_left c 0
        generalize (j : Int) * max c 0 = P at *
        omega

/-- Fewer increments lie within more of them (`E0` holds `0`). -/
theorem trip_mono_mem {init E : Itv} {j J : Nat} {n : Int} (hj : j ≤ J)
    (h : (init.add ((E.join (pt 0)).scale j)).mem n) :
    (init.add ((E.join (pt 0)).scale J)).mem n := by
  obtain ⟨hl, hh⟩ := h
  constructor
  · intro l hl'
    cases hi : init.lo with
    | none => simp [add, hi, Option.bind] at hl'
    | some a =>
      cases he : E.lo with
      | none => simp [add, scale, join_pt0_lo_none.mpr he, hi, Option.bind] at hl'
      | some c =>
        simp [add, scale, join_pt0_lo_eq he, hi, Option.bind] at hl'
        have := hl (a + (j : Int) * min c 0) (by simp [add, scale, join_pt0_lo_eq he, hi, Option.bind])
        subst hl'
        have : (J : Int) * min c 0 ≤ (j : Int) * min c 0 :=
          Int.mul_le_mul_of_nonpos_right (by exact_mod_cast hj) (Int.min_le_right c 0)
        omega
  · intro u hu'
    cases hi : init.hi with
    | none => simp [add, hi, Option.bind] at hu'
    | some a =>
      cases he : E.hi with
      | none => simp [add, scale, join_pt0_hi_none.mpr he, hi, Option.bind] at hu'
      | some c =>
        simp [add, scale, join_pt0_hi_eq he, hi, Option.bind] at hu'
        have := hh (a + (j : Int) * max c 0) (by simp [add, scale, join_pt0_hi_eq he, hi, Option.bind])
        subst hu'
        have : (j : Int) * max c 0 ≤ (J : Int) * max c 0 :=
          Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Int.le_max_right c 0)
        omega

theorem trip_zero_mem {init E : Itv} {n : Int} (h : init.mem n) :
    (init.add ((E.join (pt 0)).scale 0)).mem n := by
  have := add_mem h (b := (E.join (pt 0)).scale 0) (y := 0) ⟨fun l hl => by
      simp only [scale] at hl; cases h0 : (E.join (pt 0)).lo <;> simp_all,
    fun u hu => by simp only [scale] at hu; cases h0 : (E.join (pt 0)).hi <;> simp_all⟩
  simpa using this

theorem trip_lo_none {init E : Itv} {j : Nat} (h : ((init.add ((E.join (pt 0)).scale j)).add E).lo = none) :
    (init.add ((E.join (pt 0)).scale (j + 1))).lo = none := by
  cases hi : init.lo <;> cases he : E.lo <;>
    simp_all [add, scale, join_pt0_lo_eq, join_pt0_lo_none.mpr, Option.bind]

theorem trip_hi_none {init E : Itv} {j : Nat} (h : ((init.add ((E.join (pt 0)).scale j)).add E).hi = none) :
    (init.add ((E.join (pt 0)).scale (j + 1))).hi = none := by
  cases hi : init.hi <;> cases he : E.hi <;>
    simp_all [add, scale, join_pt0_hi_eq, join_pt0_hi_none.mpr, Option.bind]

end Proof.Itv

/-- A value in the direction of counting. -/
def dval (d : Bool) (n : Int) : Int := if d then -n else n

namespace Proof.Itv

theorem natCast_succ_mul' (j : Nat) (m : Int) : ((j + 1 : Nat) : Int) * m = (j : Int) * m + m := by
  rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

theorem tripDir_mem {I : Itv} {d : Bool} {n : Int} (h : I.mem n) : (tripDir d I).mem (dval d n) := by
  cases d
  · simpa [tripDir, dval] using h
  · simpa [tripDir, dval] using neg_mem h

theorem scale_succ_eq (init E : Itv) (j : Nat) : (init.add (E.scale j)).add E = init.add (E.scale (j + 1)) := by
  cases init with | mk il ih => cases E with | mk el eh =>
  cases il <;> cases ih <;> cases el <;> cases eh <;>
    simp only [add, scale, Option.bind, Option.map, natCast_succ_mul', Int.add_assoc, bind, pure, Option.pure_def,
      Option.bind_eq_bind]

theorem scale_in_range {init E : Itv} {u m n : Nat} {x : Int} (hm : m ≤ u) (hn : u ≤ n)
    (h : (init.add (E.scale u)).mem x) : (init.add (E.scaleRange m n)).mem x := by
  obtain ⟨hl, hh⟩ := h
  constructor
  · intro l hl'
    cases hi : init.lo with
    | none => simp [add, hi, Option.bind] at hl'
    | some a =>
      cases he : E.lo with
      | none => simp [add, scaleRange, hi, he, Option.bind] at hl'
      | some c =>
        have h0 := hl (a + (u : Int) * c) (by simp [add, scale, hi, he, Option.bind])
        by_cases hc : 0 ≤ c
        · simp [add, scaleRange, hi, he, hc, Option.bind] at hl'
          subst hl'
          have : (m : Int) * c ≤ u * c := Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hc
          omega
        · simp [add, scaleRange, hi, he, hc, Option.bind] at hl'
          subst hl'
          have : (n : Int) * c ≤ u * c := Int.mul_le_mul_of_nonpos_right (by exact_mod_cast hn) (by omega)
          omega
  · intro l hl'
    cases hi : init.hi with
    | none => simp [add, hi, Option.bind] at hl'
    | some a =>
      cases he : E.hi with
      | none => simp [add, scaleRange, hi, he, Option.bind] at hl'
      | some c =>
        have h0 := hh (a + (u : Int) * c) (by simp [add, scale, hi, he, Option.bind])
        by_cases hc : 0 ≤ c
        · simp [add, scaleRange, hi, he, hc, Option.bind] at hl'
          subst hl'
          have : (u : Int) * c ≤ n * c := Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc
          omega
        · simp [add, scaleRange, hi, he, hc, Option.bind] at hl'
          subst hl'
          have : (u : Int) * c ≤ m * c := Int.mul_le_mul_of_nonpos_right (by exact_mod_cast hm) (by omega)
          omega

theorem scaleRange_lo_none {init E : Itv} {u m n : Nat} (h : (init.add (E.scale u)).lo = none) :
    (init.add (E.scaleRange m n)).lo = none := by
  cases hi : init.lo <;> cases he : E.lo <;> simp_all [add, scale, scaleRange, Option.bind]

theorem scaleRange_hi_none {init E : Itv} {u m n : Nat} (h : (init.add (E.scale u)).hi = none) :
    (init.add (E.scaleRange m n)).hi = none := by
  cases hi : init.hi <;> cases he : E.hi <;> simp_all [add, scale, scaleRange, Option.bind]

theorem zero_mem_gen {init F : Itv} {n : Int} (h : init.mem n) : (init.add (F.scale 0)).mem n := by
  have := add_mem h (b := F.scale 0) (y := 0) ⟨fun l hl => by
      simp only [scale] at hl; cases h0 : F.lo <;> simp_all,
    fun u hu => by simp only [scale] at hu; cases h0 : F.hi <;> simp_all⟩
  simpa using this

theorem add_pt_add (I : Itv) (x y : Int) : (I.add (pt x)).add (pt y) = I.add (pt (x + y)) := by
  cases I with | mk l h => cases l <;> cases h <;> simp [add, pt, Option.bind, Int.add_assoc]

end Proof.Itv

/-- The specified exit bound of a `for` over a collection only widens what the analysis knows. -/
theorem tripWiden_mem {fn : Fn} {pre : List Stmt} {h : Expr} {t : Itv} {n : Int} (hm : t.mem n) :
    (tripWiden fn pre h t).mem n := by
  unfold tripWiden
  split
  · exact Itv.join_mem_left hm
  · exact hm

theorem ctr_bounds {I : Itv} {d : Bool} {k a : Int} {j : Nat} (hm : (I.add (.pt (j * tripStep k d))).mem a) :
    (∀ lo, (tripDir d I).lo = some lo → lo + j * k ≤ dval d a) ∧
    (∀ hi, (tripDir d I).hi = some hi → dval d a ≤ hi + j * k) := by
  obtain ⟨hl, hh⟩ := hm
  cases d
  · refine ⟨fun lo hlo => ?_, fun hi hhi => ?_⟩
    · simp only [tripDir, Bool.false_eq_true, ↓reduceIte] at hlo
      have := hl (lo + j * k) (by simp [Itv.add, Itv.pt, hlo, Option.bind, tripStep])
      simpa [dval] using this
    · simp only [tripDir, Bool.false_eq_true, ↓reduceIte] at hhi
      have := hh (hi + j * k) (by simp [Itv.add, Itv.pt, hhi, Option.bind, tripStep])
      simpa [dval] using this
  · refine ⟨fun lo hlo => ?_, fun hi hhi => ?_⟩
    · simp only [tripDir, ↓reduceIte, Itv.neg] at hlo
      obtain ⟨h0, hh0, rfl⟩ := Option.map_eq_some_iff.mp hlo
      have := hh (h0 + j * -k) (by simp [Itv.add, Itv.pt, hh0, Option.bind, tripStep])
      simp only [dval, ↓reduceIte]
      rw [Int.mul_neg] at this
      omega
    · simp only [tripDir, ↓reduceIte, Itv.neg] at hhi
      obtain ⟨l0, hl0, rfl⟩ := Option.map_eq_some_iff.mp hhi
      have := hl (l0 + j * -k) (by simp [Itv.add, Itv.pt, hl0, Option.bind, tripStep])
      simp only [dval, ↓reduceIte]
      rw [Int.mul_neg] at this
      omega

theorem ctr_step {I : Itv} {d : Bool} {k a : Int} {j : Nat} (hm : (I.add (.pt (j * tripStep k d))).mem a) :
    (I.add (.pt ((j + 1 : Nat) * tripStep k d))).mem (a + tripStep k d) := by
  have := Itv.add_mem hm (Itv.mem_pt (tripStep k d))
  rw [Itv.add_pt_add, ← Itv.natCast_succ_mul'] at this
  exact this


/-- `Conc` of a numeric abstraction, widened. -/
theorem conc_num_mono {I I' : Itv} {w : Val} (h : Conc (.num I) w) (hsub : ∀ n, I.mem n → I'.mem n)
    (hlo : I.lo = none → I'.lo = none) (hhi : I.hi = none → I'.hi = none) : Conc (.num I') w := by
  cases h with
  | int hm => exact .int (hsub _ hm)
  | dec p hm => exact .dec p (hsub _ hm)
  | flt f b h1 h2 => exact .flt f b (hlo h1) (hhi h2)


/-! ## One iteration -/

section iter
variable {cx : Ctx}

theorem block_facts (ho : OracleFits cx) {m : Nat} {l : List Stmt} {s s' : St} (hnd : ND s.env)
    (hfit : EnvFits s.env) (h : (ExceptT.run (execBlock cx m l)).run s = (.ok (), s')) :
    Frame (assignedIn l) s.env s'.env ∧ EnvFits s'.env := by
  refine ⟨?_, ?_⟩
  · have := (frameAt cx m).block (assignedIn l) l (fun _ h => h) s.env s (Frame.refl _ hnd)
    rw [h] at this; exact this
  · have := (fitsAt ho m).block l s hfit
    rw [h] at this; exact this

/-- `x op e`, evaluated: `x`'s value, `e`'s, and the operation on them. -/
theorem opVar_run {n : Nat} {op : Prim} (h1 : op ≠ .and) (h2 : op ≠ .or) {x : String} {e : Expr} {s s' : St}
    {v : Val} (h : (ExceptT.run (evalExpr cx n (.prim op [.var x, e]))).run s = (.ok v, s')) :
    ∃ va δ s1 s2, (∃ b, s.env.lookup x = some b ∧ b.val = some va) ∧ ArgRun cx n s e δ ∧
      (ExceptT.run (evalPrim op [va, δ])).run s1 = (.ok v, s2) := by
  cases n with
  | zero => rw [evalExpr] at h; cases h
  | succ n =>
      rw [evalExpr_prim h1 h2] at h
      obtain ⟨vs, s1, hvs, hp⟩ := bind_ok h
      obtain ⟨va, δ, rfl, ⟨m, _, t1, t2, ht, hx⟩, he⟩ := two_args hvs
      obtain ⟨b, hb, hbv⟩ := eval_var_lookup hx
      refine ⟨va, δ, s1, s', ⟨b, ht ▸ hb, hbv⟩, ?_, hp⟩
      obtain ⟨m', hm', u1, u2, hu, hev⟩ := he
      exact ⟨m', by omega, u1, u2, hu, hev⟩

/-- `h < i`, evaluated. -/
theorem ltVar_run {n : Nat} {h : Expr} {i : String} {b : Bool} {s s' : St}
    (hr : (ExceptT.run (evalExpr cx n (.prim .lt [h, .var i]))).run s = (.ok (.bool b), s')) :
    ∃ vh vi s1 s2, ArgRun cx n s h vh ∧ (∃ bi, s.env.lookup i = some bi ∧ bi.val = some vi) ∧
      (ExceptT.run (evalPrim .lt [vh, vi])).run s1 = (.ok (.bool b), s2) := by
  cases n with
  | zero => rw [evalExpr] at hr; cases hr
  | succ n =>
      rw [evalExpr_prim (by decide) (by decide)] at hr
      obtain ⟨vs, s1, hvs, hp⟩ := bind_ok hr
      obtain ⟨vh, vi, rfl, hh, ⟨m, _, t1, t2, ht, hx⟩⟩ := two_args hvs
      obtain ⟨bi, hb, hbv⟩ := eval_var_lookup hx
      refine ⟨vh, vi, s1, s', ?_, ⟨bi, ht ▸ hb, hbv⟩, hp⟩
      obtain ⟨m', hm', u1, u2, hu, hev⟩ := hh
      exact ⟨m', by omega, u1, u2, hu, hev⟩

/-- `i < h`, evaluated. -/
theorem varLt_run {n : Nat} {h : Expr} {i : String} {b : Bool} {s s' : St}
    (hr : (ExceptT.run (evalExpr cx n (.prim .lt [.var i, h]))).run s = (.ok (.bool b), s')) :
    ∃ vi vh s1 s2, (∃ bi, s.env.lookup i = some bi ∧ bi.val = some vi) ∧ ArgRun cx n s h vh ∧
      (ExceptT.run (evalPrim .lt [vi, vh])).run s1 = (.ok (.bool b), s2) :=
  opVar_run (by decide) (by decide) hr

/-- The step `i ± k`, evaluated. -/
theorem incr_run {n : Nat} {i : String} {k : Int} {down : Bool} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx n (tripIncr i k down))).run s = (.ok v, s')) :
    ∃ a b, s.env.lookup i = some b ∧ b.val = some (.int a) ∧ v = .int (a + tripStep k down) := by
  cases down
  · simp only [tripIncr, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨va, δ, s1, s2, ⟨b, hb, hbv⟩, ⟨m, _, u1, u2, _, hev⟩, hp⟩ := opVar_run (by decide) (by decide) h
    cases m with
    | zero => rw [evalExpr] at hev; cases hev
    | succ m =>
        obtain ⟨rfl, _, _⟩ := evalExpr_val hev
        obtain ⟨a, rfl, rfl⟩ := add_int_k hp
        exact ⟨a, b, hb, hbv, by simp [tripStep]⟩
  · simp only [tripIncr, ↓reduceIte] at h
    obtain ⟨va, δ, s1, s2, ⟨b, hb, hbv⟩, ⟨m, _, u1, u2, _, hev⟩, hp⟩ := opVar_run (by decide) (by decide) h
    cases m with
    | zero => rw [evalExpr] at hev; cases hev
    | succ m =>
        obtain ⟨rfl, _, _⟩ := evalExpr_val hev
        obtain ⟨a, rfl, rfl⟩ := sub_int_k hp
        exact ⟨a, b, hb, hbv, by simp [tripStep, Int.sub_eq_add_neg]⟩

/-- The exit test on an integer counter: the bound's value, compared in the direction of counting. -/
theorem test_run_int {n : Nat} {h : Expr} {i : String} {down b : Bool} {s s' : St} {a : Int} {bi : Binding}
    (hr : (ExceptT.run (evalExpr cx n (tripTest h i down))).run s = (.ok (.bool b), s'))
    (hbi : s.env.lookup i = some bi) (hbv : bi.val = some (.int a)) :
    ∃ c, ArgRun cx n s h (.int c) ∧ (b = true ↔ dval down c < dval down a) := by
  cases down
  · simp only [tripTest, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨vh, vi, s1, s2, hh, ⟨bi', hbi', hbv'⟩, hp⟩ := ltVar_run hr
    rw [hbi] at hbi'; cases hbi'; rw [hbv] at hbv'; cases hbv'
    obtain ⟨c, rfl, hc⟩ := lt_int_right hp
    exact ⟨c, hh, by simpa [dval] using hc⟩
  · simp only [tripTest, ↓reduceIte] at hr
    obtain ⟨vi, vh, s1, s2, ⟨bi', hbi', hbv'⟩, hh, hp⟩ := varLt_run hr
    rw [hbi] at hbi'; cases hbi'; rw [hbv] at hbv'; cases hbv'
    obtain ⟨c, rfl, hc⟩ := lt_int_left hp
    refine ⟨c, hh, ?_⟩
    simp only [dval, ↓reduceIte]
    rw [hc]
    constructor <;> intro <;> omega

/-- The exit test on a numeric counter (an integer or a decimal), when it leaves. -/
theorem test_run_units {n : Nat} {h : Expr} {i : String} {down : Bool} {s s' : St} {a : Int} {bi : Binding}
    {vi : Val} (hr : (ExceptT.run (evalExpr cx n (tripTest h i down))).run s = (.ok (.bool true), s'))
    (hbi : s.env.lookup i = some bi) (hbv : bi.val = some vi) (hu : vi.numUnits = some a) :
    ∃ vh c, ArgRun cx n s h vh ∧ vh.numUnits = some c ∧ dval down c < dval down a := by
  cases down
  · simp only [tripTest, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨vh, vi', s1, s2, hh, ⟨bi', hbi', hbv'⟩, hp⟩ := ltVar_run hr
    rw [hbi] at hbi'; cases hbi'; rw [hbv] at hbv'; cases hbv'
    obtain ⟨c, a', h1, h2, hc⟩ := lt_units hp (.inr (by rw [hu]; rfl))
    rw [hu] at h2; cases h2
    exact ⟨vh, c, hh, h1, by simpa [dval] using hc.mp rfl⟩
  · simp only [tripTest, ↓reduceIte] at hr
    obtain ⟨vi', vh, s1, s2, ⟨bi', hbi', hbv'⟩, hh, hp⟩ := varLt_run hr
    rw [hbi] at hbi'; cases hbi'; rw [hbv] at hbv'; cases hbv'
    obtain ⟨a', c, h1, h2, hc⟩ := lt_units hp (.inl (by rw [hu]; rfl))
    rw [hu] at h1; cases h1
    have := hc.mp rfl
    exact ⟨vh, c, hh, h2, by simp only [dval, ↓reduceIte]; omega⟩

theorem lookup_update_ne' {x y : String} {f : Binding → Binding} {env : List (String × Binding)} (h : y ≠ x) :
    (updateEnv x f env).lookup y = env.lookup y := by
  rw [lookup_updateEnv]; simp [h]

theorem lookup_update_eq' {x : String} {f : Binding → Binding} {env : List (String × Binding)} {b : Binding}
    (h : env.lookup x = some b) : (updateEnv x f env).lookup x = some (f b) := by
  rw [lookup_updateEnv]; simp [h]

theorem names_update {x : String} {f : Binding → Binding} {env : List (String × Binding)} :
    (updateEnv x f env).map Prod.fst = env.map Prod.fst := updateEnv_fst x f env

end iter

/-! ## The relational invariant -/

/-- After `j` completed iterations of a counted loop: the counter lies in its entry range moved
by `j` steps, and each accumulator in its entry range plus `j` increments, both as the head
narrows it (`E ∪ 0`, for every `j` up to the trip count) and exactly (`E`, for the least count of
R-10-INVARIANT-1). -/
def TripInvAt (st0 head0 : AState) (pre : List Stmt) (i : String) (k : Int) (down : Bool) (j : Nat)
    (env : List (String × Binding)) : Prop :=
  (∀ I, st0.get i = .num I → ∀ b w, env.lookup i = some b → b.val = some w →
      Conc (.num (I.add (.pt (j * tripStep k down)))) w) ∧
  (∀ a e g before, (a, e, g, before) ∈ accumulators [] pre → ∀ b w init, env.lookup a = some b →
      b.val = some w → st0.get a = .num init →
      Conc (.num (init.add (((accStep head0 a e g before).join (.pt 0)).scale j))) w ∧
      Conc (.num (init.add ((accStep head0 a e g before).scale j))) w) ∧
  -- each conditional accumulator in its entry range plus `j` increments or zeros (finding #876)
  ∀ a e g before, (a, e, g, before) ∈ condAccs [] pre → ∀ b w init, env.lookup a = some b →
      b.val = some w → st0.get a = .num init →
      Conc (.num (init.add (((accStep head0 a e g before).join (.pt 0)).scale j))) w

section iter2
variable {cx : Ctx}

/-- **The update itself**: from a frame where the accumulator lies in its entry range plus `j`
increments and the statements before the update are forgotten, one more increment. -/
theorem trip_upd (ho : OracleFits cx) {m : Nat} {head0 : AState} {acc : String} {e : Expr} {g : Bool}
    {before : List Stmt} {j : Nat} {init : Itv} {sm sa : St}
    (hupd : (ExceptT.run (execStmt cx m (accUpd acc e g))).run sm = (.ok (), sa))
    (hcovm : Covers (declTops before before (head0.forget (acc :: assignedIn before))) sm.env) (hfitm : EnvFits sm.env)
    (hndm : ND sm.env)
    (hold : ∀ b va, sm.env.lookup acc = some b → b.val = some va →
      Conc (.num (init.add (((accStep head0 acc e g before).join (.pt 0)).scale j))) va ∧
      Conc (.num (init.add ((accStep head0 acc e g before).scale j))) va) :
    ∃ b v, sm.env.lookup acc = some b ∧ sa.env = updateEnv acc (fun b => { b with val := some v }) sm.env ∧
      ND sa.env ∧ EnvFits sa.env ∧
      Conc (.num (init.add (((accStep head0 acc e g before).join (.pt 0)).scale (j + 1)))) v ∧
      Conc (.num (init.add ((accStep head0 acc e g before).scale (j + 1)))) v := by
  obtain ⟨n3, b4, t4, v4, v5, s5, _, hb4, _, hev4, he4, hcf4, hsa⟩ := assign_run hupd
  have hop1 : accOp g ≠ .and := by cases g <;> decide
  have hop2 : accOp g ≠ .or := by cases g <;> decide
  obtain ⟨va, δ, x1, x2, ⟨b6, hb6, hb6v⟩, ⟨me, _, y1, y2, hy1, heve⟩, hp⟩ := opVar_run hop1 hop2 hev4
  obtain ⟨hva1, hva2⟩ := hold b6 va hb6 hb6v
  have hδ := peval_sound cx _ (runFits ho) me e y1 δ y2 (hy1 ▸ hcovm) (hy1 ▸ hfitm) heve
  -- the update, in either direction: the increment is `e`, or `-e`
  have hsum : ∀ X, Conc (.num X) va → Conc (.num (X.add (accStep head0 acc e g before))) v4 := by
    intro X hX
    cases g
    · exact add_sound hX hδ hp
    · exact sub_sound hX hδ hp
  have hv5a := conform_num (hsum _ hva1) hcf4
  have hv5b := conform_num (hsum _ hva2) hcf4
  rw [Itv.scale_succ_eq] at hv5b
  refine ⟨b6, v5, hb6, hsa, by unfold ND; rw [hsa, names_update]; exact hndm, ?_,
    conc_num_mono hv5a (fun n hn => Itv.trip_step_mem hn) (fun h0 => Itv.trip_lo_none h0)
      (fun h0 => Itv.trip_hi_none h0), hv5b⟩
  have := (fitsAt ho m).stmt (accUpd acc e g) sm hfitm; rw [hupd] at this; exact this

/-- A binding pushed in front keeps a frame relation (no name declared twice). -/
theorem frame_push {A : List String} {e env : List (String × Binding)} {x : String} {b : Binding}
    (h : Frame A e env) (hx : env.lookup x = none) : Frame A e ((x, b) :: env) := by
  obtain ⟨⟨pre, rest, h1, h2⟩, hn⟩ := h
  refine ⟨⟨(x, b) :: pre, rest, by simp [h1], h2⟩, ?_⟩
  unfold ND at *
  refine List.nodup_cons.mpr ⟨fun hm => ?_, hn⟩
  obtain ⟨⟨y, b'⟩, hb, rfl⟩ := List.mem_map.mp hm
  have := List.lookup_isSome_of_mem' hb
  rw [hx] at this; cases this

/-- A block keeps a frame relation it starts in. -/
theorem frame_block {m : Nat} {A : List String} {l : List Stmt} {e : List (String × Binding)} {s s' : St}
    (hA : ∀ x ∈ assignedIn l, x ∈ A) (hfr : Frame A e s.env)
    (h : (ExceptT.run (execBlock cx m l)).run s = (.ok (), s')) : Frame A e s'.env := by
  have := (frameAt cx m).block A l hA e s hfr
  rw [h] at this; exact this

/-- **A declaration keeps its type** (finding #876): after a block that ends normally, a name it
declares at its top level and never assigns is bound, if live, to a value of the declared type. -/
theorem decl_keep : ∀ (l : List Stmt) (m : Nat) (s s' : St) {x : String} {t : Ty} {ex : Expr},
    (ExceptT.run (execBlock cx m l)).run s = (.ok (), s') → ND s.env →
    Stmt.decl x t ex ∈ l → x ∉ assignedIn l → t.hasPosition = false →
    x ∈ s'.env.map Prod.fst ∧ ∀ b v, s'.env.lookup x = some b → b.val = some v → HasTy t v
  | [], _, _, _, _, _, _, _, _, hm, _, _ => by cases hm
  | st :: rest, m, s, s', x, t, ex, h, hnd, hm, hx, hp => by
      obtain ⟨m', s1, h1, h2⟩ := execBlock_cons_ok h
      have hfr1 : Frame (assignedIn [st]) s.env s1.env := by
        have := (frameAt cx m').stmt (assignedIn [st]) st (fun _ h => h) s.env s (Frame.refl _ hnd)
        rw [h1] at this; exact this
      have hxr : x ∉ assignedIn rest := fun h => hx (by rw [assignedIn_cons]; exact List.mem_append_right _ h)
      rcases List.mem_cons.mp hm with he | hm'
      · subst he
        obtain ⟨v0, v, hok, hs1⟩ := decl_run h1
        have hfr2 : Frame (assignedIn rest) s1.env s'.env := frame_block (fun _ h => h) (Frame.refl _ hfr1.2) h2
        have hx1 : x ∈ s1.env.map Prod.fst := by rw [hs1]; exact List.mem_cons_self ..
        refine ⟨frame_names_sub hfr2 x hx1, fun b w hb hw => ?_⟩
        obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfr2 hxr hx1 hb hw
        rw [hs1] at hb0
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hb0
        subst hb0
        simp only [Option.some.injEq] at hb0v
        subst hb0v
        exact hok.1 hp
      · exact decl_keep rest m' s1 s' h2 hfr1.2 hm' hxr hp

/-- A binding pushed in front of the analysis's state, admitting the frame's value of its name. -/
theorem covers_cons {X : AState} {env : List (String × Binding)} {x : String} {t : Ty} {a : AVal}
    (hc : Covers X env) (hx : ∀ b v, env.lookup x = some b → b.val = some v → Conc a v) :
    Covers ((x, t, a) :: X) env := by
  intro y b v hb hv
  by_cases hy : y = x
  · subst hy
    simp only [AState.get, List.lookup, beq_self_eq_true]
    exact hx b v hb hv
  · have h1 : (y == x) = false := by simpa using hy
    have h2 := hc y b v hb hv
    simp only [AState.get, List.lookup, h1] at h2 ⊢
    exact h2

/-- **What the statements before an update declare** covers the frame where it runs, when each
such declaration's name is bound there to a value of its type (`decl_keep`). -/
theorem declTops_covers {all : List Stmt} {env : List (String × Binding)}
    (hty : ∀ x t ex, Stmt.decl x t ex ∈ all → x ∉ assignedIn all → t.hasPosition = false →
      ∀ b v, env.lookup x = some b → b.val = some v → HasTy t v) (hfit : EnvFits env) :
    ∀ (ss : List Stmt) (X : AState), (∀ s ∈ ss, s ∈ all) → Covers X env → Covers (declTops all ss X) env
  | [], _, _, hc => hc
  | s :: ss, X, hs, hc => by
      have hs' : ∀ s' ∈ ss, s' ∈ all := fun s' h => hs s' (List.mem_cons_of_mem _ h)
      cases s
      case decl x t ex =>
        simp only [declTops]
        refine declTops_covers hty hfit ss _ hs' ?_
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          have hxa : x ∉ assignedIn all := fun h => by rw [List.contains_iff_mem.mpr h] at hcond; cases hcond.1
          exact covers_cons hc fun b v hb hv => topOf_conc_any
            (hty x t ex (hs _ (List.mem_cons_self ..)) hxa hcond.2 b v hb hv) (hfit _ (List.lookup_mem' hb) v hv)
        · exact hc
      all_goals (simp only [declTops]; exact declTops_covers hty hfit ss X hs' hc)

/-- **The updates of one iteration**: after `pre` ran from a frame satisfying the invariant at
`j`, each accumulator lies in its entry range plus `j + 1` increments. -/
theorem trip_acc_step (ho : OracleFits cx) {m : Nat} {st0 head0 : AState} {pre : List Stmt}
    {i : String} {k : Int} {down : Bool} {j : Nat} {s2 sp : St}
    (hpre : (ExceptT.run (execBlock cx m pre)).run s2 = (.ok (), sp))
    (hcov : Covers head0 s2.env) (hfit : EnvFits s2.env) (hnd : ND s2.env)
    (hnames : ∀ x, (head0.lookup x).isSome → x ∈ s2.env.map Prod.fst)
    (hst_names : ∀ x, (st0.lookup x).isSome → x ∈ s2.env.map Prod.fst)
    (hinv : TripInvAt st0 head0 pre i k down j s2.env) :
    ∀ a e g before, (a, e, g, before) ∈ accumulators [] pre → ∀ b w init, sp.env.lookup a = some b →
      b.val = some w → st0.get a = .num init →
      Conc (.num (init.add (((accStep head0 a e g before).join (.pt 0)).scale (j + 1)))) w ∧
      Conc (.num (init.add ((accStep head0 a e g before).scale (j + 1)))) w := by
  intro acc e g before hm b w init hb hw hinit
  have hacc_in : acc ∈ s2.env.map Prod.fst := hst_names acc (by
    cases hl : st0.lookup acc with
    | none => simp [AState.get, hl] at hinit
    | some _ => rfl)
  have notin : ∀ {l : List Stmt}, (assignedIn l).contains acc = false → acc ∉ assignedIn l :=
    fun hc h => by rw [List.contains_iff_mem.mpr h] at hc; cases hc
  rcases accumulators_mem [] pre hm with ⟨mid, after, hbm, hpre_eq, hbA, haA⟩ |
    ⟨mid, after, scr, p, x, arm, amid, aafter, hbm, hpre_eq, harm, hbA, haA, hamA, haaA, hax⟩
  · -- an update at the top of the body
    simp only [List.nil_append] at hbm
    subst before
    rw [hpre_eq] at hpre
    obtain ⟨m4, sm, hmid, hsrest⟩ := execBlock_append_ok mid _ m s2 sp hpre
    obtain ⟨m5, sa, hupd, hafter⟩ := execBlock_cons_ok hsrest
    obtain ⟨hfrm, hfitm⟩ := block_facts ho hnd hfit hmid
    have hcovm : Covers (declTops mid mid (head0.forget (acc :: assignedIn mid))) sm.env :=
      declTops_covers (fun _ _ _ hd hxa hp => (decl_keep mid m s2 sm hmid hnd hd hxa hp).2) hfitm mid _
        (fun _ h => h) (covers_forget hcov hfrm (fun x h => List.mem_cons_of_mem _ h) hnames)
    obtain ⟨b6, v, hb6, hsa, hnda, hfitsa, hv1, hv2⟩ := trip_upd ho hupd hcovm hfitm hfrm.2 fun b' va hb' hv' => by
      obtain ⟨b7, hb7, hb7v⟩ := frame_keep hfrm (notin hbA) hacc_in hb' hv'
      exact hinv.2.1 acc e g mid hm b7 va init hb7 hb7v hinit
    obtain ⟨hfra, _⟩ := block_facts ho hnda hfitsa hafter
    have hacc_sa : acc ∈ sa.env.map Prod.fst := by
      rw [hsa, names_update]; exact mem_names_of_lookup hb6
    obtain ⟨b8, hb8, hb8v⟩ := frame_keep hfra (notin haA) hacc_sa hb hw
    rw [hsa, lookup_update_eq' hb6] at hb8
    cases hb8
    simp only [Option.some.injEq] at hb8v
    subst hb8v
    exact ⟨hv1, hv2⟩
  · -- an update at the top of a `for` element arm
    simp only [List.nil_append] at hbm hbA
    subst before
    subst harm
    rw [hpre_eq] at hpre
    obtain ⟨m4, sb, hmid, hsrest⟩ := execBlock_append_ok mid _ m s2 sp hpre
    obtain ⟨m5, sc, hcase, hafter⟩ := execBlock_cons_ok hsrest
    obtain ⟨hfrb, hfitb⟩ := block_facts ho hnd hfit hmid
    obtain ⟨n, sd, se, hx, ⟨pv, hpv, hsd⟩, harmr, hsc⟩ := case_some_run ho hfitb hcase
    obtain ⟨m6, sm, hamid, hrest2⟩ := execBlock_append_ok amid _ n sd se harmr
    obtain ⟨m7, sa, hupd, haft⟩ := execBlock_cons_ok hrest2
    -- from the head: the statements before the `case`, the element's binder, those before the update
    have hfrd : Frame (assignedIn (mid ++ amid)) s2.env sd.env := by
      rw [hsd]
      exact frame_push (Frame.mono (fun y h => by rw [assignedIn_append]; exact List.mem_append_left _ h) hfrb) hx
    have hfrm : Frame (assignedIn (mid ++ amid)) s2.env sm.env :=
      frame_block (fun y h => by rw [assignedIn_append]; exact List.mem_append_right _ h) hfrd hamid
    have hfitd : EnvFits sd.env := by rw [hsd]; exact EnvFits.cons (fun w hw => by cases hw; exact hpv) hfitb
    have hfitm : EnvFits sm.env := by have := (fitsAt ho n).block amid sd hfitd; rw [hamid] at this; exact this
    have hbA' : acc ∉ assignedIn (mid ++ amid) := by
      rw [assignedIn_append]; exact fun h => (List.mem_append.mp h).elim (notin hbA) (notin hamA)
    -- what `mid` and `amid` declare keeps its type where the update runs
    have hndd : ND sd.env := hfrd.2
    have htyd : ∀ x t ex, Stmt.decl x t ex ∈ mid ++ amid → x ∉ assignedIn (mid ++ amid) → t.hasPosition = false →
        ∀ b v, sm.env.lookup x = some b → b.val = some v → HasTy t v := by
      intro y t ex hd hya hp b v hb hv
      have hya1 : y ∉ assignedIn mid := fun h => hya (by rw [assignedIn_append]; exact List.mem_append_left _ h)
      have hya2 : y ∉ assignedIn amid := fun h => hya (by rw [assignedIn_append]; exact List.mem_append_right _ h)
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨hyin, hty1⟩ := decl_keep mid m s2 sb hmid hnd hd hya1 hp
        have hfra : Frame (assignedIn amid) sd.env sm.env := frame_block (fun _ h => h) (Frame.refl _ hndd) hamid
        have hyd : y ∈ sd.env.map Prod.fst := by rw [hsd]; exact List.mem_cons_of_mem _ hyin
        obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfra hya2 hyd hb hv
        have hyx : y ≠ x := fun he => by
          have := isSome_iff_mem.mpr hyin
          rw [he, hx] at this; cases this
        have h1 : (y == x) = false := by simpa using hyx
        rw [hsd] at hb0
        simp only [List.lookup, h1] at hb0
        exact hty1 b0 v hb0 hb0v
      · exact (decl_keep amid n sd sm hamid hndd hd hya2 hp).2 b v hb hv
    have hcovm : Covers (declTops (mid ++ amid) (mid ++ amid) (head0.forget (acc :: assignedIn (mid ++ amid)))) sm.env :=
      declTops_covers htyd hfitm (mid ++ amid) _ (fun _ h => h)
        (covers_forget hcov hfrm (fun x h => List.mem_cons_of_mem _ h) hnames)
    obtain ⟨b6, v, hb6, hsa, hnda, hfitsa, hv1, hv2⟩ := trip_upd ho hupd hcovm hfitm hfrm.2 fun b' va hb' hv' => by
      obtain ⟨b7, hb7, hb7v⟩ := frame_keep hfrm hbA' hacc_in hb' hv'
      exact hinv.2.1 acc e g (mid ++ amid) hm b7 va init hb7 hb7v hinit
    -- after the update: the rest of the arm, the arm's scope, the statements after the `case`
    obtain ⟨hfra, _⟩ := block_facts ho hnda hfitsa haft
    have hacc_sa : acc ∈ sa.env.map Prod.fst := by
      rw [hsa, names_update]; exact mem_names_of_lookup hb6
    have hfrc := (frameAt cx m5).stmt (assignedIn [elemCase scr p x (amid ++ accUpd acc e g :: aafter)])
      (elemCase scr p x (amid ++ accUpd acc e g :: aafter)) (fun _ h => h) sb.env sb (Frame.refl _ hfrb.2)
    rw [hcase] at hfrc
    have hfitc : EnvFits sc.env := by
      have := (fitsAt ho m5).stmt (elemCase scr p x (amid ++ accUpd acc e g :: aafter)) sb hfitb
      rw [hcase] at this; exact this
    obtain ⟨hfrp, _⟩ := block_facts ho hfrc.2 hfitc hafter
    have hacc_b : acc ∈ sb.env.map Prod.fst := frame_names_sub hfrb acc hacc_in
    have hacc_c : acc ∈ sc.env.map Prod.fst := frame_names_sub hfrc acc hacc_b
    obtain ⟨b1, hb1, hb1v⟩ := frame_keep hfrp (notin haA) hacc_c hb hw
    -- the arm's scope: `sc` is `se` with the binder and the arm's declarations dropped
    have hfrse : Frame (assignedIn (amid ++ accUpd acc e g :: aafter)) sb.env se.env := by
      have h0 : Frame (assignedIn (amid ++ accUpd acc e g :: aafter)) sb.env sd.env := by
        rw [hsd]; exact frame_push (Frame.refl _ hfrb.2) hx
      exact frame_block (fun _ h => h) h0 harmr
    rw [hsc, kept_lookup hfrse hacc_b] at hb1
    obtain ⟨b8, hb8, hb8v⟩ := frame_keep hfra (notin haaA) hacc_sa hb1 hb1v
    rw [hsa, lookup_update_eq' hb6] at hb8
    cases hb8
    simp only [Option.some.injEq] at hb8v
    subst hb8v
    exact ⟨hv1, hv2⟩

theorem add_lo_eq_none' {a b : Itv} : (a.add b).lo = none ↔ a.lo = none ∨ b.lo = none := by
  simp only [Itv.add]; cases a.lo <;> cases b.lo <;> simp [Option.bind]

theorem add_hi_eq_none' {a b : Itv} : (a.add b).hi = none ↔ a.hi = none ∨ b.hi = none := by
  simp only [Itv.add]; cases a.hi <;> cases b.hi <;> simp [Option.bind]

/-- The update itself, knowing only the head's range `init + j * (E ∪ 0)` of the accumulator:
one more increment stays in `init + (j + 1) * (E ∪ 0)`. -/
theorem trip_updJ (ho : OracleFits cx) {m : Nat} {head0 : AState} {acc : String} {e : Expr} {g : Bool}
    {before : List Stmt} {j : Nat} {init : Itv} {sm sa : St}
    (hupd : (ExceptT.run (execStmt cx m (accUpd acc e g))).run sm = (.ok (), sa))
    (hcovm : Covers (declTops before before (head0.forget (acc :: assignedIn before))) sm.env) (hfitm : EnvFits sm.env)
    (hndm : ND sm.env)
    (hold : ∀ b va, sm.env.lookup acc = some b → b.val = some va →
      Conc (.num (init.add (((accStep head0 acc e g before).join (.pt 0)).scale j))) va) :
    ∃ b v, sm.env.lookup acc = some b ∧ sa.env = updateEnv acc (fun b => { b with val := some v }) sm.env ∧
      ND sa.env ∧ EnvFits sa.env ∧
      Conc (.num (init.add (((accStep head0 acc e g before).join (.pt 0)).scale (j + 1)))) v := by
  obtain ⟨n3, b4, t4, v4, v5, s5, _, hb4, _, hev4, he4, hcf4, hsa⟩ := assign_run hupd
  have hop1 : accOp g ≠ .and := by cases g <;> decide
  have hop2 : accOp g ≠ .or := by cases g <;> decide
  obtain ⟨va, δ, x1, x2, ⟨b6, hb6, hb6v⟩, ⟨me, _, y1, y2, hy1, heve⟩, hp⟩ := opVar_run hop1 hop2 hev4
  have hva1 := hold b6 va hb6 hb6v
  have hδ := peval_sound cx _ (runFits ho) me e y1 δ y2 (hy1 ▸ hcovm) (hy1 ▸ hfitm) heve
  have hsum : ∀ X, Conc (.num X) va → Conc (.num (X.add (accStep head0 acc e g before))) v4 := by
    intro X hX
    cases g
    · exact add_sound hX hδ hp
    · exact sub_sound hX hδ hp
  have hv5a := conform_num (hsum _ hva1) hcf4
  refine ⟨b6, v5, hb6, hsa, by unfold ND; rw [hsa, names_update]; exact hndm, ?_,
    conc_num_mono hv5a (fun n hn => Itv.trip_step_mem hn) (fun h0 => Itv.trip_lo_none h0)
      (fun h0 => Itv.trip_hi_none h0)⟩
  have := (fitsAt ho m).stmt (accUpd acc e g) sm hfitm; rw [hupd] at this; exact this

/-- A frame value in `init + j * (E ∪ 0)` lies in `init + (j + 1) * (E ∪ 0)`. -/
theorem trip_mono_succ {init E : Itv} {j : Nat} {w : Val}
    (h : Conc (.num (init.add ((E.join (.pt 0)).scale j))) w) :
    Conc (.num (init.add ((E.join (.pt 0)).scale (j + 1)))) w :=
  conc_num_mono h (fun n hn => Itv.trip_mono_mem (Nat.le_succ j) hn)
    (fun h => by
      rcases add_lo_eq_none'.mp h with h | h
      · exact add_lo_eq_none'.mpr (.inl h)
      · exact add_lo_eq_none'.mpr (.inr (by simp [Itv.scale] at h ⊢; exact h)))
    (fun h => by
      rcases add_hi_eq_none'.mp h with h | h
      · exact add_hi_eq_none'.mpr (.inl h)
      · exact add_hi_eq_none'.mpr (.inr (by simp [Itv.scale] at h ⊢; exact h)))

/-- The frame a block of a two-way statement runs in (`twoWay_run`): the statement's own, or it
with the arm's binder pushed, a name it does not bind, bound to a fitting value. -/
def ArmEntry (env env1 : List (String × Binding)) : Prop :=
  env1 = env ∨ ∃ x pv, Fits pv ∧ env.lookup x = none ∧ env1 = (x, ⟨none, some pv⟩) :: env

theorem ArmEntry.frame {A : List String} {e env env1 : List (String × Binding)} (hE : ArmEntry env env1)
    (h : Frame A e env) : Frame A e env1 := by
  rcases hE with rfl | ⟨x, pv, _, hx, rfl⟩
  · exact h
  · exact frame_push h hx

theorem ArmEntry.fits {env env1 : List (String × Binding)} (hE : ArmEntry env env1) (h : EnvFits env) :
    EnvFits env1 := by
  rcases hE with rfl | ⟨x, pv, hpv, _, rfl⟩
  · exact h
  · exact EnvFits.cons (fun w hw => by cases hw; exact hpv) h

theorem ArmEntry.names {env env1 : List (String × Binding)} (hE : ArmEntry env env1) {y : String}
    (hy : y ∈ env.map Prod.fst) : y ∈ env1.map Prod.fst := by
  rcases hE with rfl | ⟨x, pv, _, hx, rfl⟩
  · exact hy
  · exact List.mem_cons_of_mem _ hy

theorem ArmEntry.lookup {env env1 : List (String × Binding)} (hE : ArmEntry env env1) {y : String}
    (hy : y ∈ env.map Prod.fst) : env1.lookup y = env.lookup y := by
  rcases hE with rfl | ⟨x, pv, _, hx, rfl⟩
  · rfl
  · have hyx : y ≠ x := fun he => by
      have := isSome_iff_mem.mpr hy
      rw [he, hx] at this; cases this
    have h1 : (y == x) = false := by simpa using hyx
    simp only [List.lookup, h1]

/-- An optional `case` (`[some x => t, none => f]` or `[none => f, some x => t]`) that completes ran
`t` with `x` bound, or `f`; its scope then drops what the arm declared. -/
theorem optCase_run {cx : Ctx} (ho : OracleFits cx) {m : Nat} {scr : Expr} {x : String}
    {arms : List (Pat × List Stmt)} {t f : List Stmt} {s s' : St} (hfit : EnvFits s.env)
    (harms : arms = [(.some x, t), (.none, f)] ∨ arms = [(.none, f), (.some x, t)])
    (h : (ExceptT.run (execStmt cx m (.case scr arms))).run s = (.ok (), s')) :
    ∃ n s1 se, ArmEntry s.env s1.env ∧ ((ExceptT.run (execBlock cx n t)).run s1 = (.ok (), se) ∨
      (ExceptT.run (execBlock cx n f)).run s1 = (.ok (), se)) ∧ s'.env = kept s.env se.env := by
  cases m with
  | zero => rw [execStmt] at h; cases h
  | succ n =>
    rw [execStmt] at h
    obtain ⟨v, s1, hev, h2⟩ := bind_ok h
    have e1 : s1.env = s.env := by have := (eval_env cx n).1 scr s; rw [hev] at this; exact this
    have hfv : Fits v := runFits ho n scr s v s1 hfit hev
    rcases harms with rfl | rfl <;>
    cases v with
    | none =>
        simp only [List.findSome?, matchPat, Option.map] at h2
        rw [withScope_run] at h2
        generalize hq : (ExceptT.run (execBlock cx n f)).run s1 = q at h2
        obtain ⟨r, s3⟩ := q
        cases h2
        exact ⟨n, s1, s3, .inl e1, .inr hq, by rw [e1]⟩
    | some pv =>
        simp only [List.findSome?, matchPat, Option.map] at h2
        rw [withScope_run] at h2
        generalize hq : (ExceptT.run (do declare x none pv; execBlock cx n t : M Unit)).run s1 = q at h2
        obtain ⟨r, s3⟩ := q
        cases h2
        obtain ⟨u, sd, hd, hb⟩ := bind_ok hq
        obtain ⟨hx, hsd⟩ := declare_run hd
        exact ⟨n, sd, s3, .inr ⟨x, pv, by cases hfv; assumption, e1 ▸ hx, by rw [hsd, e1]⟩, .inl hb, by rw [e1]⟩
    | _ =>
        simp [List.findSome?, matchPat, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run,
          ExceptT.mk, pure, StateT.pure] at h2 <;> cases h2

/-- A two-way statement that completes ran one of its blocks, from its own frame or that frame
with the arm's binder pushed (`ArmEntry`); its scope then drops what the block declared. -/
theorem twoWay_run {cx : Ctx} (ho : OracleFits cx) {m : Nat} {cs : Stmt} {br other : List Stmt}
    {s s' : St} (htw : TwoWay cs br other) (hfit : EnvFits s.env)
    (h : (ExceptT.run (execStmt cx m cs)).run s = (.ok (), s')) :
    ∃ n s1 se, ArmEntry s.env s1.env ∧ ((ExceptT.run (execBlock cx n br)).run s1 = (.ok (), se) ∨
      (ExceptT.run (execBlock cx n other)).run s1 = (.ok (), se)) ∧ s'.env = kept s.env se.env := by
  cases htw with
  | condT c t f =>
    obtain ⟨n, s1, se, e1, hb, hsy⟩ := cond_run h
    exact ⟨n, s1, se, .inl e1, hb, hsy⟩
  | condF c t f =>
    obtain ⟨n, s1, se, e1, hb, hsy⟩ := cond_run h
    exact ⟨n, s1, se, .inl e1, hb.symm, hsy⟩
  | someT scr x t f => exact optCase_run ho hfit (.inl rfl) h
  | someF scr x t f =>
    obtain ⟨n, s1, se, hE, hb, hsy⟩ := optCase_run ho hfit (.inl rfl) h
    exact ⟨n, s1, se, hE, hb.symm, hsy⟩
  | noneT scr x t f =>
    obtain ⟨n, s1, se, hE, hb, hsy⟩ := optCase_run ho hfit (.inr rfl) h
    exact ⟨n, s1, se, hE, hb.symm, hsy⟩
  | noneF scr x t f => exact optCase_run ho hfit (.inr rfl) h

/-- **A conditional update** (finding #876): a two-way statement (an `if`, or an optional `case`,
finding #2249) one block of which updates the accumulator and the other leaves it alone, run from a
frame related to the loop head by the statements `P` before it (their declarations keeping their
types), takes the accumulator from `init + j * (E ∪ 0)` to `init + (j + 1) * (E ∪ 0)`: the update
adds an increment, the other block nothing. -/
theorem cond_step (ho : OracleFits cx) {m : Nat} {head0 : AState} {acc : String} {e : Expr} {g : Bool}
    {P tmid : List Stmt} {cs : Stmt} {j : Nat} {init : Itv} {s2 sx sy : St}
    (hcu : CondUpd acc e g cs tmid)
    (hrun : (ExceptT.run (execStmt cx m cs)).run sx = (.ok (), sy))
    (hcov : Covers head0 s2.env) (hnames : ∀ x, (head0.lookup x).isSome → x ∈ s2.env.map Prod.fst)
    (hfr : Frame (assignedIn P) s2.env sx.env) (hfit : EnvFits sx.env)
    (hacc : acc ∈ sx.env.map Prod.fst)
    (hty : ∀ x t ex, Stmt.decl x t ex ∈ P → x ∉ assignedIn (P ++ tmid) → t.hasPosition = false →
      x ∈ sx.env.map Prod.fst ∧ ∀ b v, sx.env.lookup x = some b → b.val = some v → HasTy t v)
    (hold : ∀ b w, sx.env.lookup acc = some b → b.val = some w →
      Conc (.num (init.add (((accStep head0 acc e g (P ++ tmid)).join (.pt 0)).scale j))) w) :
    ∀ b w, sy.env.lookup acc = some b → b.val = some w →
      Conc (.num (init.add (((accStep head0 acc e g (P ++ tmid)).join (.pt 0)).scale (j + 1)))) w := by
  induction hcu generalizing P m sx sy with
  | top cs0 br other tmid tafter htw hbr hoA htm hta =>
    subst hbr
    obtain ⟨n, s1, se, hE, hb, hsy⟩ := twoWay_run ho htw hfit hrun
    have notin : ∀ {l : List Stmt}, (assignedIn l).contains acc = false → acc ∉ assignedIn l :=
      fun hc h => by rw [List.contains_iff_mem.mpr h] at hc; cases hc
    have hfr1 : Frame (assignedIn P) s2.env s1.env := hE.frame hfr
    have hfit1 : EnvFits s1.env := hE.fits hfit
    have hacc1 : acc ∈ s1.env.map Prod.fst := hE.names hacc
    -- a block's frame, from the statement's
    have hfrA : ∀ l, (ExceptT.run (execBlock cx n l)).run s1 = (.ok (), se) → Frame (assignedIn l) sx.env se.env :=
      fun l hrl => frame_block (fun _ h => h) (hE.frame (Frame.refl _ hfr.2)) hrl
    intro b w hb' hw
    rw [hsy] at hb'
    -- the block that leaves the accumulator alone
    have hN : ∀ l, (assignedIn l).contains acc = false → (ExceptT.run (execBlock cx n l)).run s1 = (.ok (), se) →
        Conc (.num (init.add (((accStep head0 acc e g (P ++ tmid)).join (.pt 0)).scale (j + 1)))) w := by
      intro l hl hrl
      have hfrl := hfrA l hrl
      rw [kept_lookup hfrl hacc] at hb'
      obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfrl (notin hl) hacc hb' hw
      exact trip_mono_succ (hold b0 w hb0 hb0v)
    -- the block with the update
    have hU : (ExceptT.run (execBlock cx n (tmid ++ accUpd acc e g :: tafter))).run s1 = (.ok (), se) →
        Conc (.num (init.add (((accStep head0 acc e g (P ++ tmid)).join (.pt 0)).scale (j + 1)))) w := by
      intro hrl
      have hfrl := hfrA _ hrl
      rw [kept_lookup hfrl hacc] at hb'
      obtain ⟨m6, sm, hamid, hrest2⟩ := execBlock_append_ok tmid _ n s1 se hrl
      obtain ⟨m7, sa, hupd, haft⟩ := execBlock_cons_ok hrest2
      have hfrm : Frame (assignedIn (P ++ tmid)) s2.env sm.env :=
        frame_block (fun y h => by rw [assignedIn_append]; exact List.mem_append_right _ h)
          (Frame.mono (fun y h => by rw [assignedIn_append]; exact List.mem_append_left _ h) hfr1) hamid
      have hfitm : EnvFits sm.env := by have := (fitsAt ho n).block tmid s1 hfit1; rw [hamid] at this; exact this
      have hfrt : Frame (assignedIn tmid) s1.env sm.env := frame_block (fun _ h => h) (Frame.refl _ hfr1.2) hamid
      have htyd : ∀ x t ex, Stmt.decl x t ex ∈ P ++ tmid → x ∉ assignedIn (P ++ tmid) → t.hasPosition = false →
          ∀ b v, sm.env.lookup x = some b → b.val = some v → HasTy t v := by
        intro y ty ex hd hya hp b v hb hv
        have hya2 : y ∉ assignedIn tmid := fun h => hya (by rw [assignedIn_append]; exact List.mem_append_right _ h)
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨hyin, hty1⟩ := hty y ty ex hd hya hp
          obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfrt hya2 (hE.names hyin) hb hv
          exact hty1 b0 v (by rw [← hE.lookup hyin]; exact hb0) hb0v
        · exact (decl_keep tmid n s1 sm hamid hfr1.2 hd hya2 hp).2 b v hb hv
      have hcovm : Covers (declTops (P ++ tmid) (P ++ tmid) (head0.forget (acc :: assignedIn (P ++ tmid)))) sm.env :=
        declTops_covers htyd hfitm (P ++ tmid) _ (fun _ h => h)
          (covers_forget hcov hfrm (fun x h => List.mem_cons_of_mem _ h) hnames)
      obtain ⟨b6, v, hb6, hsa, hnda, hfitsa, hv1⟩ := trip_updJ ho hupd hcovm hfitm hfrm.2 fun b' va hb' hv' => by
        obtain ⟨b7, hb7, hb7v⟩ := frame_keep hfrt (notin htm) hacc1 hb' hv'
        exact hold b7 va (by rw [← hE.lookup hacc]; exact hb7) hb7v
      obtain ⟨hfra, _⟩ := block_facts ho hnda hfitsa haft
      have hacc_sa : acc ∈ sa.env.map Prod.fst := by
        rw [hsa, names_update]; exact mem_names_of_lookup hb6
      obtain ⟨b8, hb8, hb8v⟩ := frame_keep hfra (notin hta) hacc_sa hb' hw
      rw [hsa, lookup_update_eq' hb6] at hb8
      cases hb8
      simp only [Option.some.injEq] at hb8v
      subst hb8v
      exact hv1
    rcases hb with hb | hb
    · exact hU hb
    · exact hN other hoA hb
  | nest cs0 br other tmid cs' tmid' tafter hcu' htw hbr hoA htm hta ih =>
    subst hbr
    obtain ⟨n, s1, se, hE, hb, hsy⟩ := twoWay_run ho htw hfit hrun
    have notin : ∀ {l : List Stmt}, (assignedIn l).contains acc = false → acc ∉ assignedIn l :=
      fun hc h => by rw [List.contains_iff_mem.mpr h] at hc; cases hc
    have hfr1 : Frame (assignedIn P) s2.env s1.env := hE.frame hfr
    have hfit1 : EnvFits s1.env := hE.fits hfit
    have hacc1 : acc ∈ s1.env.map Prod.fst := hE.names hacc
    have hfrA : ∀ l, (ExceptT.run (execBlock cx n l)).run s1 = (.ok (), se) → Frame (assignedIn l) sx.env se.env :=
      fun l hrl => frame_block (fun _ h => h) (hE.frame (Frame.refl _ hfr.2)) hrl
    intro b w hb' hw
    rw [hsy] at hb'
    -- the block that leaves the accumulator alone
    have hN : ∀ l, (assignedIn l).contains acc = false → (ExceptT.run (execBlock cx n l)).run s1 = (.ok (), se) →
        Conc (.num (init.add (((accStep head0 acc e g (P ++ (tmid ++ tmid'))).join (.pt 0)).scale (j + 1)))) w := by
      intro l hl hrl
      have hfrl := hfrA l hrl
      rw [kept_lookup hfrl hacc] at hb'
      obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfrl (notin hl) hacc hb' hw
      exact trip_mono_succ (hold b0 w hb0 hb0v)
    -- the block with the nested conditional update
    have hU : (ExceptT.run (execBlock cx n (tmid ++ cs' :: tafter))).run s1 = (.ok (), se) →
        Conc (.num (init.add (((accStep head0 acc e g (P ++ (tmid ++ tmid'))).join (.pt 0)).scale (j + 1)))) w := by
      intro hrl
      have hfrl := hfrA _ hrl
      rw [kept_lookup hfrl hacc] at hb'
      obtain ⟨m6, sm, hamid, hrest2⟩ := execBlock_append_ok tmid _ n s1 se hrl
      obtain ⟨m7, sa, hcs, haft⟩ := execBlock_cons_ok hrest2
      have hfrm : Frame (assignedIn (P ++ tmid)) s2.env sm.env :=
        frame_block (fun y h => by rw [assignedIn_append]; exact List.mem_append_right _ h)
          (Frame.mono (fun y h => by rw [assignedIn_append]; exact List.mem_append_left _ h) hfr1) hamid
      have hfitm : EnvFits sm.env := by have := (fitsAt ho n).block tmid s1 hfit1; rw [hamid] at this; exact this
      have hfrt : Frame (assignedIn tmid) s1.env sm.env := frame_block (fun _ h => h) (Frame.refl _ hfr1.2) hamid
      have hacc_m : acc ∈ sm.env.map Prod.fst := frame_names_sub hfrt acc hacc1
      have ih' := ih (P := P ++ tmid) (m := m7) (sx := sm) (sy := sa) hcs hfrm hfitm hacc_m
        (fun y ty ex hd hya hp => by
          have hya' : y ∉ assignedIn (P ++ (tmid ++ tmid')) := by rw [← List.append_assoc]; exact hya
          have hya2 : y ∉ assignedIn tmid := fun h => hya' (by
            rw [assignedIn_append, assignedIn_append]; exact List.mem_append_right _ (List.mem_append_left _ h))
          rcases List.mem_append.mp hd with hd | hd
          · obtain ⟨hyin, hty1⟩ := hty y ty ex hd hya' hp
            have hyin1 : y ∈ s1.env.map Prod.fst := hE.names hyin
            refine ⟨frame_names_sub hfrt y hyin1, fun b v hb hv => ?_⟩
            obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfrt hya2 hyin1 hb hv
            exact hty1 b0 v (by rw [← hE.lookup hyin]; exact hb0) hb0v
          · exact decl_keep tmid n s1 sm hamid hfr1.2 hd hya2 hp)
        (fun b' va hb'' hv' => by
          obtain ⟨b7, hb7, hb7v⟩ := frame_keep hfrt (notin htm) hacc1 hb'' hv'
          have := hold b7 va (by rw [← hE.lookup hacc]; exact hb7) hb7v
          rwa [List.append_assoc])
      have hfrsa := (frameAt cx m7).stmt (assignedIn [cs']) cs' (fun _ h => h) sm.env sm (Frame.refl _ hfrm.2)
      rw [hcs] at hfrsa
      have hfitsa : EnvFits sa.env := by
        have := (fitsAt ho m7).stmt cs' sm hfitm; rw [hcs] at this; exact this
      obtain ⟨hfra, _⟩ := block_facts ho hfrsa.2 hfitsa haft
      have hacc_sa : acc ∈ sa.env.map Prod.fst := frame_names_sub hfrsa acc hacc_m
      obtain ⟨b8, hb8, hb8v⟩ := frame_keep hfra (notin hta) hacc_sa hb' hw
      have := ih' b8 w hb8 hb8v
      rwa [List.append_assoc] at this
    rcases hb with hb | hb
    · exact hU hb
    · exact hN other hoA hb

/-- **The conditional updates of one iteration**: after `pre` ran from a frame satisfying the
invariant at `j`, each conditional accumulator lies in its entry range plus `j + 1` increments or
zeros. -/
theorem trip_cond_step (ho : OracleFits cx) {m : Nat} {st0 head0 : AState} {pre : List Stmt}
    {i : String} {k : Int} {down : Bool} {j : Nat} {s2 sp : St}
    (hpre : (ExceptT.run (execBlock cx m pre)).run s2 = (.ok (), sp))
    (hcov : Covers head0 s2.env) (hfit : EnvFits s2.env) (hnd : ND s2.env)
    (hnames : ∀ x, (head0.lookup x).isSome → x ∈ s2.env.map Prod.fst)
    (hst_names : ∀ x, (st0.lookup x).isSome → x ∈ s2.env.map Prod.fst)
    (hinv : TripInvAt st0 head0 pre i k down j s2.env) :
    ∀ a e g before, (a, e, g, before) ∈ condAccs [] pre → ∀ b w init, sp.env.lookup a = some b →
      b.val = some w → st0.get a = .num init →
      Conc (.num (init.add (((accStep head0 a e g before).join (.pt 0)).scale (j + 1)))) w := by
  intro acc e g before hm b w init hb hw hinit
  have hacc_in : acc ∈ s2.env.map Prod.fst := hst_names acc (by
    cases hl : st0.lookup acc with
    | none => simp [AState.get, hl] at hinit
    | some _ => rfl)
  have notin : ∀ {l : List Stmt}, (assignedIn l).contains acc = false → acc ∉ assignedIn l :=
    fun hc h => by rw [List.contains_iff_mem.mpr h] at hc; cases hc
  have hold0 : ∀ b w, s2.env.lookup acc = some b → b.val = some w →
      Conc (.num (init.add (((accStep head0 acc e g before).join (.pt 0)).scale j))) w :=
    fun b w hb hw => hinv.2.2 acc e g before hm b w init hb hw hinit
  rcases condAccs_mem [] pre hm with ⟨mid, cs, after, tmid, hbm, hpre_eq, hcu, hbA, haA⟩ |
    ⟨mid, after, scr, p, x, arm, amid, cs, aafter, tmid, hbm, hpre_eq, harm, hcu, hbA, haA, hamA, haaA, hax⟩
  · -- an `if` at the top of the body
    simp only [List.nil_append] at hbm hbA
    subst before
    rw [hpre_eq] at hpre
    obtain ⟨m4, sb, hmid, hsrest⟩ := execBlock_append_ok mid _ m s2 sp hpre
    obtain ⟨m5, sc, hcs, hafter⟩ := execBlock_cons_ok hsrest
    obtain ⟨hfrb, hfitb⟩ := block_facts ho hnd hfit hmid
    have hacc_b : acc ∈ sb.env.map Prod.fst := frame_names_sub hfrb acc hacc_in
    have hres := cond_step ho hcu hcs hcov hnames hfrb hfitb hacc_b
      (fun y ty ex hd hya hp => decl_keep mid m s2 sb hmid hnd hd
        (fun h => hya (by rw [assignedIn_append]; exact List.mem_append_left _ h)) hp)
      (fun b' w' hb' hw' => by
        obtain ⟨b7, hb7, hb7v⟩ := frame_keep hfrb (notin hbA) hacc_in hb' hw'
        exact hold0 b7 w' hb7 hb7v)
    have hfrc := (frameAt cx m5).stmt (assignedIn [cs]) cs (fun _ h => h) sb.env sb (Frame.refl _ hfrb.2)
    rw [hcs] at hfrc
    have hfitc : EnvFits sc.env := by
      have := (fitsAt ho m5).stmt cs sb hfitb; rw [hcs] at this; exact this
    obtain ⟨hfrp, _⟩ := block_facts ho hfrc.2 hfitc hafter
    have hacc_c : acc ∈ sc.env.map Prod.fst := frame_names_sub hfrc acc hacc_b
    obtain ⟨b1, hb1, hb1v⟩ := frame_keep hfrp (notin haA) hacc_c hb hw
    exact hres b1 w hb1 hb1v
  · -- an `if` at the top of a `for` element arm
    simp only [List.nil_append] at hbm hbA
    subst before
    subst harm
    rw [hpre_eq] at hpre
    obtain ⟨m4, sb, hmid, hsrest⟩ := execBlock_append_ok mid _ m s2 sp hpre
    obtain ⟨m5, sc, hcase, hafter⟩ := execBlock_cons_ok hsrest
    obtain ⟨hfrb, hfitb⟩ := block_facts ho hnd hfit hmid
    obtain ⟨n, sd, se, hx, ⟨pv, hpv, hsd⟩, harmr, hsc⟩ := case_some_run ho hfitb hcase
    obtain ⟨m6, sm, hamid, hrest2⟩ := execBlock_append_ok amid _ n sd se harmr
    obtain ⟨m7, sy, hcs, haft⟩ := execBlock_cons_ok hrest2
    have hfrd : Frame (assignedIn (mid ++ amid)) s2.env sd.env := by
      rw [hsd]
      exact frame_push (Frame.mono (fun y h => by rw [assignedIn_append]; exact List.mem_append_left _ h) hfrb) hx
    have hfrm : Frame (assignedIn (mid ++ amid)) s2.env sm.env :=
      frame_block (fun y h => by rw [assignedIn_append]; exact List.mem_append_right _ h) hfrd hamid
    have hfitd : EnvFits sd.env := by rw [hsd]; exact EnvFits.cons (fun w hw => by cases hw; exact hpv) hfitb
    have hfitm : EnvFits sm.env := by have := (fitsAt ho n).block amid sd hfitd; rw [hamid] at this; exact this
    have hndd : ND sd.env := hfrd.2
    have hfra0 : Frame (assignedIn amid) sd.env sm.env := frame_block (fun _ h => h) (Frame.refl _ hndd) hamid
    have hacc_b : acc ∈ sb.env.map Prod.fst := frame_names_sub hfrb acc hacc_in
    have hacc_d : acc ∈ sd.env.map Prod.fst := by rw [hsd]; exact List.mem_cons_of_mem _ hacc_b
    have hacc_m : acc ∈ sm.env.map Prod.fst := frame_names_sub hfra0 acc hacc_d
    have hbA' : acc ∉ assignedIn (mid ++ amid) := by
      rw [assignedIn_append]; exact fun h => (List.mem_append.mp h).elim (notin hbA) (notin hamA)
    have hres := cond_step (P := mid ++ amid) ho hcu hcs hcov hnames hfrm hfitm hacc_m
      (fun y ty ex hd hya hp => by
        have hya1 : y ∉ assignedIn mid := fun h => hya (by
          rw [assignedIn_append, assignedIn_append]; exact List.mem_append_left _ (List.mem_append_left _ h))
        have hya2 : y ∉ assignedIn amid := fun h => hya (by
          rw [assignedIn_append, assignedIn_append]; exact List.mem_append_left _ (List.mem_append_right _ h))
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨hyin, hty1⟩ := decl_keep mid m s2 sb hmid hnd hd hya1 hp
          have hyd : y ∈ sd.env.map Prod.fst := by rw [hsd]; exact List.mem_cons_of_mem _ hyin
          have hyx : y ≠ x := fun he => by
            have := isSome_iff_mem.mpr hyin
            rw [he, hx] at this; cases this
          have h1 : (y == x) = false := by simpa using hyx
          refine ⟨frame_names_sub hfra0 y hyd, fun b v hb hv => ?_⟩
          obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfra0 hya2 hyd hb hv
          rw [hsd] at hb0
          simp only [List.lookup, h1] at hb0
          exact hty1 b0 v hb0 hb0v
        · exact decl_keep amid n sd sm hamid hndd hd hya2 hp)
      (fun b' w' hb' hw' => by
        obtain ⟨b7, hb7, hb7v⟩ := frame_keep hfrm hbA' hacc_in hb' hw'
        have := hold0 b7 w' hb7 hb7v
        rwa [← List.append_assoc] at this)
    -- after the `if`: the rest of the arm, the arm's scope, the statements after the `case`
    have hfrsy := (frameAt cx m7).stmt (assignedIn [cs]) cs (fun _ h => h) sm.env sm (Frame.refl _ hfrm.2)
    rw [hcs] at hfrsy
    have hfitsy : EnvFits sy.env := by
      have := (fitsAt ho m7).stmt cs sm hfitm; rw [hcs] at this; exact this
    obtain ⟨hfra, _⟩ := block_facts ho hfrsy.2 hfitsy haft
    have hacc_sy : acc ∈ sy.env.map Prod.fst := frame_names_sub hfrsy acc hacc_m
    have hfrc := (frameAt cx m5).stmt (assignedIn [elemCase scr p x (amid ++ cs :: aafter)])
      (elemCase scr p x (amid ++ cs :: aafter)) (fun _ h => h) sb.env sb (Frame.refl _ hfrb.2)
    rw [hcase] at hfrc
    have hfitc : EnvFits sc.env := by
      have := (fitsAt ho m5).stmt (elemCase scr p x (amid ++ cs :: aafter)) sb hfitb
      rw [hcase] at this; exact this
    obtain ⟨hfrp, _⟩ := block_facts ho hfrc.2 hfitc hafter
    have hacc_c : acc ∈ sc.env.map Prod.fst := frame_names_sub hfrc acc hacc_b
    obtain ⟨b1, hb1, hb1v⟩ := frame_keep hfrp (notin haA) hacc_c hb hw
    have hfrse : Frame (assignedIn (amid ++ cs :: aafter)) sb.env se.env := by
      have h0 : Frame (assignedIn (amid ++ cs :: aafter)) sb.env sd.env := by
        rw [hsd]; exact frame_push (Frame.refl _ hfrb.2) hx
      exact frame_block (fun _ h => h) h0 harmr
    rw [hsc, kept_lookup hfrse hacc_b] at hb1
    obtain ⟨b8, hb8, hb8v⟩ := frame_keep hfra (notin haaA) hacc_sy hb1 hb1v
    have := hres b8 w hb8 hb8v
    rw [List.append_assoc] at this
    exact this

/-- **One completed iteration of a counted loop** keeps the relational invariant, one step on,
and shows the iteration was within the trip count. -/
theorem trip_iter (ho : OracleFits cx) {fn : Fn} {m : Nat} {st0 head0 : AState} {body pre : List Stmt} {h : Expr}
    {i : String} {k : Int} {down : Bool} {J j : Nat} {s2 sb : St}
    (hcl : countedLoop body = some (pre, h, i, k, down)) (hJ : tripMax fn st0 head0 pre h i k down = some J)
    (hrun : (ExceptT.run (execBlock cx m body)).run s2 = (.ok (), sb))
    (hcov : Covers head0 s2.env) (hfit : EnvFits s2.env) (hnd : ND s2.env)
    (hnames : ∀ x, (head0.lookup x).isSome → x ∈ s2.env.map Prod.fst)
    (hsh : AState.shape head0 = AState.shape st0)
    (hinv : TripInvAt st0 head0 pre i k down j s2.env) :
    j + 1 ≤ J ∧ TripInvAt st0 head0 pre i k down (j + 1) sb.env := by
  obtain ⟨hbody, hk, hiA⟩ := countedLoop_eq hcl
  have hiA' : i ∉ assignedIn pre := fun hm => by rw [List.contains_iff_mem.mpr hm] at hiA; cases hiA
  unfold tripMax at hJ
  split at hJ
  rotate_left
  · cases hJ
  rename_i I hI
  split at hJ
  rotate_left
  · cases hJ
  rename_i lo hi hlo hhi
  simp only [Option.some.injEq] at hJ
  have hst_names : ∀ x, (st0.lookup x).isSome → x ∈ s2.env.map Prod.fst := fun x hx =>
    hnames x (by
      obtain ⟨⟨t, a⟩, hl⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨a', hl'⟩ := AState.lookup_shape hsh.symm hl
      rw [hl']; rfl)
  have hi_in : i ∈ s2.env.map Prod.fst := hst_names i (by
    cases hl : st0.lookup i with
    | none => simp [AState.get, hl] at hI
    | some _ => rfl)
  rw [hbody] at hrun
  obtain ⟨m1, sp, hpre, htail⟩ := execBlock_append_ok pre _ m s2 sb hrun
  obtain ⟨m2, st', htest, hrest⟩ := execBlock_cons_ok htail
  obtain ⟨m3, si, hincr, hnil⟩ := execBlock_cons_ok hrest
  have hsb : sb = si := by
    cases m3 with
    | zero => rw [execBlock] at hnil; cases hnil
    | succ m3 =>
        have : (ExceptT.run (execBlock cx (m3 + 1) [])).run si = (.ok (), si) := by
          rw [execBlock] <;> first | rfl | omega
        rw [this] at hnil; cases hnil; rfl
  subst hsb
  obtain ⟨hfr, hfitp⟩ := block_facts ho hnd hfit hpre
  obtain ⟨n1, s1, hev, hte⟩ := exitTest_run htest
  obtain ⟨n2, b2, t2, v0, v, s3, _, hb2, hbt2, hev2, he2, hcf2, hsi⟩ := assign_run hincr
  obtain ⟨a, b3, hb3, hb3v, rfl⟩ := incr_run hev2
  have hv : v = .int (a + tripStep k down) := conform_int hcf2
  subst hv
  rw [hte] at hb3
  -- the exit test held false: the bound's value `c`, with `a` at most `c` counting this way
  obtain ⟨c, ⟨mh, _, w1, w2, hw1, hevh⟩, hc⟩ := test_run_int hev hb3 hb3v
  have hac : dval down a ≤ dval down c := by
    rcases Int.lt_or_le (dval down c) (dval down a) with hlt | hle
    · exact absurd (hc.mpr hlt) (by simp)
    · exact hle
  have hcovp : Covers (head0.forget (assignedIn pre)) sp.env :=
    covers_forget hcov hfr (fun _ h => h) hnames
  have hconc := peval_sound cx _ (runFits ho) mh h w1 (.int c) w2 (hw1 ▸ hcovp) (hw1 ▸ hfitp) hevh
  have hcB : (tripBound fn head0 pre h down).mem (dval down c) := Itv.tripDir_mem (tripWiden_mem (conc_int_itv hconc))
  have hc_hi : dval down c ≤ hi := hcB.2 hi hhi
  obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfr hiA' hi_in hb3 hb3v
  have hmem : (I.add (.pt (j * tripStep k down))).mem a := conc_int_itv (hinv.1 I hI b0 _ hb0 hb0v)
  have hlo' := (ctr_bounds hmem).1 lo hlo
  have hjk : (j : Int) * k ≤ hi - lo := by omega
  have hjle : (j : Int) ≤ (hi - lo) / k := Int.le_ediv_of_mul_le hk hjk
  refine ⟨by rw [← hJ]; omega, ?_, ?_, ?_⟩
  · intro I' hI' b w hb hw
    rw [hI] at hI'; cases hI'
    rw [hsi, hte, lookup_update_eq' hb3] at hb
    cases hb; cases hw
    exact .int (ctr_step hmem)
  · intro acc e g before hm b w init hb hw hinit
    have hai' : acc ≠ i := fun e => hiA' (e ▸ acc_mem_pre hm)
    rw [hsi, hte, lookup_update_ne' hai'] at hb
    exact trip_acc_step ho hpre hcov hfit hnd hnames hst_names hinv acc e g before hm b w init hb hw hinit
  · intro acc e g before hm b w init hb hw hinit
    have hai' : acc ≠ i := fun e => hiA' (e ▸ condAcc_mem_pre hm)
    rw [hsi, hte, lookup_update_ne' hai'] at hb
    exact trip_cond_step ho hpre hcov hfit hnd hnames hst_names hinv acc e g before hm b w init hb hw hinit

/-- **Leaving a counted loop by its test**, when the statements before it have no `exit` of the
loop: the updates ran at least `m` times (`tripMin`) and at most `J + 1`, so each accumulator lies
in its entry range plus between `m` and `J + 1` increments. -/
theorem trip_exit (ho : OracleFits cx) {fn : Fn} {m : Nat} {st0 head0 : AState} {body pre : List Stmt} {h : Expr}
    {i : String} {k : Int} {down : Bool} {J mm j : Nat} {s2 sb : St}
    (hcl : countedLoop body = some (pre, h, i, k, down)) (hm : tripMin fn st0 head0 pre h i k down = some mm)
    (hxf : exitFreeB pre = true)
    (hrun : (ExceptT.run (execBlock cx m body)).run s2 = (.error .exit, sb))
    (hcov : Covers head0 s2.env) (hfit : EnvFits s2.env) (hnd : ND s2.env)
    (hnames : ∀ x, (head0.lookup x).isSome → x ∈ s2.env.map Prod.fst)
    (hsh : AState.shape head0 = AState.shape st0) (hj : j ≤ J)
    (hinv : TripInvAt st0 head0 pre i k down j s2.env) :
    ∀ a e g before, (a, e, g, before) ∈ accumulators [] pre → ∀ b w init, sb.env.lookup a = some b →
      b.val = some w → st0.get a = .num init →
      Conc (.num (init.add ((accStep head0 a e g before).scaleRange mm (J + 1)))) w := by
  obtain ⟨hbody, hk, hiA⟩ := countedLoop_eq hcl
  have hiA' : i ∉ assignedIn pre := fun hm => by rw [List.contains_iff_mem.mpr hm] at hiA; cases hiA
  unfold tripMin at hm
  split at hm
  rotate_left
  · cases hm
  rename_i I hI
  split at hm
  rotate_left
  · cases hm
  rename_i hiI loB hhiI hloB
  simp only [Option.some.injEq] at hm
  have hst_names : ∀ x, (st0.lookup x).isSome → x ∈ s2.env.map Prod.fst := fun x hx =>
    hnames x (by
      obtain ⟨⟨t, a⟩, hl⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨a', hl'⟩ := AState.lookup_shape hsh.symm hl
      rw [hl']; rfl)
  have hi_in : i ∈ s2.env.map Prod.fst := hst_names i (by
    cases hl : st0.lookup i with
    | none => simp [AState.get, hl] at hI
    | some _ => rfl)
  rw [hbody] at hrun
  rcases execBlock_append_err pre _ m s2 sb .exit hrun with hpre | ⟨m', sp, hpre, hrest⟩
  · exact (block_not_exit hxf hpre).elim
  -- the rest leaves at the test: the step never ends in `exit`
  have htest : ∃ n', (ExceptT.run (execStmt cx n' (.cond (tripTest h i down) [.exit] []))).run sp =
      (.error .exit, sb) := by
    cases m' with
    | zero => rw [execBlock] at hrest; cases hrest
    | succ m' =>
      rw [execBlock] at hrest
      rcases bind_err' hrest with h1 | ⟨u, s1, h1, h2⟩
      · exact ⟨m', h1⟩
      · exact (block_not_exit (b := [.assign i (tripIncr i k down)]) rfl h2).elim
  obtain ⟨n', htest⟩ := htest
  obtain ⟨n1, s1, hev, hte⟩ := exitTest_exit htest
  obtain ⟨hfr, hfitp⟩ := block_facts ho hnd hfit hpre
  -- the counter: unchanged by `pre`, so as the invariant says
  have hev' := hev
  obtain ⟨bi, hbi, hbiv⟩ : ∃ bi, sp.env.lookup i = some bi ∧ ∃ vi, bi.val = some vi := by
    cases down
    · simp only [tripTest, Bool.false_eq_true, ↓reduceIte] at hev'
      obtain ⟨_, vi, _, _, _, ⟨bi, hbi, hbv⟩, _⟩ := ltVar_run hev'
      exact ⟨bi, hbi, vi, hbv⟩
    · simp only [tripTest, ↓reduceIte] at hev'
      obtain ⟨vi, _, _, _, ⟨bi, hbi, hbv⟩, _, _⟩ := varLt_run hev'
      exact ⟨bi, hbi, vi, hbv⟩
  obtain ⟨vi, hbiv⟩ := hbiv
  obtain ⟨b0, hb0, hb0v⟩ := frame_keep hfr hiA' hi_in hbi hbiv
  have hend : (I.add (.pt (j * tripStep k down))).lo ≠ none ∨ (I.add (.pt (j * tripStep k down))).hi ≠ none := by
    cases down
    · simp only [tripDir, Bool.false_eq_true, ↓reduceIte] at hhiI
      exact .inr (by simp [Itv.add, Itv.pt, hhiI, Option.bind])
    · simp only [tripDir, ↓reduceIte, Itv.neg] at hhiI
      obtain ⟨l0, hl0, _⟩ := Option.map_eq_some_iff.mp hhiI
      exact .inl (by simp [Itv.add, Itv.pt, hl0, Option.bind])
  obtain ⟨a, hau, hmem⟩ := conc_num_units (hinv.1 I hI b0 vi hb0 hb0v) hend
  obtain ⟨vh, c, ⟨mh, _, w1, w2, hw1, hevh⟩, hcu, hca⟩ := test_run_units hev hbi hbiv hau
  have hcovp : Covers (head0.forget (assignedIn pre)) sp.env :=
    covers_forget hcov hfr (fun _ h => h) hnames
  have hconc := peval_sound cx _ (runFits ho) mh h w1 vh w2 (hw1 ▸ hcovp) (hw1 ▸ hfitp) hevh
  have hcB : (tripBound fn head0 pre h down).mem (dval down c) := Itv.tripDir_mem (tripWiden_mem (conc_units_itv hconc hcu))
  have hc_lo : loB ≤ dval down c := hcB.1 loB hloB
  have hahi := (ctr_bounds hmem).2 hiI hhiI
  -- so the test left after at least `mm` updates
  have hlt : loB - hiI < (j : Int) * k := by omega
  have hq : (loB - hiI) / k < (j : Int) := (Int.ediv_lt_iff_lt_mul hk).mpr hlt
  have hmm : mm ≤ j + 1 := by rw [← hm]; omega
  intro acc e g before hmA b w init hb hw hinit
  rw [hte] at hb
  have := (trip_acc_step ho hpre hcov hfit hnd hnames hst_names hinv acc e g before hmA b w init hb hw hinit).2
  exact conc_num_mono this (fun n hn => Itv.scale_in_range hmm (by omega) hn)
    (fun h0 => Itv.scaleRange_lo_none h0) (fun h0 => Itv.scaleRange_hi_none h0)

/-- **Leaving a counted loop by its test**, for the conditional accumulators: between 0 and
`J + 1` increments or zeros. -/
theorem trip_exit_c (ho : OracleFits cx) {fn : Fn} {m : Nat} {st0 head0 : AState} {body pre : List Stmt} {h : Expr}
    {i : String} {k : Int} {down : Bool} {J j : Nat} {s2 sb : St}
    (hcl : countedLoop body = some (pre, h, i, k, down)) (hJ : tripMax fn st0 head0 pre h i k down = some J)
    (hxf : exitFreeB pre = true)
    (hrun : (ExceptT.run (execBlock cx m body)).run s2 = (.error .exit, sb))
    (hcov : Covers head0 s2.env) (hfit : EnvFits s2.env) (hnd : ND s2.env)
    (hnames : ∀ x, (head0.lookup x).isSome → x ∈ s2.env.map Prod.fst)
    (hsh : AState.shape head0 = AState.shape st0) (hj : j ≤ J)
    (hinv : TripInvAt st0 head0 pre i k down j s2.env) :
    ∀ a e g before, (a, e, g, before) ∈ condAccs [] pre → ∀ b w init, sb.env.lookup a = some b →
      b.val = some w → st0.get a = .num init →
      Conc (.num (init.add (((accStep head0 a e g before).join (.pt 0)).scale (J + 1)))) w := by
  obtain ⟨hbody, _, _⟩ := countedLoop_eq hcl
  have hst_names : ∀ x, (st0.lookup x).isSome → x ∈ s2.env.map Prod.fst := fun x hx =>
    hnames x (by
      obtain ⟨⟨t, a⟩, hl⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨a', hl'⟩ := AState.lookup_shape hsh.symm hl
      rw [hl']; rfl)
  rw [hbody] at hrun
  rcases execBlock_append_err pre _ m s2 sb .exit hrun with hpre | ⟨m', sp, hpre, hrest⟩
  · exact (block_not_exit hxf hpre).elim
  have htest : ∃ n', (ExceptT.run (execStmt cx n' (.cond (tripTest h i down) [.exit] []))).run sp =
      (.error .exit, sb) := by
    cases m' with
    | zero => rw [execBlock] at hrest; cases hrest
    | succ m' =>
      rw [execBlock] at hrest
      rcases bind_err' hrest with h1 | ⟨u, s1, h1, h2⟩
      · exact ⟨m', h1⟩
      · exact (block_not_exit (b := [.assign i (tripIncr i k down)]) rfl h2).elim
  obtain ⟨n', htest⟩ := htest
  obtain ⟨n1, s1, hev, hte⟩ := exitTest_exit htest
  intro acc e g before hmA b w init hb hw hinit
  rw [hte] at hb
  have := trip_cond_step ho hpre hcov hfit hnd hnames hst_names hinv acc e g before hmA b w init hb hw hinit
  exact conc_num_mono this (fun n hn => Itv.trip_mono_mem (Nat.succ_le_succ hj) hn)
    (fun h => by
      rcases add_lo_eq_none'.mp h with h | h
      · exact add_lo_eq_none'.mpr (.inl h)
      · exact add_lo_eq_none'.mpr (.inr (by simp [Itv.scale] at h ⊢; exact h)))
    (fun h => by
      rcases add_hi_eq_none'.mp h with h | h
      · exact add_hi_eq_none'.mpr (.inl h)
      · exact add_hi_eq_none'.mpr (.inr (by simp [Itv.scale] at h ⊢; exact h)))

end iter2

/-! ## The head of a counted loop -/

theorem tripInv_lookup' {st0 head0 : AState} {pre : List Stmt} {i : String} {k : Int} {down : Bool} {j : Nat}
    {env env' : List (String × Binding)} (h : TripInvAt st0 head0 pre i k down j env)
    (hl : ∀ x, (st0.lookup x).isSome → env'.lookup x = env.lookup x) :
    TripInvAt st0 head0 pre i k down j env' := by
  refine ⟨fun I hI b w hb hw => ?_, fun a e g before hm b w init hb hw hinit => ?_,
    fun a e g before hm b w init hb hw hinit => ?_⟩
  · have hi : (st0.lookup i).isSome := by
      cases hx : st0.lookup i with
      | none => simp [AState.get, hx] at hI
      | some _ => rfl
    exact h.1 I hI b w (by rw [← hl i hi]; exact hb) hw
  · have ha : (st0.lookup a).isSome := by
      cases hx : st0.lookup a with
      | none => simp [AState.get, hx] at hinit
      | some _ => rfl
    exact h.2.1 a e g before hm b w init (by rw [← hl a ha]; exact hb) hw hinit
  · have ha : (st0.lookup a).isSome := by
      cases hx : st0.lookup a with
      | none => simp [AState.get, hx] at hinit
      | some _ => rfl
    exact h.2.2 a e g before hm b w init (by rw [← hl a ha]; exact hb) hw hinit

/-- At the loop's entry, nothing has been counted yet. -/
theorem trip_entry {st0 head0 : AState} {pre : List Stmt} {i : String} {k : Int} {down : Bool}
    {env : List (String × Binding)} (hc : Covers st0 env) : TripInvAt st0 head0 pre i k down 0 env := by
  refine ⟨fun I hI b w hb hw => ?_, fun a e g before _ b w init hb hw hinit => ?_,
    fun a e g before _ b w init hb hw hinit => ?_⟩
  · have h0 := hc i b w hb hw
    rw [hI] at h0
    refine conc_num_mono h0 (fun n hn => ?_) (fun h => ?_) (fun h => ?_)
    · have := Itv.add_mem hn (Itv.mem_pt ((0 : Nat) * tripStep k down))
      simpa using this
    · simp [Itv.add, h, Option.bind]
    · simp [Itv.add, h, Option.bind]
  · have h0 := hc a b w hb hw
    rw [hinit] at h0
    refine ⟨conc_num_mono h0 (fun n hn => Itv.trip_zero_mem hn) (fun h => ?_) (fun h => ?_),
      conc_num_mono h0 (fun n hn => Itv.zero_mem_gen hn) (fun h => ?_) (fun h => ?_)⟩
    all_goals simp [Itv.add, h, Option.bind]
  · have h0 := hc a b w hb hw
    rw [hinit] at h0
    refine conc_num_mono h0 (fun n hn => Itv.trip_zero_mem hn) (fun h => ?_) (fun h => ?_)
    all_goals simp [Itv.add, h, Option.bind]


/-- What an abstraction with a lower end says of a value. -/
theorem conc_lo {a : AVal} {w : Val} {lo : Int} (h : Conc a w) (hlo : a.itv.lo = some lo) :
    Conc (.num { lo := some lo }) w := by
  cases h with
  | int hm => exact .int ⟨fun l hl => by cases hl; exact hm.1 lo hlo, fun _ h => by cases h⟩
  | dec p hm => exact .dec p ⟨fun l hl => by cases hl; exact hm.1 lo hlo, fun _ h => by cases h⟩
  | flt f b h1 _ => simp [AVal.itv] at hlo; rw [h1] at hlo; cases hlo
  | ofTy ht =>
      cases ht with
      | range h1 h2 _ =>
          simp only [AVal.itv] at hlo; cases hlo
          exact .int ⟨fun l hl => by cases hl; exact h1, fun _ h => by cases h⟩
      | _ => simp [AVal.itv, Itv.top] at hlo
  | _ => simp [AVal.itv, Itv.top] at hlo

/-- At the loop's entry, nothing has been counted yet. -/
theorem add_lo_eq_none {a b : Itv} : (a.add b).lo = none ↔ a.lo = none ∨ b.lo = none := by
  simp only [Itv.add]; cases a.lo <;> cases b.lo <;> simp [Option.bind]

theorem add_hi_eq_none {a b : Itv} : (a.add b).hi = none ↔ a.hi = none ∨ b.hi = none := by
  simp only [Itv.add]; cases a.hi <;> cases b.hi <;> simp [Option.bind]

theorem scale_lo_none {E : Itv} {j J : Nat} (h : (E.scale j).lo = none) : (E.scale J).lo = none := by
  simp [Itv.scale] at h ⊢; exact h

theorem scale_hi_none {E : Itv} {j J : Nat} (h : (E.scale j).hi = none) : (E.scale J).hi = none := by
  simp [Itv.scale] at h ⊢; exact h

theorem conc_meet {I1 I2 : Itv} {w : Val} (h1 : Conc (.num I1) w) (h2 : Conc (.num I2) w) :
    Conc (.num (I1.meet I2)) w := by
  cases h1 with
  | int hm => cases h2 with | int hm' => exact .int (Itv.meet_mem hm hm')
  | dec p hm => cases h2 with | dec _ hm' => exact .dec p (Itv.meet_mem hm hm')
  | flt f b a1 b1 => cases h2 with
    | flt _ _ a2 b2 => exact .flt f b (by simp [Itv.meet, a1, a2]) (by simp [Itv.meet, b1, b2])

theorem covers_set {st : AState} {env : List (String × Binding)} {x : String} {v : AVal}
    (hc : Covers st env) (hx : ∀ b w, env.lookup x = some b → b.val = some w → Conc v w) :
    Covers (st.set x v) env := by
  intro y b w hb hw
  by_cases hy : y = x
  · subst hy
    rcases AState.get_set_self st y v with e | e <;> rw [e]
    · exact hx b w hb hw
    · exact .top _
  · rw [AState.get_set_ne hy]; exact hc y b w hb hw

/-- **The narrowed head covers the frame**: every accumulator lies in its trip-count range. -/
theorem trip_covers {st0 head0 : AState} {pre : List Stmt} {i : String} {k : Int} {down : Bool} {j J : Nat}
    {env : List (String × Binding)} (hc : Covers head0 env) (hj : j ≤ J)
    (hinv : TripInvAt st0 head0 pre i k down j env) :
    Covers ((condAccs [] pre).foldl (tripNarrow st0 head0 J) ((accumulators [] pre).foldl (tripNarrow st0 head0 J) head0)) env := by
  suffices ∀ (l : List (String × Expr × Bool × List Stmt)), (∀ q ∈ l, q ∈ accumulators [] pre ∨ q ∈ condAccs [] pre) →
      ∀ hd, Covers hd env → Covers (l.foldl (tripNarrow st0 head0 J) hd) env from
    this _ (fun _ h => .inr h) _ (this _ (fun _ h => .inl h) head0 hc)
  intro l
  induction l with
  | nil => intro _ hd h; exact h
  | cons q l ih =>
      intro hl hd hcd
      rw [List.foldl_cons]
      refine ih (fun q' h => hl q' (List.mem_cons_of_mem _ h)) _ ?_
      unfold tripNarrow
      split
      · rename_i cur init hcur hinit
        refine covers_set hcd fun b w hb hw => ?_
        have h0 := hc q.1 b w hb hw
        rw [hcur] at h0
        obtain ⟨a, e, g, before⟩ := q
        have h1 : Conc (.num (init.add (((accStep head0 a e g before).join (.pt 0)).scale j))) w := by
          rcases hl _ (List.mem_cons_self ..) with hq | hq
          · exact (hinv.2.1 a e g before hq b w init hb hw hinit).1
          · exact hinv.2.2 a e g before hq b w init hb hw hinit
        refine conc_meet h0 ?_
        unfold tripRange
        rw [hinit]
        exact conc_num_mono h1 (fun n hn => Itv.trip_mono_mem hj hn)
          (fun h => by
            rcases add_lo_eq_none.mp h with h | h
            · exact add_lo_eq_none.mpr (.inl h)
            · exact add_lo_eq_none.mpr (.inr (scale_lo_none h)))
          (fun h => by
            rcases add_hi_eq_none.mp h with h | h
            · exact add_hi_eq_none.mpr (.inl h)
            · exact add_hi_eq_none.mpr (.inr (scale_hi_none h)))
      · exact hcd

/-- **The narrowed exit covers the frame**, for the conditional accumulators. -/
theorem trip_leave_covers_c {st0 head0 : AState} {pre : List Stmt} {J : Nat} {env : List (String × Binding)}
    {x : AState} (hc : Covers x env)
    (hacc : ∀ a e g before, (a, e, g, before) ∈ condAccs [] pre → ∀ b w init, env.lookup a = some b →
      b.val = some w → st0.get a = .num init →
      Conc (.num (init.add (((accStep head0 a e g before).join (.pt 0)).scale (J + 1)))) w) :
    Covers ((condAccs [] pre).foldl (tripExitNarrowC st0 head0 J) x) env := by
  suffices ∀ (l : List (String × Expr × Bool × List Stmt)), (∀ q ∈ l, q ∈ condAccs [] pre) →
      ∀ hd, Covers hd env → Covers (l.foldl (tripExitNarrowC st0 head0 J) hd) env from
    this _ (fun _ h => h) x hc
  intro l
  induction l with
  | nil => intro _ hd h; exact h
  | cons q l ih =>
      intro hl hd hcd
      rw [List.foldl_cons]
      refine ih (fun q' h => hl q' (List.mem_cons_of_mem _ h)) _ ?_
      unfold tripExitNarrowC
      split
      · rename_i cur init hcur hinit
        refine covers_set hcd fun b w hb hw => ?_
        have h0 := hcd q.1 b w hb hw
        rw [hcur] at h0
        obtain ⟨a, e, g, before⟩ := q
        exact conc_meet h0 (hacc a e g before (hl _ (List.mem_cons_self ..)) b w init hb hw hinit)
      · exact hcd

/-- **The narrowed exit covers the frame**: every accumulator lies in its range by the least and
the greatest number of updates. -/
theorem trip_leave_covers {st0 head0 : AState} {pre : List Stmt} {J mm : Nat} {env : List (String × Binding)}
    {x : AState} (hc : Covers x env)
    (hacc : ∀ a e g before, (a, e, g, before) ∈ accumulators [] pre → ∀ b w init, env.lookup a = some b →
      b.val = some w → st0.get a = .num init →
      Conc (.num (init.add ((accStep head0 a e g before).scaleRange mm (J + 1)))) w) :
    Covers ((accumulators [] pre).foldl (tripExitNarrow st0 head0 J mm) x) env := by
  suffices ∀ (l : List (String × Expr × Bool × List Stmt)), (∀ q ∈ l, q ∈ accumulators [] pre) →
      ∀ hd, Covers hd env → Covers (l.foldl (tripExitNarrow st0 head0 J mm) hd) env from
    this _ (fun _ h => h) x hc
  intro l
  induction l with
  | nil => intro _ hd h; exact h
  | cons q l ih =>
      intro hl hd hcd
      rw [List.foldl_cons]
      refine ih (fun q' h => hl q' (List.mem_cons_of_mem _ h)) _ ?_
      unfold tripExitNarrow
      split
      · rename_i cur init hcur hinit
        refine covers_set hcd fun b w hb hw => ?_
        have h0 := hcd q.1 b w hb hw
        rw [hcur] at h0
        obtain ⟨a, e, g, before⟩ := q
        exact conc_meet h0 (hacc a e g before (hl _ (List.mem_cons_self ..)) b w init hb hw hinit)
      · exact hcd


end Core
