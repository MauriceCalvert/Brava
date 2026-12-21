/-
Featherweight Brava — what a predicate call evaluates to (findings #803, #1340): the run of its
body, and the calls of predicates in predicate conditions.

`expandC` (Proof.lean) reads a call of a Boolean predicate in a condition as the predicate's
condition with the parameters renamed to the argument variables. `expandC_run`: whenever the
call yields a value, the renamed condition yields the same value from the same state. The
argument chain: the call binds each parameter to its argument's value unchanged (`conform_id`,
R-02-CONV-2; `bp_lookup`), runs the body `return c` (`call_body`), and `c`, in the predicate
fragment, never signals a `return` (`frag_nr`) and reads only its parameters, so its run
transfers to any frame that holds the same values under the renaming (`frag_ok`).
-/
import Featherweight.RefineSound
import Featherweight.BindSound
import Featherweight.RelEval

namespace Core.Proof

open Core

theorem evalPrim_indep (op : Prim) (vs : List Val) (s t : St) :
    ((ExceptT.run (evalPrim op vs)).run s).1 = ((ExceptT.run (evalPrim op vs)).run t).1 := by
  unfold evalPrim
  split <;> (try unfold orderResult) <;> (try unfold grown) <;> (repeat' split) <;> rfl

theorem evalPrim_ok_at {op : Prim} {vs : List Val} {s s' : St} {w : Val}
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok w, s')) (t : St) :
    (ExceptT.run (evalPrim op vs)).run t = (.ok w, t) := by
  have h1 := evalPrim_indep op vs s t
  have h2 := evalPrim_st op vs t
  rw [h] at h1
  generalize (ExceptT.run (evalPrim op vs)).run t = p at h1 h2
  obtain ⟨r, t'⟩ := p
  simp only at h1 h2
  rw [← h1, h2]

theorem bind_ok_of' {α β : Type} {x : M α} {f : α → M β} {s s1 s2 : St} {a : α} {b : β}
    (h1 : (ExceptT.run x).run s = (.ok a, s1)) (h2 : (ExceptT.run (f a)).run s1 = (.ok b, s2)) :
    (ExceptT.run (x >>= f)).run s = (.ok b, s2) := by
  simp only [ExceptT.run_bind, StateT.run_bind, h1]
  exact h2

theorem readVar_okv {x : String} {s s' : St} {v : Val}
    (h : (ExceptT.run (readVar x)).run s = (.ok v, s')) : s' = s ∧ (s.env.lookup x).bind (·.val) = some v := by
  have hs := readVar_st x s
  rw [h] at hs
  obtain ⟨b, hb, hv⟩ := readVar_ok h
  exact ⟨hs, by simp [hb, hv]⟩

theorem readVar_of {x : String} {t : St} {v : Val} (h : (t.env.lookup x).bind (·.val) = some v) :
    (ExceptT.run (readVar x)).run t = (.ok v, t) := by
  cases hb : t.env.lookup x with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Option.bind_some] at h
    unfold readVar lookup
    refine bind_ok_of' (a := b) (s1 := t) (bind_ok_of' (a := t) (s1 := t) (get_run t) ?_) ?_
    · simp only [hb]; rfl
    · simp only [h]; rfl

theorem evalArgs_nil_at {cx : Ctx} {j : Nat} {s s' : St} {vs : List Val}
    (h : (ExceptT.run (evalArgs cx j [])).run s = (.ok vs, s')) (t : St) :
    (ExceptT.run (evalArgs cx j [])).run t = (.ok [], t) := by
  cases j with
  | zero => simp [evalArgs] at h; cases h
  | succ j => rw [evalArgs] <;> first | rfl | omega

/-- Every state. -/
def PT (_ : St) : Prop := True

/-- An abrupt completion that is not a `return`. -/
def NR (e : Signal) (_ : St) : Prop := ∀ u, e ≠ .ret u

theorem nr_stuck' {α : Type} {P : St → Prop} {Q : α → St → Prop} {m : String} :
    Hoare P (stuck m : M α) Q NR := Hoare.stuck' fun _ _ _ h => by cases h

theorem lookup_nr {x : String} : Hoare PT (lookup x) (fun _ => PT) NR := by
  unfold lookup
  refine Hoare.bind' Hoare.get' fun st => ?_
  split
  · exact Hoare.pure' fun _ _ => trivial
  · exact nr_stuck'

theorem readVar_nr {x : String} : Hoare PT (readVar x) (fun _ => PT) NR := by
  unfold readVar
  refine Hoare.bind' lookup_nr fun b => ?_
  split
  · exact Hoare.pure' fun _ _ => trivial
  · exact nr_stuck'

theorem evalPrim_nr {op : Prim} {vs : List Val} : Hoare PT (evalPrim op vs) (fun _ => PT) NR := by
  intro s _
  generalize h : (ExceptT.run (evalPrim op vs)).run s = p
  obtain ⟨r, s'⟩ := p
  cases r with
  | ok _ => trivial
  | error e =>
    show ∀ u, e ≠ .ret u
    unfold evalPrim at h
    split at h
    all_goals (try simp only [run_pure, run_throw, stuck, raise, orderResult, grown] at h)
    all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise, grown] at h)))
    all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h)))
    all_goals (try (have hf := congrArg Prod.fst h; simp at hf; done))
    all_goals (cases h; exact fun u hh => by cases hh)

theorem evalArgs_nil_nr {cx : Ctx} : ∀ j, Hoare PT (evalArgs cx j []) (fun _ => PT) NR
  | 0 => by rw [evalArgs]; exact Hoare.throw' fun _ _ _ h => by cases h
  | j + 1 => by simp only [evalArgs]; exact Hoare.pure' fun _ _ => trivial

/-- **A predicate body never returns.** A run of the predicate fragment ends normally or
abruptly by a panic, fuel or a stuck state, never with the `return` signal. -/
theorem frag_nr {cx : Ctx} {ps : List String} :
    ∀ n c, predOk ps c = true → Hoare PT (evalExpr cx n c) (fun _ => PT) NR := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hp
  cases n with
  | zero => rw [evalExpr]; exact Hoare.throw' fun _ _ _ h => by cases h
  | succ k =>
  have fuel : ∀ {β : Type}, Hoare PT (throw .fuel : M β) (fun _ => PT) NR :=
    Hoare.throw' fun _ _ _ h => by cases h
  have one : ∀ a, predOk ps a = true → Hoare PT (evalArgs cx k [a]) (fun _ => PT) NR := by
    intro a ha
    cases k with
    | zero => rw [evalArgs]; exact fuel
    | succ j =>
        rw [evalArgs]
        exact Hoare.bind' (ih j (by omega) a ha) fun _ =>
          Hoare.bind' (evalArgs_nil_nr j) fun _ => Hoare.pure' fun _ _ => trivial
  have two : ∀ a b, predOk ps a = true → predOk ps b = true →
      Hoare PT (evalArgs cx k [a, b]) (fun _ => PT) NR := by
    intro a b ha hb
    cases k with
    | zero => rw [evalArgs]; exact fuel
    | succ j =>
        rw [evalArgs]
        refine Hoare.bind' (ih j (by omega) a ha) fun _ => Hoare.bind' (R := fun _ => PT) ?_ fun _ => Hoare.pure' fun _ _ => trivial
        cases j with
        | zero => rw [evalArgs]; exact fuel
        | succ i =>
            rw [evalArgs]
            exact Hoare.bind' (ih i (by omega) b hb) fun _ =>
              Hoare.bind' (evalArgs_nil_nr i) fun _ => Hoare.pure' fun _ _ => trivial
  cases c with
  | val v =>
      have hv : evalExpr cx (k + 1) (.val v) =
          (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
      rw [hv]
      split
      · exact Hoare.pure' fun _ _ => trivial
      · exact Hoare.raise' fun _ _ _ h => by cases h
  | var x => rw [evalExpr]; exact readVar_nr
  | field e f =>
      have he : predOk ps e = true := by simpa [predOk] using hp
      rw [evalExpr]
      refine Hoare.bind' (ih k (by omega) e he) fun v => ?_
      split
      · split
        · exact Hoare.pure' fun _ _ => trivial
        · exact nr_stuck'
      · exact nr_stuck'
  | prim op args =>
      match args, hp with
      | [a], hp =>
          have ha : predOk ps a = true := by
            simp only [predOk, Bool.and_eq_true] at hp; exact hp.2
          rw [evalExpr_prim_gen (by simp)]
          exact Hoare.bind' (one a ha) fun _ => evalPrim_nr
      | [a, b], hp =>
          have hab' := hp
          simp only [predOk, Bool.and_eq_true] at hab'
          obtain ⟨⟨-, ha⟩, hb⟩ := hab'
          by_cases hab : op = .and ∨ op = .or
          · rcases hab with rfl | rfl <;> (rw [evalExpr]) <;>
              refine Hoare.bind' (ih k (by omega) a ha) fun v => ?_ <;>
              split <;> first
                | exact Hoare.pure' fun _ _ => trivial
                | exact ih k (by omega) b hb
                | exact nr_stuck'
          · rw [evalExpr_prim_gen (by simp [hab])]
            exact Hoare.bind' (two a b ha hb) fun _ => evalPrim_nr
      | [], hp => simp [predOk] at hp
      | _ :: _ :: _ :: _, hp => simp [predOk] at hp
  | _ => simp [predOk] at hp

/-- Binding a value to a scalar type of `scalarId` returns it unchanged (R-02-CONV-2). -/
theorem conform_scalar {t : Ty} {v v' : Val} {s s' : St} (ht : t.scalarId = true)
    (h : (ExceptT.run (conform t v)).run s = (.ok v', s')) : v' = v := by
  cases t <;> simp [Ty.scalarId] at ht <;> cases v <;> unfold conform at h <;>
    (try split at h) <;> (try split at h) <;>
    simp_all [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run, raise, stuck,
      throw, throwThe, MonadExceptOf.throw]
  all_goals (first | (cases h; rfl) | (cases h))

theorem conformFields_id : ∀ (fts : List (String × Ty)) (fvs fvs' : List (String × Val)) (s s' : St),
    fts.all (·.2.scalarId) = true → (ExceptT.run (conformFields fts fvs)).run s = (.ok fvs', s') →
    fvs' = fvs
  | [], [], _, _, _, _, h => by rw [conformFields] at h; cases h; rfl
  | [], _ :: _, _, _, _, _, h => by unfold conformFields at h; cases h
  | _ :: _, [], _, _, _, _, h => by unfold conformFields at h; cases h
  | (f, t) :: fts, (g, v) :: fvs, fvs', s, s', ha, h => by
      simp only [List.all_cons, Bool.and_eq_true] at ha
      rw [conformFields] at h
      split at h
      · rename_i hfg
        obtain ⟨w, s1, h1, h2⟩ := bind_ok h
        obtain ⟨ws, s2, h3, h4⟩ := bind_ok h2
        cases h4
        rw [conform_scalar ha.1 h1, conformFields_id fts fvs ws _ _ ha.2 h3]
        simp only [beq_iff_eq] at hfg
        rw [hfg]
      · cases h

mutual
/-- A predicate's parameter type is one whose binding keeps the value (`Ty.confId`). -/
theorem idConf_confId : ∀ (t : Ty), t.idConf = true → t.confId = true
  | .record _ fts, h => by
      simp only [Ty.idConf] at h
      simp only [Ty.confId]
      exact idConfFs_confIdFs fts h
  | .range .., _ => by simp [Ty.confId]
  | .integral, _ => by simp [Ty.confId]
  | .decimal .., _ => by simp [Ty.confId]
  | .boolean, _ => by simp [Ty.confId]
  | .enum .., _ => by simp [Ty.confId]
  | .float .., h | .union .., h | .opt .., h | .list .., h | .set .., h
  | .map .., h | .position .., h | .fn .., h | .iter .., h | .handle .., h | .named .., h
  | .opaque .., h | .enumSub .., h => by simp [Ty.idConf, Ty.scalarId] at h
theorem idConfFs_confIdFs : ∀ (fts : List (String × Ty)), Ty.idConfFs fts = true → Ty.confIdFs fts = true
  | [], _ => rfl
  | (_, t) :: fts, h => by
      simp only [Ty.idConfFs, Bool.and_eq_true] at h
      simp only [Ty.confIdFs, Bool.and_eq_true]
      exact ⟨idConf_confId t h.1, idConfFs_confIdFs fts h.2⟩
end

/-- Binding a value to a predicate's parameter type (`idConf`) returns it unchanged. -/
theorem conform_id {t : Ty} {v v' : Val} {s s' : St} (ht : t.idConf = true)
    (h : (ExceptT.run (conform t v)).run s = (.ok v', s')) : v' = v :=
  Core.conform_id t v v' s s' (idConf_confId t ht) h

theorem checkPos_id {t : Ty} {v : Val} (ht : t.idConf = true) : checkPos t v = pure () := by
  cases t <;> simp [Ty.idConf, Ty.scalarId] at ht <;> cases v <;> simp [checkPos]

theorem declare_run {x : String} {ty : Option Ty} {v : Val} {s s' : St} {u : Unit}
    (h : (ExceptT.run (declare x ty v)).run s = (.ok u, s')) :
    s.env.lookup x = none ∧ s'.env = (x, ⟨ty, some v⟩) :: s.env := by
  unfold declare at h
  obtain ⟨st, s1, h1, h2⟩ := bind_ok h
  rw [get_run] at h1
  cases h1
  dsimp only at h2
  split at h2
  · obtain ⟨_, _, h3, _⟩ := bind_ok h2
    cases h3
  · rename_i hx
    cases h2
    refine ⟨?_, rfl⟩
    cases hl : List.lookup x s.env with
    | none => rfl
    | some b => rw [hl] at hx; simp at hx

/-- A parameter binding step, as `bindParams` runs it. -/
def bpStep (x : Param × Val) (_ : PUnit) : M (ForInStep PUnit) :=
  match x with
  | (p, v) => do
    let v ← conform p.ty v
    checkPos p.ty v
    declare p.name (some p.ty) v
    declare (p.name ++ "'old") none v
    pure (ForInStep.yield PUnit.unit)

theorem bindParams_eq' (fn : Fn) (vs : List Val) :
    bindParams fn vs = (forIn (fn.params.zip vs) PUnit.unit bpStep >>= fun _ => pure ()) := rfl

/-- Binding parameters of `idConf` types keeps every value already in the frame and binds
each parameter to its argument unchanged. -/
theorem bp_lookup : ∀ (L : List (Param × Val)) (s s' : St) (u : PUnit),
    (∀ qv ∈ L, qv.1.ty.idConf = true) →
    (ExceptT.run (forIn L PUnit.unit bpStep)).run s = (.ok u, s') →
    (∀ x v, (s.env.lookup x).bind (·.val) = some v → (s'.env.lookup x).bind (·.val) = some v) ∧
    ∀ qv ∈ L, (s'.env.lookup qv.1.name).bind (·.val) = some qv.2
  | [], s, s', u, _, h => by
      simp only [List.forIn_nil] at h
      cases h
      exact ⟨fun _ _ h => h, fun _ h => by cases h⟩
  | (q, va) :: L, s, s', u, hid, h => by
      rw [List.forIn_cons] at h
      obtain ⟨r, s1, h1, h2⟩ := bind_ok h
      have hq : q.ty.idConf = true := hid (q, va) (.head _)
      unfold bpStep at h1
      obtain ⟨w, s2, hc, h3⟩ := bind_ok h1
      have hw := conform_id hq hc
      have hs2 := conform_st q.ty va s
      rw [hc] at hs2
      simp only at hs2
      subst hw; rw [hs2] at h3
      rw [checkPos_id hq] at h3
      obtain ⟨_, s3, hp, h4⟩ := bind_ok h3
      cases hp
      obtain ⟨_, s4, hd1, h5⟩ := bind_ok h4
      obtain ⟨hn1, he1⟩ := declare_run hd1
      obtain ⟨_, s5, hd2, h6⟩ := bind_ok h5
      obtain ⟨hn2, he2⟩ := declare_run hd2
      cases h6
      simp only at h2
      obtain ⟨ihp, ihl⟩ := bp_lookup L s1 s' u (fun qv hm => hid qv (.tail _ hm)) h2
      have hne : q.name ++ "'old" ≠ q.name := by
        intro e; rw [he1, e] at hn2; simp at hn2
      have keep : ∀ x v, (s.env.lookup x).bind (·.val) = some v → (s1.env.lookup x).bind (·.val) = some v := by
        intro x v hx
        have h1x : x ≠ q.name := by rintro rfl; rw [hn1] at hx; cases hx
        have h2x : x ≠ q.name ++ "'old" := by
          rintro rfl
          rw [he1, List.lookup_cons, beq_false_of_ne hne] at hn2
          simp only at hn2
          rw [hn2] at hx; cases hx
        rw [he2, List.lookup_cons, beq_false_of_ne h2x, he1, List.lookup_cons, beq_false_of_ne h1x]
        exact hx
      refine ⟨fun x v hx => ihp x v (keep x v hx), ?_⟩
      intro qv hm
      rcases List.mem_cons.mp hm with rfl | hm
      · apply ihp
        rw [he2, List.lookup_cons, beq_false_of_ne (Ne.symm hne), he1, List.lookup_cons]
        simp
      · exact ihl qv hm

theorem fst_ok {α : Type} {x : M α} {s : St} {a : α} (h : ((ExceptT.run x).run s).1 = .ok a) :
    ∃ s', (ExceptT.run x).run s = (.ok a, s') := by
  generalize (ExceptT.run x).run s = q at h
  obtain ⟨r, s'⟩ := q
  simp only at h
  subst h
  exact ⟨s', rfl⟩

theorem attempt_run' {α : Type} (x : M α) (s : St) :
    (ExceptT.run (attempt x)).run s = (.ok ((ExceptT.run x).run s).1, ((ExceptT.run x).run s).2) := rfl

/-! ## Predicates that call predicates, and path arguments (finding #1340)

`expandC1` reads a call `g(args)` of a predicate, each argument a field path, as `callK`: `g`'s
condition with each parameter replaced by its argument, the calls in the condition read the same
way to a bounded depth. The reading is a flat condition of the call-free fragment (`FV`, below, is
its evaluation as a relation), and it holds of the call's value:

* `flat_nr`: a condition of the fragment, calls included, never signals a `return`, since a call
  catches its callee's `return` (`call_nr`);
* `call_ok`: a call of a predicate that yields a value ran its body `return c` in a frame binding
  each parameter to its argument unchanged (R-02-CONV-2);
* `callK_sound`, `flat_sound`: by induction on the fuel, the value of a condition of the fragment
  has the evaluation `FV` of its flat reading, from any valuation agreeing with the frame on the
  variables it reads;
* `FV.eval`: a call-free reading `FV` evaluates to its value, in the frame, with enough fuel. -/

/-- A field path never signals a `return`. -/
theorem path_nr {cx : Ctx} {ok : String → Bool} : ∀ (c : Expr), isPath ok c = true → ∀ n,
    Hoare PT (evalExpr cx n c) (fun _ => PT) NR
  | .var x, _, n => by
      cases n with
      | zero => rw [evalExpr]; exact Hoare.throw' fun _ _ _ h => by cases h
      | succ k => rw [evalExpr]; exact readVar_nr
  | .field e f, h, n => by
      have he : isPath ok e = true := by simpa [isPath] using h
      cases n with
      | zero => rw [evalExpr]; exact Hoare.throw' fun _ _ _ h => by cases h
      | succ k =>
          rw [evalExpr]
          refine Hoare.bind' (path_nr e he k) fun v => ?_
          split
          · split
            · exact Hoare.pure' fun _ _ => trivial
            · exact nr_stuck'
          · exact nr_stuck'
  | .val v, _, n => by
      cases n with
      | zero => rw [evalExpr]; exact Hoare.throw' fun _ _ _ h => by cases h
      | succ k =>
          have hv : evalExpr cx (k + 1) (.val v) =
              (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
          rw [hv]
          split
          · exact Hoare.pure' fun _ _ => trivial
          · exact Hoare.raise' fun _ _ _ h => by cases h
  | .prim _ _, h, _ | .record _ _, h, _ | .inject _ _, h, _ | .call _ _, h, _
  | .callValue _ _ _ _, h, _ | .gateway _ _, h, _ | .opaque .., h, _ => by simp [isPath] at h

theorem args_nr {cx : Ctx} {ok : String → Bool} : ∀ (args : List Expr),
    (∀ a ∈ args, isPath ok a = true) → ∀ n, Hoare PT (evalArgs cx n args) (fun _ => PT) NR
  | [], _, n => by
      cases n with
      | zero => rw [evalArgs]; exact Hoare.throw' fun _ _ _ h => by cases h
      | succ j => exact evalArgs_nil_nr (j + 1)
  | a :: as, h, n => by
      cases n with
      | zero => rw [evalArgs]; exact Hoare.throw' fun _ _ _ h => by cases h
      | succ j =>
          rw [evalArgs]
          exact Hoare.bind' (path_nr a (h a (.head _)) j) fun _ =>
            Hoare.bind' (args_nr as (fun b hb => h b (.tail _ hb)) j) fun _ => Hoare.pure' fun _ _ => trivial

mutual
/-- Binding a value to a type of `idConf` signals no `return`. -/
theorem conform_idnr : ∀ (t : Ty), t.idConf = true → ∀ v : Val,
    Hoare PT (conform t v) (fun _ => PT) NR
  | .record name fts, ht, v => by
      simp only [Ty.idConf] at ht
      cases v with
      | record m fvs =>
          unfold conform
          split
          · exact Hoare.map' (conformFields_idnr fts ht fvs)
          · exact nr_stuck'
      | _ => unfold conform; exact nr_stuck'
  | .range .., _, v => by
      cases v <;> (unfold conform) <;> first
        | exact nr_stuck'
        | (split <;> first
            | exact Hoare.pure' (fun _ _ => trivial)
            | exact Hoare.raise' (fun _ _ _ h => by cases h))
  | .integral, _, v => by
      cases v <;> (unfold conform) <;> first
        | exact nr_stuck' | exact Hoare.pure' (fun _ _ => trivial)
  | .decimal .., _, v => by
      cases v <;> (unfold conform) <;> first
        | exact nr_stuck'
        | (split <;> first
            | exact nr_stuck'
            | (split <;> first
                | exact Hoare.pure' (fun _ _ => trivial)
                | exact Hoare.raise' (fun _ _ _ h => by cases h)))
  | .boolean, _, v => by
      cases v <;> (unfold conform) <;> first
        | exact nr_stuck' | exact Hoare.pure' (fun _ _ => trivial)
  | .enum .., _, v => by
      cases v <;> (unfold conform) <;> first
        | exact nr_stuck'
        | (split <;> first | exact Hoare.pure' (fun _ _ => trivial) | exact nr_stuck')
  | .float .., h, _ | .union .., h, _ | .opt .., h, _ | .list .., h, _ | .set .., h, _
  | .map .., h, _ | .position .., h, _ | .fn .., h, _ | .iter .., h, _ | .handle .., h, _
  | .named .., h, _ | .opaque .., h, _ | .enumSub .., h, _ => by simp [Ty.idConf, Ty.scalarId] at h
theorem conformFields_idnr : ∀ (fts : List (String × Ty)), Ty.idConfFs fts = true → ∀ fvs,
    Hoare PT (conformFields fts fvs) (fun _ => PT) NR
  | [], _, fvs => by
      cases fvs <;> (unfold conformFields) <;> first
        | exact nr_stuck' | exact Hoare.pure' (fun _ _ => trivial)
  | (f, t) :: fts, ht, fvs => by
      simp only [Ty.idConfFs, Bool.and_eq_true] at ht
      cases fvs with
      | nil => unfold conformFields; exact nr_stuck'
      | cons gv fvs' =>
          obtain ⟨g, v⟩ := gv
          unfold conformFields
          split
          · exact Hoare.bind' (conform_idnr t ht.1 v) fun _ =>
              Hoare.bind' (conformFields_idnr fts ht.2 fvs') fun _ => Hoare.pure' fun _ _ => trivial
          · exact nr_stuck'
end

theorem declare_nr {x : String} {ty : Option Ty} {v : Val} :
    Hoare PT (declare x ty v) (fun _ => PT) NR := by
  unfold declare
  refine Hoare.bind' Hoare.get' fun st => ?_
  split
  · exact Hoare.bind' (R := fun _ _ => False) nr_stuck' fun _ _ h => h.elim
  · exact Hoare.post Hoare.modify' fun _ _ _ => trivial

/-- Binding the parameters of a predicate signals no `return`. -/
theorem bindParams_nr {fn : Fn} (hid : ∀ q ∈ fn.params, q.ty.idConf = true) (vs : List Val) :
    Hoare PT (bindParams fn vs) (fun _ => PT) NR := by
  rw [bindParams_eq']
  refine Hoare.bind' (Hoare.forIn' (I := PT) ?_) fun _ => Hoare.pure' fun _ _ => trivial
  intro qv hqv
  obtain ⟨q, v⟩ := qv
  have hq := hid q (List.of_mem_zip hqv).1
  unfold bpStep
  refine Hoare.bind' (conform_idnr q.ty hq v) fun w => ?_
  rw [checkPos_id hq]
  refine Hoare.bind' (R := fun _ _ => True) (Hoare.pure' fun _ _ => trivial) fun _ => ?_
  exact Hoare.bind' declare_nr fun _ => Hoare.bind' declare_nr fun _ => Hoare.pure' fun _ _ => trivial

mutual
theorem idConf_noHandle : ∀ (t : Ty), t.idConf = true → t.hasHandle = false
  | .record _ fts, h => by
      simp only [Ty.idConf] at h
      simp only [Ty.hasHandle]
      exact idConfFs_noHandle fts h
  | .range .., _ | .integral, _ | .decimal .., _ | .boolean, _ | .enum .., _ => by simp [Ty.hasHandle]
  | .float .., h | .union .., h | .opt .., h | .list .., h | .set .., h
  | .map .., h | .position .., h | .fn .., h | .iter .., h | .handle .., h | .named .., h
  | .opaque .., h | .enumSub .., h => by simp [Ty.idConf, Ty.scalarId] at h
theorem idConfFs_noHandle : ∀ (fts : List (String × Ty)), Ty.idConfFs fts = true →
    fieldsHaveHandle fts = false
  | [], _ => rfl
  | (_, t) :: fts, h => by
      simp only [Ty.idConfFs, Bool.and_eq_true] at h
      simp only [fieldsHaveHandle, Bool.or_eq_false_iff]
      exact ⟨idConf_noHandle t h.1, idConfFs_noHandle fts h.2⟩
end

/-- Any run that is not asked anything of. -/
theorem hoare_triv {α : Type} {P : St → Prop} {x : M α} :
    Hoare P x (fun _ _ => True) (fun _ _ => True) := by
  intro s _
  show Post _ _ ((ExceptT.run x).run s)
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, t⟩ := p
  cases r <;> trivial

/-- The end of a call of a predicate (`result`, no `ensure`, the final values) signals no `return`. -/
theorem endPhase_nr {cx : Ctx} {n : Nat} {fn : Fn} (hens : fn.ensure = []) (res : Option Val) :
    Hoare PT (endPhase cx n fn res) (fun _ => PT) NR := by
  have tail : Hoare PT ((fn.params.filter (·.isMutable)).mapM (readVar ·.name) >>= fun finals =>
      (pure (res, finals) : M (Option Val × List Val))) (fun _ => PT) NR := by
    refine Hoare.bind' (R := fun _ _ => True) ?_ fun finals => Hoare.pure' fun _ _ => trivial
    exact Hoare.post (Hoare.mapM' (I := PT) (R := fun _ => True) fun a _ =>
      Hoare.post readVar_nr fun _ _ h => ⟨h, trivial⟩) fun _ _ _ => trivial
  cases res with
  | none =>
      unfold endPhase
      dsimp only
      simp only [pure_bind, hens, List.forIn_nil]
      exact tail
  | some v =>
      unfold endPhase
      dsimp only
      refine Hoare.bind' declare_nr fun _ => ?_
      simp only [hens, List.forIn_nil, pure_bind]
      exact tail

/-- **A call of a predicate never signals a `return`**: the call catches its callee's `return`
(`attempt`), so only the binding of the parameters, the result and the frame can fail, and those
signal a panic or a stuck state. -/
theorem call_nr {cx : Ctx} {fn : Fn} (vs : List Val) (i : Nat)
    (hreq : fn.require = []) (hens : fn.ensure = []) (hres : fn.result = some .boolean)
    (hid : ∀ q ∈ fn.params, q.ty.idConf = true) :
    Hoare PT (callFn cx i fn vs) (fun _ => PT) NR := by
  cases i with
  | zero => rw [callFn]; exact Hoare.throw' fun _ _ _ h => by cases h
  | succ i =>
  have hh : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [List.any_eq_true, Bool.and_eq_true] at hc
    obtain ⟨q, hq, -, hh⟩ := hc
    rw [idConf_noHandle _ (hid q hq)] at hh
    cases hh
  rw [callFn_eq_none cx i fn vs hh]
  have hframe : Hoare PT (frameCall (callInner cx i fn vs)) (fun _ => PT) NR := by
    refine Hoare.frameCall' (fun s _ _ => ?_) (fun _ _ _ u h => by cases h)
    refine Hoare.pre ?_ (fun _ _ => trivial)
    unfold callInner
    refine Hoare.bind' (bindParams_nr hid vs) fun _ => ?_
    simp only [hreq, List.forIn_nil, pure_bind]
    refine Hoare.bind' (R := fun _ _ => True) (Hoare.attempt' (Q := fun _ _ => True) hoare_triv) fun r => ?_
    cases r with
    | ok u =>
        cases u
        dsimp only
        split
        all_goals first
          | exact Hoare.bind' (R := fun _ _ => False) nr_stuck' fun _ _ h => h.elim
          | (rename_i ht; rw [hres] at ht; cases ht)
    | error e =>
        cases e with
        | ret v =>
            dsimp only
            split
            · rename_i t ht
              rw [hres] at ht
              cases ht
              refine Hoare.bind' (conform_idnr .boolean rfl v) fun w => ?_
              rw [checkPos_id (t := .boolean) rfl, pure_bind]
              exact endPhase_nr hens (some w)
            · rename_i ht
              rw [hres] at ht
              cases ht
        | exit => exact nr_stuck'
        | next => exact nr_stuck'
        | panic p => exact Hoare.throw' fun _ _ _ h => by cases h
        | fatal => exact Hoare.throw' fun _ _ _ h => by cases h
        | stuck m => exact Hoare.throw' fun _ _ _ h => by cases h
        | fuel => exact Hoare.throw' fun _ _ _ h => by cases h
  split
  · exact Hoare.bind' (R := fun _ _ => False) nr_stuck' fun _ _ h => h.elim
  · exact hframe

/-! ### What the flat reading says -/

theorem flatX_val {κ : String → List Expr → Option Expr} {ps : List String} {v : Val} {r : Expr}
    (h : flatX κ ps (.val v) = some r) : r = .val v := by
  cases v <;> simp [flatX] at h <;> exact h.symm

theorem flatX_var {κ : String → List Expr → Option Expr} {ps : List String} {x : String} {r : Expr}
    (h : flatX κ ps (.var x) = some r) : r = .var x ∧ x ∈ ps := by
  simp only [flatX] at h
  split at h
  · rename_i hx
    cases h
    exact ⟨rfl, List.contains_iff_mem.mp hx⟩
  · cases h

theorem flatX_field {κ : String → List Expr → Option Expr} {ps : List String} {e : Expr} {f : String}
    {r : Expr} (h : flatX κ ps (.field e f) = some r) :
    ∃ a, flatX κ ps e = some a ∧ r = .field a f := by
  simp only [flatX] at h
  cases hq : flatX κ ps e with
  | none => rw [hq] at h; simp at h
  | some a => rw [hq] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨a, rfl, h.symm⟩

theorem flatX_prim1 {κ : String → List Expr → Option Expr} {ps : List String} {op : Prim} {a : Expr}
    {r : Expr} (h : flatX κ ps (.prim op [a]) = some r) :
    ∃ a', flatX κ ps a = some a' ∧ r = .prim op [a'] := by
  simp only [flatX] at h
  split at h
  · cases hq : flatX κ ps a with
    | none => rw [hq] at h; simp at h
    | some a' => rw [hq] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨a', rfl, h.symm⟩
  · cases h

theorem flatX_prim2 {κ : String → List Expr → Option Expr} {ps : List String} {op : Prim} {a b : Expr}
    {r : Expr} (h : flatX κ ps (.prim op [a, b]) = some r) :
    ∃ a' b', flatX κ ps a = some a' ∧ flatX κ ps b = some b' ∧ r = .prim op [a', b'] := by
  simp only [flatX] at h
  split at h
  · cases hq : flatX κ ps a with
    | none => rw [hq] at h; simp at h
    | some a' =>
      rw [hq] at h
      cases hq2 : flatX κ ps b with
      | none => rw [hq2] at h; simp at h
      | some b' =>
        rw [hq2] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        exact ⟨a', b', rfl, rfl, h.symm⟩
  · cases h

theorem flatX_call {κ : String → List Expr → Option Expr} {ps : List String} {g : String}
    {args : List Expr} {r : Expr} (h : flatX κ ps (.call g args) = some r) :
    (∀ a ∈ args, isPath ps.contains a = true) ∧ κ g args = some r := by
  simp only [flatX] at h
  split at h
  · rename_i hall
    exact ⟨fun a ha => List.all_eq_true.mp hall a ha, h⟩
  · cases h

theorem predHdr_spec {fn : Fn} {nested : Bool} {c : Expr} (h : predHdr fn nested = some c) :
    fn.body = [.ret c] ∧ fn.result = some .boolean ∧ fn.require = [] ∧
      (nested = true → fn.ensure = []) ∧ ∀ q ∈ fn.params, q.ty.idConf = true := by
  unfold predHdr at h
  split at h
  · rename_i c' hb hr
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, Bool.not_eq_true',
        List.all_eq_true] at hc
      obtain ⟨⟨hreq, hens⟩, hid⟩ := hc
      refine ⟨hb, hr, hreq, fun hn => ?_, hid⟩
      rcases hens with h1 | h1
      · rw [hn] at h1; cases h1
      · first | exact h1 | exact List.isEmpty_iff.mp h1
    · cases h
  · cases h

theorem callK_spec {p : Program} {d : Nat} {nested : Bool} {g : String} {args : List Expr} {e : Expr}
    (h : callK p d nested g args = some e) :
    ∃ d' fn c b, d = d' + 1 ∧ p.fns.find? (·.name == g) = some fn ∧ predHdr fn nested = some c ∧
      fn.params.length = args.length ∧
      flatX (callK p d' true) (fn.params.map (·.name)) c = some b ∧
      e = substE ((fn.params.map (·.name)).zip args) b := by
  cases d with
  | zero => simp [callK] at h
  | succ d' =>
    simp only [callK] at h
    cases hf : p.fns.find? (·.name == g) with
    | none => rw [hf] at h; simp at h
    | some fn =>
      rw [hf] at h
      simp only [Option.bind_some] at h
      cases hh : predHdr fn nested with
      | none => rw [hh] at h; simp at h
      | some c =>
        rw [hh] at h
        simp only [Option.bind_some] at h
        split at h
        · rename_i hl
          cases hb : flatX (callK p d' true) (fn.params.map (·.name)) c with
          | none => rw [hb] at h; simp at h
          | some b =>
            rw [hb] at h
            simp only [Option.map_some, Option.some.injEq] at h
            exact ⟨d', fn, c, b, rfl, (by first | exact hf | rfl), hh, hl, hb, h.symm⟩
        · cases h

/-- **A condition of the fragment with calls never signals a `return`** (finding #1340). -/
theorem flat_nr {cx : Ctx} : ∀ (n d : Nat) (ps : List String) (c e : Expr),
    flatX (callK cx.prog d true) ps c = some e → Hoare PT (evalExpr cx n c) (fun _ => PT) NR := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro d ps c e hfl
  cases n with
  | zero => rw [evalExpr]; exact Hoare.throw' fun _ _ _ h => by cases h
  | succ k =>
  have fuel : ∀ {β : Type}, Hoare PT (throw .fuel : M β) (fun _ => PT) NR :=
    Hoare.throw' fun _ _ _ h => by cases h
  have one : ∀ a a', flatX (callK cx.prog d true) ps a = some a' →
      Hoare PT (evalArgs cx k [a]) (fun _ => PT) NR := by
    intro a a' ha
    cases k with
    | zero => rw [evalArgs]; exact fuel
    | succ j =>
        rw [evalArgs]
        exact Hoare.bind' (ih j (by omega) d ps a a' ha) fun _ =>
          Hoare.bind' (evalArgs_nil_nr j) fun _ => Hoare.pure' fun _ _ => trivial
  have two : ∀ a a' b b', flatX (callK cx.prog d true) ps a = some a' →
      flatX (callK cx.prog d true) ps b = some b' →
      Hoare PT (evalArgs cx k [a, b]) (fun _ => PT) NR := by
    intro a a' b b' ha hb
    cases k with
    | zero => rw [evalArgs]; exact fuel
    | succ j =>
        rw [evalArgs]
        refine Hoare.bind' (ih j (by omega) d ps a a' ha) fun _ =>
          Hoare.bind' (R := fun _ _ => True) ?_ fun _ => Hoare.pure' fun _ _ => trivial
        cases j with
        | zero => rw [evalArgs]; exact fuel
        | succ i =>
            rw [evalArgs]
            exact Hoare.bind' (ih i (by omega) d ps b b' hb) fun _ =>
              Hoare.bind' (evalArgs_nil_nr i) fun _ => Hoare.pure' fun _ _ => trivial
  cases c with
  | val v =>
      have hv : evalExpr cx (k + 1) (.val v) =
          (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
      rw [hv]
      split
      · exact Hoare.pure' fun _ _ => trivial
      · exact Hoare.raise' fun _ _ _ h => by cases h
  | var x => rw [evalExpr]; exact readVar_nr
  | field e' f =>
      obtain ⟨a, ha, -⟩ := flatX_field hfl
      rw [evalExpr]
      refine Hoare.bind' (ih k (by omega) d ps e' a ha) fun v => ?_
      split
      · split
        · exact Hoare.pure' fun _ _ => trivial
        · exact nr_stuck'
      · exact nr_stuck'
  | prim op args =>
      match args, hfl with
      | [a], hfl =>
          obtain ⟨a', ha, -⟩ := flatX_prim1 hfl
          rw [evalExpr_prim_gen (by simp)]
          exact Hoare.bind' (one a a' ha) fun _ => evalPrim_nr
      | [a, b], hfl =>
          obtain ⟨a', b', ha, hb, -⟩ := flatX_prim2 hfl
          by_cases hab : op = .and ∨ op = .or
          · rcases hab with rfl | rfl <;> (rw [evalExpr]) <;>
              refine Hoare.bind' (ih k (by omega) d ps a a' ha) fun v => ?_ <;>
              split <;> first
                | exact Hoare.pure' fun _ _ => trivial
                | exact ih k (by omega) d ps b b' hb
                | exact nr_stuck'
          · rw [evalExpr_prim_gen (by simp [hab])]
            exact Hoare.bind' (two a a' b b' ha hb) fun _ => evalPrim_nr
      | [], hfl => simp [flatX] at hfl
      | _ :: _ :: _ :: _, hfl => simp [flatX] at hfl
  | call g args =>
      obtain ⟨hpaths, hκ⟩ := flatX_call hfl
      obtain ⟨d', fn, c', b, rfl, hfind, hhdr, hlen, hb, he⟩ := callK_spec hκ
      obtain ⟨hbody, hres, hreq, hens, hid⟩ := predHdr_spec hhdr
      have hff : findFn cx g = pure fn := by unfold findFn; rw [hfind]
      rw [evalExpr, hff, pure_bind]
      split
      · exact Hoare.bind' (R := fun _ _ => False) nr_stuck' fun _ _ h => h.elim
      · refine Hoare.bind' (args_nr args hpaths k) fun vs => ?_
        refine Hoare.bind' (call_nr vs k hreq (hens rfl) hres hid) fun rp => ?_
        obtain ⟨r, fin⟩ := rp
        cases r with
        | none => exact nr_stuck'
        | some v => exact Hoare.pure' fun _ _ => trivial
  | record _ _ => simp [flatX] at hfl
  | inject _ _ => simp [flatX] at hfl
  | callValue _ _ _ _ => simp [flatX] at hfl
  | gateway _ _ => simp [flatX] at hfl
  | «opaque» _ _ _ _ _ _ _ _ _ => simp [flatX] at hfl

/-! ### The evaluation of the call-free fragment, as a relation -/

/-- `c` of the call-free fragment evaluates to `w` over the valuation `look` of its variables
(the relation the interpreter's run of `c` has, whatever the fuel and the state beyond the
frame). -/
inductive FV (look : String → Option Val) : Expr → Val → Prop
  | val (v : Val) : v.fitsB = true → FV look (.val v) v
  | var (x : String) (v : Val) : look x = some v → FV look (.var x) v
  | field (e : Expr) (f nm : String) (fvs : List (String × Val)) (w : Val) :
      FV look e (.record nm fvs) → fvs.lookup f = some w → FV look (.field e f) w
  | prim1 (op : Prim) (a : Expr) (va w : Val) : op ≠ .and → op ≠ .or → FV look a va →
      (∃ s s', (ExceptT.run (evalPrim op [va])).run s = (.ok w, s')) → FV look (.prim op [a]) w
  | prim2 (op : Prim) (a b : Expr) (va vb w : Val) : op ≠ .and → op ≠ .or → FV look a va →
      FV look b vb → (∃ s s', (ExceptT.run (evalPrim op [va, vb])).run s = (.ok w, s')) →
      FV look (.prim op [a, b]) w
  | andF (a b : Expr) : FV look a (.bool false) → FV look (.prim .and [a, b]) (.bool false)
  | andT (a b : Expr) (w : Val) : FV look a (.bool true) → FV look b w → FV look (.prim .and [a, b]) w
  | orT (a b : Expr) : FV look a (.bool true) → FV look (.prim .or [a, b]) (.bool true)
  | orF (a b : Expr) (w : Val) : FV look a (.bool false) → FV look b w → FV look (.prim .or [a, b]) w

/-- A valuation that gives more is as good. -/
theorem FV.mono {look look' : String → Option Val} (hl : ∀ x v, look x = some v → look' x = some v)
    {c : Expr} {w : Val} (h : FV look c w) : FV look' c w := by
  induction h with
  | val v hf => exact .val v hf
  | var x v hx => exact .var x v (hl _ _ hx)
  | field e f nm fvs w _ hf ih => exact .field e f nm fvs w ih hf
  | prim1 op a va w h1 h2 _ hp ih => exact .prim1 op a va w h1 h2 ih hp
  | prim2 op a b va vb w h1 h2 _ _ hp iha ihb => exact .prim2 op a b va vb w h1 h2 iha ihb hp
  | andF a b _ ih => exact .andF a b ih
  | andT a b w _ _ iha ihb => exact .andT a b w iha ihb
  | orT a b _ ih => exact .orT a b ih
  | orF a b w _ _ iha ihb => exact .orF a b w iha ihb

/-- A variable read through the substitution `σ` reads what `σ` puts for it: the evaluation of
the fragment over the parameters gives that of the substituted condition over the arguments. -/
theorem FV.subst {look look' : String → Option Val} {σ : List (String × Expr)}
    (hσ : ∀ x v, look x = some v → ∃ ex, σ.lookup x = some ex ∧ FV look' ex v)
    {c : Expr} {w : Val} (h : FV look c w) : FV look' (substE σ c) w := by
  induction h with
  | val v hf => simpa only [substE] using FV.val (look := look') v hf
  | var x v hx =>
      obtain ⟨ex, hex, hf⟩ := hσ _ _ hx
      simp only [substE, hex, Option.getD_some]
      exact hf
  | field e f nm fvs w _ hf ih => exact .field _ f nm fvs w ih hf
  | prim1 op a va w h1 h2 _ hp ih =>
      simp only [substE]; exact .prim1 op _ va w h1 h2 ih hp
  | prim2 op a b va vb w h1 h2 _ _ hp iha ihb =>
      simp only [substE]; exact .prim2 op _ _ va vb w h1 h2 iha ihb hp
  | andF a b _ ih => simp only [substE]; exact .andF _ _ ih
  | andT a b w _ _ iha ihb => simp only [substE]; exact .andT _ _ w iha ihb
  | orT a b _ ih => simp only [substE]; exact .orT _ _ ih
  | orF a b w _ _ iha ihb => simp only [substE]; exact .orF _ _ w iha ihb

/-- The fuel that suffices to run a reading. -/
def fdep : Expr → Nat
  | .field e _ => fdep e + 1
  | .prim _ [a] => fdep a + 2
  | .prim _ [a, b] => max (fdep a + 2) (fdep b + 3)
  | _ => 1

theorem fdep_pos (c : Expr) : 1 ≤ fdep c := by
  unfold fdep
  split <;> omega

theorem evalArgs_nil_run {cx : Ctx} {j : Nat} (hj : 1 ≤ j) (t : St) :
    (ExceptT.run (evalArgs cx j [])).run t = (.ok [], t) := by
  cases j with
  | zero => omega
  | succ j => rw [evalArgs] <;> first | rfl | omega

/-- **A reading evaluates**: with fuel enough, from any state whose frame holds the values the
valuation gives, a reading `FV look c w` runs to `w` and changes nothing. -/
theorem FV.eval {cx : Ctx} {look : String → Option Val} {c : Expr} {w : Val} (h : FV look c w) :
    ∀ n, fdep c ≤ n → ∀ s : St, (∀ x v, look x = some v → (s.env.lookup x).bind (·.val) = some v) →
      (ExceptT.run (evalExpr cx n c)).run s = (.ok w, s) := by
  induction h with
  | val v hf =>
      intro n hn s hs
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := fdep_pos (.val v); omega⟩
      have hv : evalExpr cx (k + 1) (.val v) =
          (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
      rw [hv, if_pos hf]; rfl
  | var x v hx =>
      intro n hn s hs
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := fdep_pos (.var x); omega⟩
      rw [evalExpr]
      exact readVar_of (hs x v hx)
  | field e f nm fvs w _ hf ih =>
      intro n hn s hs
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := fdep_pos e; simp only [fdep] at hn; omega⟩
      have hk : fdep e ≤ k := by simp only [fdep] at hn; omega
      rw [evalExpr]
      refine bind_ok_of' (ih k hk s hs) ?_
      simp only [hf]
      rfl
  | prim1 op a va w h1 h2 _ hp ih =>
      intro n hn s hs
      simp only [fdep] at hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
      rw [evalExpr_prim h1 h2]
      have hpos := fdep_pos a
      obtain ⟨s0, s1, hp0⟩ := hp
      refine bind_ok_of' (a := [va]) (s1 := s) ?_ (evalPrim_ok_at hp0 s)
      rw [evalArgs]
      exact bind_ok_of' (ih j (by omega) s hs) (bind_ok_of' (evalArgs_nil_run (by omega) s) rfl)
  | prim2 op a b va vb w h1 h2 _ _ hp iha ihb =>
      intro n hn s hs
      simp only [fdep] at hn
      have hpa := fdep_pos a
      have hpb := fdep_pos b
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 := ⟨n - 3, by omega⟩
      rw [evalExpr_prim h1 h2]
      obtain ⟨s0, s1, hp0⟩ := hp
      refine bind_ok_of' (a := [va, vb]) (s1 := s) ?_ (evalPrim_ok_at hp0 s)
      rw [evalArgs]
      refine bind_ok_of' (iha (i + 1) (by omega) s hs) (bind_ok_of' (a := [vb]) (s1 := s) ?_ rfl)
      rw [evalArgs]
      exact bind_ok_of' (ihb i (by omega) s hs) (bind_ok_of' (evalArgs_nil_run (by omega) s) rfl)
  | andF a b _ ih =>
      intro n hn s hs
      simp only [fdep] at hn
      have hpa := fdep_pos a
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [evalExpr]
      exact bind_ok_of' (ih k (by omega) s hs) rfl
  | andT a b w _ _ iha ihb =>
      intro n hn s hs
      simp only [fdep] at hn
      have hpa := fdep_pos a
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [evalExpr]
      exact bind_ok_of' (iha k (by omega) s hs) (ihb k (by omega) s hs)
  | orT a b _ ih =>
      intro n hn s hs
      simp only [fdep] at hn
      have hpa := fdep_pos a
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [evalExpr]
      exact bind_ok_of' (ih k (by omega) s hs) rfl
  | orF a b w _ _ iha ihb =>
      intro n hn s hs
      simp only [fdep] at hn
      have hpa := fdep_pos a
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [evalExpr]
      exact bind_ok_of' (iha k (by omega) s hs) (ihb k (by omega) s hs)

/-! ### Evaluating a path, and a call of a predicate -/

/-- The value of a variable in a frame. -/
def lkE (env : List (String × Binding)) (x : String) : Option Val := (env.lookup x).bind (·.val)

/-- **A path evaluates by reading the frame** and changes nothing. -/
theorem path_FV {cx : Ctx} {ok : String → Bool} : ∀ (c : Expr), isPath ok c = true →
    ∀ (n : Nat) (s s' : St) (w : Val), (ExceptT.run (evalExpr cx n c)).run s = (.ok w, s') →
      s' = s ∧ FV (lkE s.env) c w
  | .var x, _, n, s, s', w, h => by
      cases n with
      | zero => rw [evalExpr] at h; cases h
      | succ k =>
          rw [evalExpr] at h
          obtain ⟨rfl, hv⟩ := readVar_okv h
          exact ⟨rfl, .var x w hv⟩
  | .field e f, hp, n, s, s', w, h => by
      have he : isPath ok e = true := by simpa [isPath] using hp
      cases n with
      | zero => rw [evalExpr] at h; cases h
      | succ k =>
          rw [evalExpr] at h
          obtain ⟨v, s1, h1, h2⟩ := bind_ok h
          obtain ⟨rfl, hf⟩ := path_FV e he k s s1 v h1
          cases v with
          | record nm fvs =>
              simp only at h2
              split at h2
              · rename_i u hu
                cases h2
                exact ⟨rfl, .field e f nm fvs _ hf hu⟩
              · cases h2
          | _ => cases h2
  | .val v, _, n, s, s', w, h => by
      cases n with
      | zero => rw [evalExpr] at h; cases h
      | succ k =>
          have hv : evalExpr cx (k + 1) (.val v) =
              (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
          rw [hv] at h
          split at h
          · rename_i hb; cases h; exact ⟨rfl, .val _ hb⟩
          · cases h
  | .prim _ _, hp, _, _, _, _, _ | .record _ _, hp, _, _, _, _, _
  | .inject _ _, hp, _, _, _, _, _ | .call _ _, hp, _, _, _, _, _
  | .callValue _ _ _ _, hp, _, _, _, _, _ | .gateway _ _, hp, _, _, _, _, _
  | .opaque .., hp, _, _, _, _, _ => by simp [isPath] at hp

/-- The arguments of a call that are paths evaluate to their values, changing nothing. -/
theorem args_run {cx : Ctx} {ok : String → Bool} : ∀ (args : List Expr),
    (∀ a ∈ args, isPath ok a = true) → ∀ (n : Nat) (s s' : St) (vs : List Val),
      (ExceptT.run (evalArgs cx n args)).run s = (.ok vs, s') →
      s' = s ∧ All2 (FV (lkE s.env)) args vs
  | [], _, n, s, s', vs, h => by
      obtain ⟨rfl, rfl⟩ := RelDom.evalArgs_nil_ok h
      exact ⟨rfl, .nil⟩
  | a :: as, hp, n, s, s', vs, h => by
      obtain ⟨j, rfl, va, vs', s1, hA, hR, rfl⟩ := RelDom.evalArgs_cons_ok h
      obtain ⟨rfl, hf⟩ := path_FV a (hp a (.head _)) j s s1 va hA
      obtain ⟨rfl, hall⟩ := args_run as (fun b hb => hp b (.tail _ hb)) j _ s' vs' hR
      exact ⟨rfl, .cons hf hall⟩

theorem all2_length {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β},
    All2 R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [all2_length h]

theorem all2_of_mem_zip {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β},
    All2 R as bs → ∀ {a b}, (a, b) ∈ as.zip bs → R a b
  | _, _, .nil, _, _, h => by cases h
  | _, _, .cons r rs, _, _, h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact r
      · exact all2_of_mem_zip rs h

/-- The agreement of a valuation with a frame on the variables `ok` accepts. -/
def AgreeB (ok : String → Bool) (env : List (String × Binding)) (look : String → Option Val) : Prop :=
  ∀ x, ok x = true → ∀ v, lkE env x = some v → look x = some v

/-- A path read from a frame is read from any valuation that agrees with the frame on the
variables of the path. -/
theorem path_mono {ok : String → Bool} {env : List (String × Binding)} {look : String → Option Val}
    (hag : AgreeB ok env look) : ∀ (a : Expr), isPath ok a = true → ∀ v, FV (lkE env) a v → FV look a v
  | .var x, hp, v, h => by
      cases h with
      | var _ _ hx => exact .var x v (hag x (by simpa [isPath] using hp) v hx)
  | .field e f, hp, v, h => by
      have he : isPath ok e = true := by simpa [isPath] using hp
      cases h with
      | field _ _ nm fvs _ h1 h2 => exact .field e f nm fvs v (path_mono hag e he _ h1) h2
  | .val v, _, w, h => by
      cases h with
      | val _ hf => exact .val _ hf
  | .prim _ _, hp, _, _ | .record _ _, hp, _, _ | .inject _ _, hp, _, _
  | .call _ _, hp, _, _ | .callValue _ _ _ _, hp, _, _ | .gateway _ _, hp, _, _
  | .opaque .., hp, _, _ => by simp [isPath] at hp

/-- A parameter bound to the value its argument has: lookup in the zipped lists. -/
theorem zip_lookup_mem : ∀ (ps : List Param) (vs : List Val) (x : String) (v : Val),
    ((ps.map (·.name)).zip vs).lookup x = some v → ∃ q, q ∈ ps ∧ q.name = x ∧ (q, v) ∈ ps.zip vs
  | [], _, _, _, h => by simp at h
  | q :: ps, [], _, _, h => by simp at h
  | q :: ps, w :: vs, x, v, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h
      split at h
      · rename_i hq
        cases h
        exact ⟨q, .head _, by simp at hq; exact hq.symm, by simp⟩
      · obtain ⟨q', hq', hn, hm⟩ := zip_lookup_mem ps vs x v h
        exact ⟨q', .tail _ hq', hn, by simp [hm]⟩

theorem zip_lookup_some : ∀ (ns : List String) (vs : List Val) (x : String), x ∈ ns → ns.length = vs.length →
    ∃ v, (ns.zip vs).lookup x = some v
  | [], _, _, h, _ => by cases h
  | n :: ns, [], _, _, hl => by simp at hl
  | n :: ns, w :: vs, x, hx, hl => by
      simp only [List.zip_cons_cons, List.lookup_cons]
      by_cases hn : (x == n) = true
      · simp [hn]
      · have hn' : (x == n) = false := by simpa using hn
        have hx' : x ∈ ns := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd (by simp [h]) hn
          · exact h
        simp [hn']
        exact zip_lookup_some ns vs x hx' (by simpa using hl)

theorem zip_lookup_args : ∀ (ns : List String) (args : List Expr) (vs : List Val) (x : String) (v : Val),
    ns.length = args.length → (ns.zip vs).lookup x = some v →
    ∃ a, (ns.zip args).lookup x = some a ∧ (a, v) ∈ args.zip vs
  | [], _, _, _, _, _, h => by simp at h
  | n :: ns, [], _, _, _, hl, _ => by simp at hl
  | n :: ns, a :: args, [], _, _, _, h => by simp at h
  | n :: ns, a :: args, w :: vs, x, v, hl, h => by
      simp only [List.zip_cons_cons, List.lookup_cons] at h ⊢
      split at h
      · rename_i hn
        cases h
        exact ⟨a, by simp [hn], by simp⟩
      · rename_i hn
        obtain ⟨a', ha', hm⟩ := zip_lookup_args ns args vs x v (by simpa using hl) h
        exact ⟨a', by simp [hn, ha'], by simp [hm]⟩

/-- The body `return c`, run (finding #1340): the `return` of `c`'s value, or an abrupt completion
that is not a `return` (the body never signals one, `hnr`). -/
theorem retBody_run' {cx : Ctx} {c : Expr} (hnr : ∀ k, Hoare PT (evalExpr cx k c) (fun _ => PT) NR)
    (j : Nat) (s : St) :
    (∃ k u s'', k + 2 ≤ j ∧ (ExceptT.run (evalExpr cx k c)).run s = (.ok u, s'') ∧
        ((ExceptT.run (execBlock cx j [.ret c])).run s).1 = .error (.ret u)) ∨
      ∃ e, (∀ u, e ≠ .ret u) ∧ ((ExceptT.run (execBlock cx j [.ret c])).run s).1 = .error e := by
  cases j with
  | zero => exact .inr ⟨.fuel, fun u h => Signal.noConfusion h, rfl⟩
  | succ i =>
    rw [execBlock]
    cases i with
    | zero =>
        exact .inr ⟨.fuel, fun u h => Signal.noConfusion h, rfl⟩
    | succ k =>
      have hs : execStmt cx (k + 1) (.ret c) = (do throw (.ret (← evalExpr cx k c)) : M Unit) := by
        rw [execStmt]
      rw [hs]
      have hnr' := hnr k s trivial
      generalize hq : (ExceptT.run (evalExpr cx k c)).run s = q at hnr'
      obtain ⟨r, s1⟩ := q
      cases r with
      | ok u =>
          refine .inl ⟨k, u, s1, by omega, hq, ?_⟩
          simp only [ExceptT.run_bind, StateT.run_bind, hq]
          rfl
      | error e =>
          refine .inr ⟨e, hnr', ?_⟩
          simp only [ExceptT.run_bind, StateT.run_bind, hq]
          rfl

/-- **What a call of a predicate that yields a value ran** (finding #803, #1340): a call whose
callee has the shape of a predicate evaluated its arguments, bound each parameter to its argument
unchanged (R-02-CONV-2), and returned the value its body `return c` has in that frame; the call
leaves the caller's frame as it was. -/
theorem call_ok {cx : Ctx} {g : String} {args : List Expr} {fn : Fn} {c : Expr}
    (hfind : cx.prog.fns.find? (·.name == g) = some fn)
    (hbody : fn.body = [.ret c]) (hres : fn.result = some .boolean) (hreq : fn.require = [])
    (hid : ∀ q ∈ fn.params, q.ty.idConf = true)
    (hnr : ∀ k, Hoare PT (evalExpr cx k c) (fun _ => PT) NR)
    {m : Nat} {s s' : St} {w : Val}
    (h : (ExceptT.run (evalExpr cx (m + 1) (.call g args))).run s = (.ok w, s')) :
    ∃ vs s2 k s5 s'', (ExceptT.run (evalArgs cx m args)).run s = (.ok vs, s2) ∧
      (∀ qv ∈ fn.params.zip vs, (s5.env.lookup qv.1.name).bind (·.val) = some qv.2) ∧ k < m + 1 ∧
      (ExceptT.run (evalExpr cx k c)).run s5 = (.ok w, s'') ∧ s'.env = s2.env := by
  rw [evalExpr] at h
  obtain ⟨fn', s1, hf, h⟩ := bind_ok h
  unfold findFn at hf
  rw [hfind] at hf
  cases hf
  split at h
  · obtain ⟨_, _, h0, _⟩ := bind_ok h
    cases h0
  obtain ⟨vs, s2, hargs, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨rp, s3, hcall, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨r, fin⟩ := rp
  try simp only at h
  split at h
  · rename_i v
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
    obtain ⟨s4, hq⟩ := fst_ok hA
    have hsnd := congrArg Prod.snd hcall
    unfold callInner at hq
    obtain ⟨_, s5, hbp, h1⟩ := bind_ok hq
    rw [bindParams_eq'] at hbp
    obtain ⟨_, s5', hfor, hpu⟩ := bind_ok hbp
    cases hpu
    obtain ⟨hkeep, hpar⟩ := bp_lookup (fn.params.zip vs) _ _ _
      (fun qv hm => hid qv.1 (List.of_mem_zip hm).1) hfor
    rw [hreq] at h1
    obtain ⟨_, s6, hrq, h2⟩ := bind_ok h1
    simp only [List.forIn_nil] at hrq
    cases hrq
    obtain ⟨ex, s7, hat, h3⟩ := bind_ok h2
    rw [attempt_run'] at hat
    rw [hbody] at hat
    have hat1 := congrArg Prod.fst hat
    try simp only at hat1
    rcases retBody_run' hnr j s5 with ⟨k, u, s'', hk2, hev, hex⟩ | ⟨e, hne, hex⟩
    · rw [hex] at hat1
      cases hat1
      simp only [hres] at h3
      obtain ⟨v', s9, hcf, h5⟩ := bind_ok h3
      have hv' := conform_scalar (t := .boolean) rfl hcf
      subst hv'
      rw [checkPos_id (t := .boolean) rfl] at h5
      obtain ⟨_, _, _, h6⟩ := bind_ok h5
      obtain ⟨r1, _, hp1, h7⟩ := bind_ok h6
      cases hp1
      try simp only at h7
      obtain ⟨_, _, _, h8⟩ := bind_ok h7
      obtain ⟨_, _, _, h9⟩ := bind_ok h8
      obtain ⟨_, _, _, h10⟩ := bind_ok h9
      cases h10
      refine ⟨vs, s2, k, s5, s'', hargs, hpar, by omega, hev, ?_⟩
      simp only at hsnd
      first | exact (congrArg St.env hsnd).symm | (rw [← hsnd]) | skip
    · rw [hex] at hat1
      cases hat1
      cases e with
      | ret u => exact absurd rfl (hne u)
      | exit => simp only at h3; obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0
      | next => simp only at h3; obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0
      | _ => simp only at h3; obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0
  · cases h

/-! ### The reading of a condition with calls holds of its value (finding #1340) -/

theorem evalPrim_ok_state {op : Prim} {vs : List Val} {s s' : St} {w : Val}
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok w, s')) : s' = s := by
  have := evalPrim_st op vs s
  rw [h] at this
  exact this

theorem flatX_prim1_op {κ : String → List Expr → Option Expr} {ps : List String} {op : Prim} {a : Expr}
    {r : Expr} (h : flatX κ ps (.prim op [a]) = some r) : op = .neg ∨ op = .not := by
  simp only [flatX] at h
  split at h
  · rename_i hop
    simpa [Bool.or_eq_true] using hop
  · cases h

/-- At fuel `n`, a condition of the fragment (calls of predicates to the depth `d` included) that
yields `w` leaves the frame as it was, and its flat reading evaluates to `w` over any valuation
agreeing with the frame on the variables the fragment reads. -/
def SoundA (cx : Ctx) (n : Nat) : Prop :=
  ∀ (d : Nat) (ps : List String) (c e : Expr), flatX (callK cx.prog d true) ps c = some e →
    ∀ (s : St) (w : Val) (s' : St), (ExceptT.run (evalExpr cx n c)).run s = (.ok w, s') →
      s'.env = s.env ∧ ∀ look, AgreeB ps.contains s.env look → FV look e w

/-- The same of a call of a predicate whose arguments are paths over the variables `ok` accepts. -/
def SoundB (cx : Ctx) (n : Nat) : Prop :=
  ∀ (d : Nat) (nested : Bool) (ok : String → Bool) (g : String) (args : List Expr) (e : Expr),
    (∀ a ∈ args, isPath ok a = true) → callK cx.prog d nested g args = some e →
    ∀ (s : St) (w : Val) (s' : St), (ExceptT.run (evalExpr cx n (.call g args))).run s = (.ok w, s') →
      s'.env = s.env ∧ ∀ look, AgreeB ok s.env look → FV look e w

theorem sound_B {cx : Ctx} (n : Nat) (ih : ∀ k < n, SoundA cx k) : SoundB cx n := by
  intro d nested ok g args e hpaths hκ s w s' h
  obtain ⟨d', fn, c, b, rfl, hfind, hhdr, hlen, hb, he⟩ := callK_spec hκ
  obtain ⟨hbody, hres, hreq, -, hid⟩ := predHdr_spec hhdr
  cases n with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
  obtain ⟨vs, s2, k, s5, s'', hargs, hpar, hk, hev, hs3⟩ :=
    call_ok hfind hbody hres hreq hid (fun k => flat_nr k d' _ c b hb) h
  obtain ⟨hs2, hall⟩ := args_run args hpaths m s s2 vs hargs
  subst hs2
  obtain ⟨hs5, hfv⟩ := ih k hk d' _ c b hb s5 w s'' hev
  refine ⟨hs3, fun look hag => ?_⟩
  have hlenv : (fn.params.map (·.name)).length = vs.length := by
    rw [List.length_map, hlen]; exact all2_length hall
  rw [he]
  have hag_c : AgreeB (fn.params.map (·.name)).contains s5.env
      (fun x => ((fn.params.map (·.name)).zip vs).lookup x) := by
    intro x hx v hv
    have hxm : x ∈ fn.params.map (·.name) := List.contains_iff_mem.mp hx
    obtain ⟨v0, hv0⟩ := zip_lookup_some _ vs x hxm hlenv
    obtain ⟨q, hq, hqn, hm⟩ := zip_lookup_mem fn.params vs x v0 hv0
    have h0 : lkE s5.env x = some v0 := by
      have := hpar (q, v0) hm
      simp only at this
      rw [hqn] at this
      exact this
    show ((fn.params.map (·.name)).zip vs).lookup x = some v
    rw [hv0, ← Option.some.inj (hv.symm.trans h0)]
  refine FV.subst ?_ (hfv _ hag_c)
  intro x v hx
  obtain ⟨a, hxa, hmem⟩ := zip_lookup_args _ args vs x v (by simpa using hlen) hx
  exact ⟨a, hxa, path_mono hag a (hpaths a (List.of_mem_zip hmem).1) v (all2_of_mem_zip hall hmem)⟩

theorem sound_A {cx : Ctx} (n : Nat) (ih : ∀ k < n, SoundA cx k) : SoundA cx n := by
  intro d ps c e hfl s w s' h
  cases n with
  | zero => rw [evalExpr] at h; cases h
  | succ k =>
  cases c with
  | val v =>
      have hv : evalExpr cx (k + 1) (.val v) =
          (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
      rw [hv] at h
      split at h
      · rename_i hfit
        cases h
        refine ⟨rfl, fun look _ => ?_⟩
        rw [flatX_val hfl]
        exact .val _ hfit
      · cases h
  | var x =>
      obtain ⟨rfl, hx⟩ := flatX_var hfl
      rw [evalExpr] at h
      obtain ⟨rfl, hv⟩ := readVar_okv h
      exact ⟨rfl, fun look hag => .var x w (hag x (List.contains_iff_mem.mpr hx) w hv)⟩
  | field e' f =>
      obtain ⟨a, ha, rfl⟩ := flatX_field hfl
      rw [evalExpr] at h
      obtain ⟨v, s1, h1, h2⟩ := bind_ok h
      obtain ⟨he1, hfv⟩ := ih k (by omega) d ps e' a ha s v s1 h1
      cases v with
      | record nm fvs =>
          simp only at h2
          split at h2
          · rename_i u hu
            cases h2
            exact ⟨he1, fun look hag => .field a f nm fvs _ (hfv look hag) hu⟩
          · cases h2
      | _ => cases h2
  | prim op args =>
      match args, hfl with
      | [a], hfl =>
          obtain ⟨a', ha, rfl⟩ := flatX_prim1 hfl
          have hop := flatX_prim1_op hfl
          have h1 : op ≠ .and := by rcases hop with rfl | rfl <;> simp
          have h2 : op ≠ .or := by rcases hop with rfl | rfl <;> simp
          rw [evalExpr_prim h1 h2] at h
          obtain ⟨vs, s1, hargs, hpr⟩ := bind_ok h
          obtain ⟨j, rfl, va, vs', s2, hA, hR, rfl⟩ := RelDom.evalArgs_cons_ok hargs
          obtain ⟨rfl, rfl⟩ := RelDom.evalArgs_nil_ok hR
          obtain ⟨he2, hfv⟩ := ih j (by omega) d ps a a' ha s va _ hA
          have hs := evalPrim_ok_state hpr
          refine ⟨by rw [hs]; exact he2, fun look hag => ?_⟩
          exact .prim1 op a' va w h1 h2 (hfv look hag) ⟨_, _, hpr⟩
      | [a, b], hfl =>
          obtain ⟨a', b', ha, hb, rfl⟩ := flatX_prim2 hfl
          by_cases hab : op = .and ∨ op = .or
          · rcases hab with rfl | rfl
            · rw [evalExpr] at h
              obtain ⟨va, s1, h1, h2⟩ := bind_ok h
              obtain ⟨he1, hfa⟩ := ih k (by omega) d ps a a' ha s va s1 h1
              cases va with
              | bool bv =>
                  cases bv with
                  | false =>
                      simp only at h2; cases h2
                      exact ⟨he1, fun look hag => .andF a' b' (hfa look hag)⟩
                  | true =>
                      simp only at h2
                      obtain ⟨he2, hfb⟩ := ih k (by omega) d ps b b' hb s1 w s' h2
                      exact ⟨he2.trans he1, fun look hag =>
                        .andT a' b' w (hfa look hag) (hfb look (he1 ▸ hag))⟩
              | _ => simp [stuck] at h2; cases h2
            · rw [evalExpr] at h
              obtain ⟨va, s1, h1, h2⟩ := bind_ok h
              obtain ⟨he1, hfa⟩ := ih k (by omega) d ps a a' ha s va s1 h1
              cases va with
              | bool bv =>
                  cases bv with
                  | true =>
                      simp only at h2; cases h2
                      exact ⟨he1, fun look hag => .orT a' b' (hfa look hag)⟩
                  | false =>
                      simp only at h2
                      obtain ⟨he2, hfb⟩ := ih k (by omega) d ps b b' hb s1 w s' h2
                      exact ⟨he2.trans he1, fun look hag =>
                        .orF a' b' w (hfa look hag) (hfb look (he1 ▸ hag))⟩
              | _ => simp [stuck] at h2; cases h2
          · have h1 : op ≠ .and := fun e => hab (.inl e)
            have h2 : op ≠ .or := fun e => hab (.inr e)
            rw [evalExpr_prim h1 h2] at h
            obtain ⟨vs, s1, hargs, hpr⟩ := bind_ok h
            obtain ⟨j, rfl, va, vs', s2, hA, hR, rfl⟩ := RelDom.evalArgs_cons_ok hargs
            obtain ⟨j', hj, vb, vs'', s3, hB, hR', rfl⟩ := RelDom.evalArgs_cons_ok hR
            obtain ⟨rfl, rfl⟩ := RelDom.evalArgs_nil_ok hR'
            obtain ⟨he2, hfa⟩ := ih j (by omega) d ps a a' ha s va s2 hA
            obtain ⟨he3, hfb⟩ := ih j' (by omega) d ps b b' hb s2 vb _ hB
            have hs := evalPrim_ok_state hpr
            refine ⟨by rw [hs]; exact he3.trans he2, fun look hag => ?_⟩
            exact .prim2 op a' b' va vb w h1 h2 (hfa look hag) (hfb look (he2 ▸ hag)) ⟨_, _, hpr⟩
      | [], hfl => simp [flatX] at hfl
      | _ :: _ :: _ :: _, hfl => simp [flatX] at hfl
  | call g args =>
      obtain ⟨hpaths, hκ⟩ := flatX_call hfl
      exact sound_B (k + 1) ih d true ps.contains g args e hpaths hκ s w s' h
  | record _ _ => simp [flatX] at hfl
  | inject _ _ => simp [flatX] at hfl
  | callValue _ _ _ _ => simp [flatX] at hfl
  | gateway _ _ => simp [flatX] at hfl
  | «opaque» _ _ _ _ _ _ _ _ _ => simp [flatX] at hfl

theorem flat_sound {cx : Ctx} (n : Nat) : SoundA cx n :=
  Nat.strongRecOn n fun n ih => sound_A n ih

theorem callK_sound {cx : Ctx} (n : Nat) : SoundB cx n :=
  sound_B n fun k _ => flat_sound k

/-- **Expanding a predicate call is sound** (findings #803, #1340). A condition that evaluates to a
value: its expansion evaluates to that value from the same state. -/
theorem expandC1_run {cx : Ctx} {p : Program} (hp : p = cx.prog) {n : Nat} {c : Expr} {s s' : St}
    {w : Val} (h : (ExceptT.run (evalExpr cx n c)).run s = (.ok w, s')) :
    ∃ n' s'', (ExceptT.run (evalExpr cx n' (expandC1 p c))).run s = (.ok w, s'') := by
  subst hp
  unfold expandC1
  split
  · rename_i g args
    split
    · rename_i hall
      cases hk : callK cx.prog predDepth false g args with
      | none => exact ⟨n, s', h⟩
      | some e =>
          obtain ⟨-, hfv⟩ := callK_sound n predDepth false (fun _ => true) g args e
            (fun a ha => List.all_eq_true.mp hall a ha) hk s w s' h
          have hfe := (hfv (lkE s.env) (fun x _ v hv => hv))
          exact ⟨fdep e, s, FV.eval hfe _ (Nat.le_refl _) s (fun x v hx => hx)⟩
    · exact ⟨n, s', h⟩
  · exact ⟨n, s', h⟩

theorem expandC1_evals {cx : Ctx} {p : Program} (hp : p = cx.prog) {env : List (String × Binding)}
    {c : Expr} {w : Val} (h : Evals cx env c w) : Evals cx env (expandC1 p c) w := by
  obtain ⟨m, s1, s2, he, hr⟩ := h
  obtain ⟨n', s'', h'⟩ := expandC1_run hp hr
  exact ⟨n', s1, s'', he, h'⟩

/-@@NEW@@-/

end Core.Proof
