/-
Featherweight Brava — path conditions are sound (towards T7).

`refine st c b` assumes that `c` evaluates to `b`. If the abstract state
covers the frame and `c` does evaluate to `b`, then `refine` gives a state
that still covers the frame: a path the analysis drops (`none`) is one no run
takes. Corollaries: `proven st c` means `c` never evaluates to `false`
(obligation 4: `require`, `ensure`, invariants), and `assumeAll` / `acheckAll`
are sound.
-/
import Featherweight.FitsRun

namespace Core

open Core.Proof

/-! ## What a narrowing interval says of a value -/

/-- The value's number lies in `i`; a value with no number (a float, a
string, a record, …) is narrowed only by an interval with no ends. -/
def NumIn (i : Itv) : Val → Prop
  | .int n => i.mem n
  | .dec u _ => i.mem u
  | _ => i.lo = none ∧ i.hi = none

theorem numIn_top : ∀ w, NumIn Itv.top w
  | .int n => Itv.mem_top n
  | .dec u _ => Itv.mem_top u
  | .flt .. | .bool _ | .lit .. | .record .. | .tagged .. | .none | .some _
  | .list _ | .set _ | .map _ | .closure .. | .iter .. | .handle _ => ⟨rfl, rfl⟩

/-- What an abstraction knows of a value's number. -/
theorem conc_numIn {a : AVal} {w : Val} (h : Conc a w) : NumIn a.itv w := by
  cases h with
  | int hm => exact hm
  | dec _ hm => exact hm
  | flt _ _ h1 h2 => exact ⟨h1, h2⟩
  | ofTy ht =>
      cases ht with
      | range h1 h2 _ => exact Itv.mem_range h1 h2
      | _ => exact numIn_top _
  | _ => exact numIn_top _

theorem isEmpty_false_of_mem {i : Itv} {x : Int} (h : i.mem x) : i.isEmpty = false := by
  cases he : i.isEmpty
  · rfl
  · exact absurd h (Itv.not_mem_of_isEmpty he)

theorem isEmpty_false_of_none {i : Itv} (h : i.lo = none) : i.isEmpty = false := by
  simp [Itv.isEmpty, h]

theorem meet_none {a b : Itv} (ha : a.lo = none ∧ a.hi = none) (hb : b.lo = none ∧ b.hi = none) :
    (a.meet b).lo = none ∧ (a.meet b).hi = none := by
  simp [Itv.meet, ha.1, ha.2, hb.1, hb.2]

/-! ## The state's shape: names and types, positionally -/

def AState.shape (st : AState) : List (String × Ty) := st.map fun (x, t, _) => (x, t)

theorem AState.shape_set (st : AState) (x : String) (v : AVal) :
    AState.shape (AState.set st x v) = AState.shape st := by
  induction st with
  | nil => rfl
  | cons p st ih =>
      obtain ⟨y, t, w⟩ := p
      simp only [AState.set, AState.shape, List.map_cons] at ih ⊢
      split <;> simp_all

theorem lookup_map_names {β γ : Type} (l : List (String × β)) (g : String → β → γ) (y : String) :
    (l.map fun p => (p.1, g p.1 p.2)).lookup y = (l.lookup y).map (g y) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      obtain ⟨z, b⟩ := p
      simp only [List.map_cons, List.lookup_cons]
      by_cases h : y = z
      · subst h; simp
      · have : (y == z) = false := by simpa using h
        simp only [this]
        exact ih

def setG (x : String) (v : AVal) (z : String) (tw : Ty × AVal) : Ty × AVal :=
  if z == x then (tw.1, v) else tw

theorem AState.set_eq (st : AState) (x : String) (v : AVal) :
    AState.set st x v = st.map fun p => (p.1, setG x v p.1 p.2) := by
  unfold AState.set
  congr 1
  funext p
  obtain ⟨z, t, w⟩ := p
  simp only [setG]
  split <;> rfl

theorem AState.get_set_ne {st : AState} {x y : String} {v : AVal} (h : y ≠ x) :
    AState.get (AState.set st x v) y = AState.get st y := by
  have hyx : (y == x) = false := by simpa using h
  unfold AState.get
  rw [AState.set_eq, lookup_map_names st (setG x v) y]
  cases st.lookup y <;> simp [setG, hyx]

theorem AState.get_set_self (st : AState) (x : String) (v : AVal) :
    AState.get (AState.set st x v) x = v ∨ AState.get (AState.set st x v) x = .top := by
  unfold AState.get
  rw [AState.set_eq, lookup_map_names st (setG x v) x]
  cases st.lookup x
  · exact .inr rfl
  · exact .inl (by simp [setG])

/-- Setting what is known of `x` to something that admits `x`'s value keeps
the frame covered. -/
theorem Covers.set {st : AState} {env : List (String × Binding)} (hc : Covers st env) {x : String}
    {v : AVal} (hx : ∀ b w, env.lookup x = some b → b.val = some w → Conc v w) :
    Covers (st.set x v) env := by
  intro y b w hb hw
  by_cases hy : y = x
  · subst hy
    rcases AState.get_set_self st y v with h | h <;> rw [h]
    · exact hx b w hb hw
    · exact .top _
  · rw [AState.get_set_ne hy]; exact hc y b w hb hw

theorem AState.get_join {a b : AState} (hs : AState.shape a = AState.shape b) (x : String) :
    AState.get (AState.join a b) x = (AState.get a x).join (AState.get b x) ∨ (AState.get (AState.join a b) x = .top ∧ AState.get a x = .top) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [AState.shape, AState.join, AState.get]
  | cons p a ih =>
      cases b with
      | nil => simp [AState.shape] at hs
      | cons q b =>
          obtain ⟨y, t, v⟩ := p
          obtain ⟨y', t', w⟩ := q
          simp only [AState.shape, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, rfl⟩, hs⟩ := hs
          have ih := ih (b := b) hs
          by_cases hx : x = y
          · subst hx; left; simp [AState.join, AState.get]
          · have hb : (x == y) = false := by simpa using hx
            simp only [AState.join, AState.get, List.zip_cons_cons, List.map_cons, List.lookup_cons, hb] at ih ⊢
            exact ih

theorem Covers.join_left {a b : AState} {env : List (String × Binding)} (hc : Covers a env)
    (hs : AState.shape a = AState.shape b) : Covers (AState.join a b) env := by
  intro x bd w hb hw
  rcases AState.get_join hs x with h | ⟨h, _⟩ <;> rw [h]
  · exact conc_join_left _ (hc x bd w hb hw)
  · exact .top _

theorem Covers.join_right {a b : AState} {env : List (String × Binding)} (hc : Covers b env)
    (hs : AState.shape a = AState.shape b) : Covers (AState.join a b) env := by
  intro x bd w hb hw
  rcases AState.get_join hs x with h | ⟨h, ha⟩ <;> rw [h]
  · exact conc_join_right _ (hc x bd w hb hw)
  · exact .top _

theorem AState.shape_join {a b : AState} (hs : AState.shape a = AState.shape b) : AState.shape (AState.join a b) = AState.shape a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons p a ih =>
      cases b with
      | nil => simp [AState.shape] at hs
      | cons q b =>
          obtain ⟨y, t, v⟩ := p
          obtain ⟨y', t', w⟩ := q
          simp only [AState.shape, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, rfl⟩, hs⟩ := hs
          have := ih (b := b) hs
          simp only [AState.join, AState.shape, List.zip_cons_cons, List.map_cons, List.map_map] at this ⊢
          simp only [Function.comp_def] at this ⊢
          rw [this]

/-! ## Evaluation facts -/

/-- `e` evaluates to `w` from some state with this frame. -/
def Evals (cx : Ctx) (env : List (String × Binding)) (e : Expr) (w : Val) : Prop :=
  ∃ m s1 s2, s1.env = env ∧ (ExceptT.run (evalExpr cx m e)).run s1 = (.ok w, s2)

theorem Evals.var {cx : Ctx} {env : List (String × Binding)} {x : String} {w : Val}
    (h : Evals cx env (.var x) w) : ∃ b, env.lookup x = some b ∧ b.val = some w := by
  obtain ⟨m, s1, s2, he, h⟩ := h
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      have : evalExpr cx (m + 1) (.var x) = readVar x := by rw [evalExpr]
      rw [this] at h
      exact he ▸ readVar_ok h

/-- A proof-mode opaque term (finding #910) never evaluates: the interpreter is stuck on it. -/
theorem Evals.opaque {cx : Ctx} {env : List (String × Binding)} {ty : Option Ty} {args : List Expr}
    {w : String} {t : Bool} {o : Option String} {c : Bool} {sc : Int} {i cv : Bool} {v : Val}
    (h : Evals cx env (.opaque ty args w t o c sc i cv) v) : False := by
  obtain ⟨m, s1, s2, _, h⟩ := h
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m => exact evalExpr_opaque_ok h

theorem Evals.prim1 {cx : Ctx} {env : List (String × Binding)} {op : Prim} {a : Expr} {w : Val}
    (h1 : op ≠ .and) (h2 : op ≠ .or) (h : Evals cx env (.prim op [a]) w) :
    ∃ va, Evals cx env a va ∧ ∃ s s', (ExceptT.run (evalPrim op [va])).run s = (.ok w, s') := by
  obtain ⟨m, s1, s2, he, h⟩ := h
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr_prim h1 h2] at h
      obtain ⟨vs, s3, hargs, hp⟩ := bind_ok h
      obtain ⟨va, rfl, ⟨k, _, t1, t2, ht, hev⟩⟩ := one_arg hargs
      exact ⟨va, ⟨k, t1, t2, ht.trans he, hev⟩, _, _, hp⟩

theorem Evals.prim2 {cx : Ctx} {env : List (String × Binding)} {op : Prim} {a b : Expr} {w : Val}
    (h1 : op ≠ .and) (h2 : op ≠ .or) (h : Evals cx env (.prim op [a, b]) w) :
    ∃ va vb, Evals cx env a va ∧ Evals cx env b vb ∧
      ∃ s s', (ExceptT.run (evalPrim op [va, vb])).run s = (.ok w, s') := by
  obtain ⟨m, s1, s2, he, h⟩ := h
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr_prim h1 h2] at h
      obtain ⟨vs, s3, hargs, hp⟩ := bind_ok h
      obtain ⟨va, vb, rfl, ⟨k, _, t1, t2, ht, hev⟩, ⟨k', _, t1', t2', ht', hev'⟩⟩ := two_args hargs
      exact ⟨va, vb, ⟨k, t1, t2, ht.trans he, hev⟩, ⟨k', t1', t2', ht'.trans he, hev'⟩, _, _, hp⟩

theorem Evals.conc {cx : Ctx} (ho : OracleFits cx) {st : AState} {env : List (String × Binding)}
    {e : Expr} {w : Val} (hc : Covers st env) (hf : EnvFits env) (h : Evals cx env e w) :
    Conc (peval st e) w := by
  obtain ⟨m, s1, s2, he, h⟩ := h
  exact peval_sound cx st (runFits ho) m e s1 w s2 (he ▸ hc) (he ▸ hf) h

theorem count_val {va w : Val} {s s' : St} (h : (ExceptT.run (evalPrim .count [va])).run s = (.ok w, s')) :
    (∃ xs, va = .list xs ∧ w = .int xs.length) ∨ (∃ xs, va = .set xs ∧ w = .int xs.length) ∨
    (∃ es, va = .map es ∧ w = .int es.length) := by
  cases va <;> prim_cases h
  all_goals first
    | exact .inl ⟨_, rfl, rfl⟩
    | exact .inr (.inl ⟨_, rfl, rfl⟩)
    | exact .inr (.inr ⟨_, rfl, rfl⟩)

/-- A collection's length, as `count` reports it, lies in the length the
abstraction tracks, and any interval holding it may replace that length. -/
theorem conc_coll_count {l : Itv} {el : AVal} {va : Val} {n : Int} {s s' : St}
    (hx : Conc (.coll l el) va) (hp : (ExceptT.run (evalPrim .count [va])).run s = (.ok (.int n), s')) :
    l.mem n ∧ ∀ k : Itv, k.mem n → Conc (.coll k el) va := by
  rcases count_val hp with ⟨xs, rfl, h⟩ | ⟨xs, rfl, h⟩ | ⟨es, rfl, h⟩ <;>
    cases h <;> cases hx
  · exact ⟨‹_›, fun k hk => .list hk ‹_›⟩
  · exact ⟨‹_›, fun k hk => .set hk ‹_›⟩

theorem conc_dict_count {l : Itv} {ka kv : AVal} {hs : List Val} {va : Val} {n : Int} {s s' : St}
    (hx : Conc (.dict l ka kv hs) va) (hp : (ExceptT.run (evalPrim .count [va])).run s = (.ok (.int n), s')) :
    l.mem n ∧ ∀ k : Itv, k.mem n → Conc (.dict k ka kv hs) va := by
  rcases count_val hp with ⟨xs, rfl, h⟩ | ⟨xs, rfl, h⟩ | ⟨es, rfl, h⟩ <;>
    cases h <;> cases hx
  exact ⟨‹_›, fun k hk => .dict hk ‹_› ‹_› ‹_›⟩

theorem Evals.field {cx : Ctx} {env : List (String × Binding)} {r : Expr} {f : String} {w : Val}
    (h : Evals cx env (.field r f) w) :
    ∃ nm fvs, Evals cx env r (.record nm fvs) ∧ fvs.lookup f = some w := by
  obtain ⟨m, s1, s2, he, h⟩ := h
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr] at h
      obtain ⟨v, s3, h1, h2⟩ := bind_ok h
      cases v with
      | record nm fvs =>
          simp only at h2
          split at h2
          · rename_i u hu
            cases h2
            exact ⟨nm, fvs, ⟨m, s1, _, he, h1⟩, hu⟩
          · cases h2
      | _ => cases h2

/-- Meeting a number's interval with one holding it keeps it, and is not empty. -/
theorem num_meet {j i : Itv} {w : Val} (hx : Conc (.num j) w) (hi : NumIn i w) :
    Conc (.num (j.meet i)) w ∧ (j.meet i).isEmpty = false := by
  cases hx with
  | int hm => exact ⟨.int (Itv.meet_mem hm hi), isEmpty_false_of_mem (Itv.meet_mem hm hi)⟩
  | dec p hm => exact ⟨.dec p (Itv.meet_mem hm hi), isEmpty_false_of_mem (Itv.meet_mem hm hi)⟩
  | flt _ _ h1 h2 =>
      have := meet_none ⟨h1, h2⟩ hi
      exact ⟨.flt _ _ this.1 this.2, isEmpty_false_of_none this.1⟩

/-! ## Narrowing -/

/-- Reading a field path in order from the root to the collection. -/
private def readFieldPath : List String → Val → Option Val
  | [], v => some v
  | f :: path, .record _ fs => (fs.lookup f).bind (readFieldPath path)
  | _ :: _, _ => none

private theorem narrowCollectionPath_sound {i : Itv} {path : List String} {a : AVal}
    {root leaf : Val} {n : Int} {s s' : St}
    (hc : Conc a root) (hr : readFieldPath path root = some leaf)
    (hp : (ExceptT.run (evalPrim .count [leaf])).run s = (.ok (.int n), s'))
    (hi : i.mem n) : ∃ a', narrowCollectionPath i path a = some a' ∧ Conc a' root := by
  induction path generalizing a root with
  | nil =>
    change some root = some leaf at hr
    cases hr
    cases a <;> try exact ⟨_, rfl, hc⟩
    · obtain ⟨hm, hk⟩ := conc_coll_count hc hp
      have h := Itv.meet_mem hm hi
      exact ⟨_, by simp only [narrowCollectionPath, isEmpty_false_of_mem h, Bool.false_eq_true,
        ite_false], hk _ h⟩
    · obtain ⟨hm, hk⟩ := conc_dict_count hc hp
      have h := Itv.meet_mem hm hi
      exact ⟨_, by simp only [narrowCollectionPath, isEmpty_false_of_mem h, Bool.false_eq_true,
        ite_false], hk _ h⟩
  | cons f path ih =>
    cases a <;> try exact ⟨_, rfl, hc⟩
    rename_i fs
    cases hc with
    | record nm hcf =>
      simp only [readFieldPath, Option.bind_eq_some_iff] at hr
      obtain ⟨v, hv, hread⟩ := hr
      obtain ⟨a, ha, hca⟩ := hcf.lookup f v hv
      obtain ⟨a', hn, hc'⟩ := ih hca hread
      exact ⟨_, by simp [narrowCollectionPath, ha, hn], .record nm (hcf.setField f v a' hv hc')⟩

private theorem narrowCollectionField_sound {cx : Ctx} {st : AState}
    {env : List (String × Binding)} {base : Expr} {path : List String}
    {i : Itv} {root leaf : Val} {n : Int} {s s' : St}
    (hc : Covers st env) (he : Evals cx env base root)
    (hr : readFieldPath path root = some leaf)
    (hp : (ExceptT.run (evalPrim .count [leaf])).run s = (.ok (.int n), s'))
    (hi : i.mem n) :
    ∃ st', narrowCollectionField st i base path = some st' ∧
      Covers st' env ∧ AState.shape st' = AState.shape st := by
  cases base <;> try exact ⟨st, rfl, hc, rfl⟩
  · rename_i x
    obtain ⟨b, hb, hv⟩ := he.var
    obtain ⟨a, ha, hca⟩ := narrowCollectionPath_sound (hc x b root hb hv) hr hp hi
    refine ⟨st.set x a, by simp [narrowCollectionField, ha], Covers.set hc fun b' w' hb' hv' => ?_,
      AState.shape_set _ _ _⟩
    rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'; exact hca
  · rename_i base f
    obtain ⟨nm, fs, hb, hv⟩ := he.field
    exact narrowCollectionField_sound (base := base) (path := f :: path) hc hb
      (by simp [readFieldPath, hv, hr]) hp hi
termination_by sizeOf base

private theorem narrowCollectionField_shape {st st' : AState} {base : Expr}
    {i : Itv} {path : List String} (h : narrowCollectionField st i base path = some st') :
    AState.shape st' = AState.shape st := by
  cases base <;> try (change some st = some st' at h; cases h; rfl)
  · simp only [narrowCollectionField, Option.map_eq_some_iff] at h
    obtain ⟨a, _, rfl⟩ := h
    exact AState.shape_set _ _ _
  · rename_i base f
    exact narrowCollectionField_shape (base := base) h
termination_by sizeOf base

/-- `narrowTo` keeps every frame where `e`'s value lies in `i`. -/
theorem narrowTo1_sound {cx : Ctx} (ho : OracleFits cx) {st : AState} {env : List (String × Binding)}
    {e : Expr} {i : Itv} {w : Val} (hc : Covers st env) (hf : EnvFits env)
    (he : Evals cx env e w) (hi : NumIn i w) :
    ∃ st', narrowTo1 st e i = some st' ∧ Covers st' env ∧ AState.shape st' = AState.shape st := by
  unfold narrowTo1
  split
  · -- a variable
    rename_i x
    obtain ⟨b, hb, hv⟩ := he.var
    have hx := hc x b w hb hv
    split
    · rename_i j hj
      rw [hj] at hx
      have key : ∀ k : Itv, Conc (.num k) w → k.isEmpty = false →
          ∃ st', (if k.isEmpty then none else some (st.set x (.num k))) = some st' ∧
            Covers st' env ∧ AState.shape st' = AState.shape st := fun k hk he => by
        refine ⟨_, by rw [he]; rfl, Covers.set hc fun b' w' hb' hv' => ?_, AState.shape_set _ _ _⟩
        rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'; exact hk
      cases hx with
      | int hm =>
          exact key _ (.int (Itv.meet_mem hm hi)) (isEmpty_false_of_mem (Itv.meet_mem hm hi))
      | dec p hm =>
          exact key _ (.dec p (Itv.meet_mem hm hi)) (isEmpty_false_of_mem (Itv.meet_mem hm hi))
      | flt _ _ h1 h2 =>
          have := meet_none ⟨h1, h2⟩ hi
          exact key _ (.flt _ _ this.1 this.2) (isEmpty_false_of_none this.1)
    · rename_i hj
      rw [hj] at hx
      have key : ∀ k : Itv, Conc (.num k) w → k.isEmpty = false →
          ∃ st', (if k.isEmpty then none else some (st.set x (.num k))) = some st' ∧
            Covers st' env ∧ AState.shape st' = AState.shape st := fun k hk he => by
        refine ⟨_, by rw [he]; rfl, Covers.set hc fun b' w' hb' hv' => ?_, AState.shape_set _ _ _⟩
        rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'; exact hk
      cases hx with
      | ofTy ht =>
          cases ht with
          | integral n =>
              have hm := Itv.meet_mem (Itv.mem_top n) hi
              exact key _ (.int hm) (isEmpty_false_of_mem hm)
    · exact ⟨st, rfl, hc, rfl⟩
  · -- the length of a variable's collection
    rename_i x
    obtain ⟨va, hva, s, s', hp⟩ := he.prim1 (by decide) (by decide)
    obtain ⟨b, hb, hv⟩ := hva.var
    have hx := hc x b va hb hv
    obtain ⟨n, rfl⟩ : ∃ n, w = .int n := by
      rcases count_val hp with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact ⟨_, h⟩
    split
    · rename_i l el hl
      rw [hl] at hx
      obtain ⟨hm, hk⟩ := conc_coll_count hx hp
      refine ⟨_, by dsimp only; rw [isEmpty_false_of_mem (Itv.meet_mem hm hi)]; rfl,
        Covers.set hc fun b' w' hb' hv' => ?_, AState.shape_set _ _ _⟩
      rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
      exact hk _ (Itv.meet_mem hm hi)
    · rename_i l ka kv hl
      rw [hl] at hx
      obtain ⟨hm, hk⟩ := conc_dict_count hx hp
      refine ⟨_, by dsimp only; rw [isEmpty_false_of_mem (Itv.meet_mem hm hi)]; rfl,
        Covers.set hc fun b' w' hb' hv' => ?_, AState.shape_set _ _ _⟩
      rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
      exact hk _ (Itv.meet_mem hm hi)
    · exact ⟨st, rfl, hc, rfl⟩
  · -- the length of a collection reached through a field path
    rename_i base f
    obtain ⟨va, hva, s, s', hp⟩ := he.prim1 (by decide) (by decide)
    obtain ⟨n, rfl⟩ : ∃ n, w = .int n := by
      rcases count_val hp with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact ⟨_, h⟩
    have hw := conc_numIn (he.conc ho hc hf)
    rw [isEmpty_false_of_mem (Itv.meet_mem hw hi)]
    obtain ⟨nm, fs, hr, hu⟩ := hva.field
    exact narrowCollectionField_sound hc hr (by simp [readFieldPath, hu]) hp hi
  · -- a number field of a record variable (finding #803)
    rename_i x f
    obtain ⟨nm, fvs, hr, hu⟩ := he.field
    obtain ⟨b, hb, hv⟩ := hr.var
    have hx := hc x b _ hb hv
    split
    · rename_i fs hfs
      rw [hfs] at hx
      cases hx with
      | record _ hcf =>
        split
        · rename_i j hj
          obtain ⟨a, ha, hca⟩ := hcf.lookup f w hu
          rw [hj] at ha
          cases ha
          obtain ⟨hk, hne⟩ := num_meet hca hi
          refine ⟨_, by dsimp only; rw [hne]; rfl, Covers.set hc fun b' w' hb' hv' => ?_,
            AState.shape_set _ _ _⟩
          rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
          exact .record nm (hcf.setField f w _ hu hk)
        · exact ⟨st, rfl, hc, rfl⟩
    · exact ⟨st, rfl, hc, rfl⟩
  · -- anything else: infeasible only if it cannot meet `i`
    have hw := conc_numIn (he.conc ho hc hf)
    have hne : ((peval st e).itv.meet i).isEmpty = false := by
      cases w with
      | int n => exact isEmpty_false_of_mem (Itv.meet_mem hw hi)
      | dec u p => exact isEmpty_false_of_mem (Itv.meet_mem hw hi)
      | _ => exact isEmpty_false_of_none (meet_none hw hi).1
    exact ⟨st, by rw [hne]; rfl, hc, rfl⟩

/-- A product by a positive literal in `i` has its other factor in `i` divided by it. -/
theorem numIn_divBy {va w : Val} {k : Int} {i : Itv} {s s' : St} (hk : 0 < k)
    (hp : (ExceptT.run (evalPrim .mul [va, .int k])).run s = (.ok w, s') ∨
      (ExceptT.run (evalPrim .mul [.int k, va])).run s = (.ok w, s')) (hi : NumIn i w) :
    NumIn (i.divBy k) va := by
  rcases hp with hp | hp <;> cases va <;> prim_cases hp <;>
  · rename_i n
    simp only [NumIn] at hi ⊢
    obtain ⟨h1, h2⟩ := hi
    refine ⟨fun l hl => ?_, fun h hh => ?_⟩
    · simp only [Itv.divBy, Option.map_eq_some_iff] at hl
      obtain ⟨l0, hl0, rfl⟩ := hl
      have := h1 l0 hl0
      have e1 : (-l0) / k ≥ -n := by
        apply Int.le_ediv_of_mul_le hk; rw [Int.neg_mul]
        first | (rw [Int.mul_comm] at this; omega) | omega
      omega
    · simp only [Itv.divBy, Option.map_eq_some_iff] at hh
      obtain ⟨h0, hh0, rfl⟩ := hh
      have := h2 h0 hh0
      apply Int.le_ediv_of_mul_le hk
      first | (rw [Int.mul_comm] at this; omega) | omega

/-- `narrowTo` keeps every frame where `e`'s value lies in `i`: through a product by a positive
literal (finding #996), the other factor lies in `i` divided by it (`numIn_divBy`). -/
theorem narrowTo_sound {cx : Ctx} (ho : OracleFits cx) {st : AState} {env : List (String × Binding)}
    {e : Expr} {i : Itv} {w : Val} (hc : Covers st env) (hf : EnvFits env)
    (he : Evals cx env e w) (hi : NumIn i w) :
    ∃ st', narrowTo st e i = some st' ∧ Covers st' env ∧ AState.shape st' = AState.shape st := by
  unfold narrowTo
  split
  · rename_i a k
    split
    · rename_i hk
      obtain ⟨va, vb, ha, hb, s, s', hp⟩ := he.prim2 (by decide) (by decide)
      obtain rfl : vb = .int k := by
        obtain ⟨m, s1, s2, _, hev⟩ := hb
        cases m with
        | zero => rw [evalExpr] at hev; cases hev
        | succ m => exact (evalExpr_val hev).1
      exact narrowTo1_sound ho hc hf ha (numIn_divBy hk (.inl hp) hi)
    · exact narrowTo1_sound ho hc hf he hi
  · rename_i k a _
    split
    · rename_i hk
      obtain ⟨vb, va, hb, ha, s, s', hp⟩ := he.prim2 (by decide) (by decide)
      obtain rfl : vb = .int k := by
        obtain ⟨m, s1, s2, _, hev⟩ := hb
        cases m with
        | zero => rw [evalExpr] at hev; cases hev
        | succ m => exact (evalExpr_val hev).1
      exact narrowTo1_sound ho hc hf ha (numIn_divBy hk (.inr hp) hi)
    · exact narrowTo1_sound ho hc hf he hi
  · exact narrowTo1_sound ho hc hf he hi

/-- The value differs from `k` (when `i` is the single value `k`). -/
def NumNe : Val → Int → Prop
  | .int n, k => n ≠ k
  | .dec u _, k => u ≠ k
  | _, _ => True

def Excl (i : Itv) (w : Val) : Prop := ∀ k, i.lo = some k → i.hi = some k → NumNe w k

theorem adjust_mem {j : Itv} {n k : Int} (hm : j.mem n) (hne : n ≠ k) :
    (let j := if j.lo == some k then { j with lo := some (k + 1) } else j
     if j.hi == some k then { j with hi := some (k - 1) } else j).mem n := by
  obtain ⟨hl, hh⟩ := hm
  dsimp only
  constructor
  · intro l hl'
    split at hl' <;> (try split at hl') <;> simp_all <;> (try omega)
    all_goals first
      | (subst hl'; have := hl _ ‹_›; omega)
      | exact hl _ hl'
  · intro h hh'
    split at hh' <;> (try split at hh') <;> simp_all <;> (try omega)
    all_goals first
      | (subst hh'; split at * <;> simp_all <;> omega)
      | skip

/-- `exclude` keeps every frame where `e`'s value differs from the single
value of `i`. -/
theorem pinned_excl {st : AState} {e : Expr} {k : Int} {w : Val} (hp : pinned st e k = true)
    (hw : NumIn (peval st e).itv w) (hne : NumNe w k) : False := by
  unfold pinned at hp
  split at hp
  · rename_i a b ha hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    cases w with
    | int n =>
        have h1 := hw.1 _ ha; have h2 := hw.2 _ hb
        exact hne (by omega)
    | dec u p =>
        have h1 := hw.1 _ ha; have h2 := hw.2 _ hb
        exact hne (by omega)
    | _ => simp [NumIn] at hw; rw [hw.1] at ha; cases ha
  · cases hp

theorem exclude_sound {cx : Ctx} (ho : OracleFits cx) {st : AState} {env : List (String × Binding)}
    {e : Expr} {i : Itv} {w : Val} (hc : Covers st env) (hf : EnvFits env)
    (he : Evals cx env e w) (hx : Excl i w) :
    ∃ st', exclude st e i = some st' ∧ Covers st' env ∧ AState.shape st' = AState.shape st := by
  unfold exclude
  split
  · rename_i x k k' hk hk'
    split
    · exact ⟨st, rfl, hc, rfl⟩
    · rename_i hkk
      have hkk : k = k' := by simpa using hkk
      subst hkk
      obtain ⟨b, hb, hv⟩ := he.var
      have hw := hc x b w hb hv
      split
      · rename_i j hj
        rw [hj] at hw
        have key : ∀ j' : Itv, Conc (.num j') w → j'.isEmpty = false →
            ∃ st', (if j'.isEmpty then none else some (st.set x (.num j'))) = some st' ∧
              Covers st' env ∧ AState.shape st' = AState.shape st := fun j' hj' he' => by
          refine ⟨_, by rw [he']; rfl, Covers.set hc fun b' w' hb' hv' => ?_, AState.shape_set _ _ _⟩
          rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'; exact hj'
        cases hw with
        | int hm =>
            have := adjust_mem hm (hx k hk hk')
            exact key _ (.int this) (isEmpty_false_of_mem this)
        | dec p hm =>
            have := adjust_mem hm (hx k hk hk')
            exact key _ (.dec p this) (isEmpty_false_of_mem this)
        | flt _ _ h1 h2 =>
            exact key _ (.flt _ _ (by simp [h1, h2]) (by simp [h1, h2])) (isEmpty_false_of_none (by simp [h1, h2]))
      · exact ⟨st, rfl, hc, rfl⟩
  · -- the length of a variable's collection
    rename_i x k k' hk hk'
    split
    · exact ⟨st, rfl, hc, rfl⟩
    · rename_i hkk
      have hkk : k = k' := by simpa using hkk
      subst hkk
      obtain ⟨va, hva, s, s', hp⟩ := he.prim1 (by decide) (by decide)
      obtain ⟨b, hb, hv⟩ := hva.var
      have hx' := hc x b va hb hv
      obtain ⟨n, rfl⟩ : ∃ n, w = .int n := by
        rcases count_val hp with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact ⟨_, h⟩
      split
      · rename_i j el hj
        rw [hj] at hx'
        obtain ⟨hm, hkc⟩ := conc_coll_count hx' hp
        have hm' := adjust_mem hm (hx k hk hk')
        dsimp only at hm' ⊢
        refine ⟨_, by rw [isEmpty_false_of_mem hm']; rfl, Covers.set hc fun b' w' hb' hv' => ?_,
          AState.shape_set _ _ _⟩
        rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
        exact hkc _ hm'
      · rename_i j ka kv hs hj
        rw [hj] at hx'
        obtain ⟨hm, hkc⟩ := conc_dict_count hx' hp
        have hm' := adjust_mem hm (hx k hk hk')
        dsimp only at hm' ⊢
        refine ⟨_, by rw [isEmpty_false_of_mem hm']; rfl, Covers.set hc fun b' w' hb' hv' => ?_,
          AState.shape_set _ _ _⟩
        rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
        exact hkc _ hm'
      · split
        · rename_i hp'
          exact (pinned_excl hp' (conc_numIn (he.conc ho hc hf)) (hx _ hk hk')).elim
        · exact ⟨st, rfl, hc, rfl⟩
  · -- not a variable: infeasible only when it is pinned to that value
    split
    · rename_i hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hkk, hp⟩ := hp
      subst hkk
      exact (pinned_excl hp (conc_numIn (he.conc ho hc hf)) (hx _ (by assumption) (by assumption))).elim
    · exact ⟨st, rfl, hc, rfl⟩
  · exact ⟨st, rfl, hc, rfl⟩

/-! ## Order -/

theorem int_compare_cases (a b : Int) :
    (compare a b = .lt ∧ a < b) ∨ (compare a b = .eq ∧ a = b) ∨ (compare a b = .gt ∧ b < a) := by
  by_cases h1 : a < b
  · exact .inl ⟨by simp [compare, compareOfLessAndEq, h1], h1⟩
  · by_cases h2 : a = b
    · subst h2; exact .inr (.inl ⟨by simp [compare, compareOfLessAndEq], rfl⟩)
    · exact .inr (.inr ⟨by simp [compare, compareOfLessAndEq, h1, h2], by omega⟩)

theorem below_mem {i : Itv} {a b : Int} {strict : Bool} (hb : i.mem b)
    (hab : if strict then a < b else a ≤ b) : (below i strict).mem a := by
  obtain ⟨_, hh⟩ := hb
  constructor
  · intro l hl; simp [below] at hl
  · intro h hh'
    simp only [below, Option.map_eq_some_iff] at hh'
    obtain ⟨h0, h0e, rfl⟩ := hh'
    have := hh h0 h0e
    cases strict <;> simp_all <;> omega

theorem above_mem {i : Itv} {a b : Int} {strict : Bool} (ha : i.mem a)
    (hab : if strict then a < b else a ≤ b) : (above i strict).mem b := by
  obtain ⟨hl, _⟩ := ha
  constructor
  · intro l hl'
    simp only [above, Option.map_eq_some_iff] at hl'
    obtain ⟨l0, l0e, rfl⟩ := hl'
    have := hl l0 l0e
    cases strict <;> simp_all <;> omega
  · intro h hh; simp [above] at hh

theorem below_none {i : Itv} {strict : Bool} (h : i.lo = none ∧ i.hi = none) :
    (below i strict).lo = none ∧ (below i strict).hi = none := by simp [below, h.2]

theorem above_none {i : Itv} {strict : Bool} (h : i.lo = none ∧ i.hi = none) :
    (above i strict).lo = none ∧ (above i strict).hi = none := by simp [above, h.1]

/-- Two values `cmpVal` orders: integers, decimals of one scale, or values
with no number (whose abstractions carry no interval). -/
theorem cmp_cases {vl vr : Val} {o : Ordering} (h : cmpVal vl vr = some o) :
    (∃ a b, vl = .int a ∧ vr = .int b ∧ o = compare a b) ∨
    (∃ a b p, vl = .dec a p ∧ vr = .dec b p ∧ o = compare a b) ∨
    ((∀ i, NumIn i vl ↔ i.lo = none ∧ i.hi = none) ∧ (∀ i, NumIn i vr ↔ i.lo = none ∧ i.hi = none)) := by
  cases vl <;> cases vr <;> simp only [cmpVal, reduceCtorEq] at h
  case dec.dec a p b q =>
    split at h
    · rename_i hpq
      have e : p = q := by simpa using hpq
      subst e; cases h; exact .inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩)
    · cases h
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl ⟨_, _, rfl, rfl, rfl⟩)
    | (exact .inr (.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩))

/-! ## How conditions evaluate -/

theorem Evals.val {cx : Ctx} {env : List (String × Binding)} {v w : Val} (h : Evals cx env (.val v) w) :
    w = v := by
  obtain ⟨m, s1, s2, _, h⟩ := h
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m => exact (evalExpr_val h).1

/-- `and` short-circuits (R-09-SHORT-1). -/
theorem Evals.and {cx : Ctx} {env : List (String × Binding)} {a c : Expr} {b : Bool}
    (h : Evals cx env (.prim .and [a, c]) (.bool b)) :
    (Evals cx env a (.bool false) ∧ b = false) ∨
    (Evals cx env a (.bool true) ∧ Evals cx env c (.bool b)) := by
  obtain ⟨m, s1, s2, he, h⟩ := h
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr] at h
      obtain ⟨va, s3, ha, h⟩ := bind_ok h
      have e3 : s3.env = s1.env := by have := (eval_env cx m).1 a s1; rw [ha] at this; exact this
      split at h
      · cases h; exact .inl ⟨⟨m, s1, _, he, ha⟩, rfl⟩
      · exact .inr ⟨⟨m, s1, s3, he, ha⟩, ⟨m, s3, s2, e3.trans he, h⟩⟩
      · cases h

theorem Evals.or {cx : Ctx} {env : List (String × Binding)} {a c : Expr} {b : Bool}
    (h : Evals cx env (.prim .or [a, c]) (.bool b)) :
    (Evals cx env a (.bool true) ∧ b = true) ∨
    (Evals cx env a (.bool false) ∧ Evals cx env c (.bool b)) := by
  obtain ⟨m, s1, s2, he, h⟩ := h
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr] at h
      obtain ⟨va, s3, ha, h⟩ := bind_ok h
      have e3 : s3.env = s1.env := by have := (eval_env cx m).1 a s1; rw [ha] at this; exact this
      split at h
      · cases h; exact .inl ⟨⟨m, s1, _, he, ha⟩, rfl⟩
      · exact .inr ⟨⟨m, s1, s3, he, ha⟩, ⟨m, s3, s2, e3.trans he, h⟩⟩
      · cases h

theorem Evals.not {cx : Ctx} {env : List (String × Binding)} {c : Expr} {b : Bool}
    (h : Evals cx env (.prim .not [c]) (.bool b)) : Evals cx env c (.bool (!b)) := by
  obtain ⟨va, hva, s, s', hp⟩ := h.prim1 (by decide) (by decide)
  cases va <;> prim_cases hp
  simpa using hva

theorem order_val {want : Ordering → Bool} {vl vr w : Val} {s s' : St}
    (h : (ExceptT.run (orderResult want vl vr)).run s = (.ok w, s')) :
    ∃ o, cmpVal vl vr = some o ∧ w = .bool (want o) := by
  unfold orderResult at h
  split at h
  · cases h; exact ⟨_, ‹_›, rfl⟩
  · cases h

theorem Evals.cmp {cx : Ctx} {env : List (String × Binding)} {op : Prim} {l r : Expr} {b : Bool}
    (hop : op = .lt ∨ op = .le) (h : Evals cx env (.prim op [l, r]) (.bool b)) :
    ∃ vl vr o, Evals cx env l vl ∧ Evals cx env r vr ∧ cmpVal vl vr = some o ∧
      b = (if op = .lt then o == .lt else o != .gt) := by
  rcases hop with rfl | rfl <;>
  · obtain ⟨vl, vr, hl, hr, s, s', hp⟩ := h.prim2 (by decide) (by decide)
    simp only [evalPrim] at hp
    obtain ⟨o, ho, hw⟩ := order_val hp
    cases hw
    exact ⟨vl, vr, o, hl, hr, ho, by simp⟩

theorem Evals.eqne {cx : Ctx} {env : List (String × Binding)} {op : Prim} {l r : Expr} {b : Bool}
    (hop : op = .eq ∨ op = .ne) (h : Evals cx env (.prim op [l, r]) (.bool b)) :
    ∃ vl vr, Evals cx env l vl ∧ Evals cx env r vr ∧ numKindsDiffer vl vr = false ∧
      b = (if op = .eq then vl == vr else vl != vr) := by
  rcases hop with rfl | rfl <;>
  · obtain ⟨vl, vr, hl, hr, s, s', hp⟩ := h.prim2 (by decide) (by decide)
    simp only [evalPrim] at hp
    split at hp
    · cases hp
    · rename_i hk
      cases hp
      exact ⟨vl, vr, hl, hr, by simpa using hk, by simp⟩

/-! ## Narrowing by an order and by a difference -/

/-- `vl` before `vr` (strictly, or not): `vl` lies below every interval of
`vr`, and `vr` above every interval of `vl`. -/
theorem order_rel {vl vr : Val} {o : Ordering} {strict : Bool} (h : cmpVal vl vr = some o)
    (ho : if strict then o = .lt else o ≠ .gt) :
    (∀ i, NumIn i vr → NumIn (below i strict) vl) ∧ (∀ i, NumIn i vl → NumIn (above i strict) vr) := by
  rcases cmp_cases h with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, p, rfl, rfl, rfl⟩ | ⟨hl, hr⟩
  · have hab : if strict then a < b else a ≤ b := by
      rcases int_compare_cases a b with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;> rw [e] at ho <;>
        cases strict <;> simp at ho ⊢ <;> omega
    exact ⟨fun i hi => below_mem hi hab, fun i hi => above_mem hi hab⟩
  · have hab : if strict then a < b else a ≤ b := by
      rcases int_compare_cases a b with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;> rw [e] at ho <;>
        cases strict <;> simp at ho ⊢ <;> omega
    exact ⟨fun i hi => below_mem hi hab, fun i hi => above_mem hi hab⟩
  · exact ⟨fun i hi => (hl _).2 (below_none ((hr i).1 hi)), fun i hi => (hr _).2 (above_none ((hl i).1 hi))⟩

/-- `vr` before `vl` (strictly, or not), read off `cmpVal vl vr`. -/
theorem order_rev {vl vr : Val} {o : Ordering} {strict : Bool} (h : cmpVal vl vr = some o)
    (ho : if strict then o = .gt else o ≠ .lt) :
    (∀ i, NumIn i vl → NumIn (below i strict) vr) ∧ (∀ i, NumIn i vr → NumIn (above i strict) vl) := by
  rcases cmp_cases h with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, p, rfl, rfl, rfl⟩ | ⟨hl, hr⟩
  · have hab : if strict then b < a else b ≤ a := by
      rcases int_compare_cases a b with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;> rw [e] at ho <;>
        cases strict <;> simp at ho ⊢ <;> omega
    exact ⟨fun i hi => below_mem hi hab, fun i hi => above_mem hi hab⟩
  · have hab : if strict then b < a else b ≤ a := by
      rcases int_compare_cases a b with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;> rw [e] at ho <;>
        cases strict <;> simp at ho ⊢ <;> omega
    exact ⟨fun i hi => below_mem hi hab, fun i hi => above_mem hi hab⟩
  · exact ⟨fun i hi => (hr _).2 (below_none ((hl i).1 hi)), fun i hi => (hl _).2 (above_none ((hr i).1 hi))⟩

/-- What an exactly known abstract value admits is that value. -/
theorem exact_conc {a : AVal} {v w : Val} (hk : a.exact = some v) (hw : Conc a w) : w = v := by
  cases a <;> simp only [AVal.exact, reduceCtorEq, Option.some.injEq] at hk
  all_goals (subst hk; cases hw; rfl)

/-- What `l < r` (or `l <= r`) says of two literals of one enumeration: their ordinals compare
so (`cmpVal`, finding #995). -/
def OrdRel (strict : Bool) (vl vr : Val) : Prop :=
  ∀ e a f c, vl = .lit e a → vr = .lit f c → e = f → (if strict then a < c else a ≤ c)

/-- `vl` before `vr` as `OrdRel` reads it off `cmpVal vl vr` (finding #995). -/
theorem ord_rel {vl vr : Val} {o : Ordering} {strict : Bool} (h : cmpVal vl vr = some o)
    (ho : if strict then o = .lt else o ≠ .gt) : OrdRel strict vl vr := by
  intro e a f c h1 h2 hef
  subst h1 h2 hef
  simp only [cmpVal, beq_self_eq_true, if_true, Option.some.injEq] at h
  subst h
  cases strict <;> simp [Nat.compare_eq_lt, Nat.compare_eq_gt] at ho ⊢ <;> omega

/-- `vr` before `vl` as `OrdRel` reads it off `cmpVal vl vr`. -/
theorem ord_rev {vl vr : Val} {o : Ordering} {strict : Bool} (h : cmpVal vl vr = some o)
    (ho : if strict then o = .gt else o ≠ .lt) : OrdRel strict vr vl := by
  intro e a f c h1 h2 hef
  subst h1 h2 hef
  simp only [cmpVal, beq_self_eq_true, if_true, Option.some.injEq] at h
  subst h
  cases strict <;> simp [Nat.compare_eq_lt, Nat.compare_eq_gt] at ho ⊢ <;> omega

theorem numKindsDiffer_comm (a b : Val) : numKindsDiffer a b = numKindsDiffer b a := by
  cases a <;> cases b <;> simp [numKindsDiffer, bne_comm]

/-- Two numbers of one kind that differ: the first is not the second's single
value. -/
theorem excl_of_ne {vl vr : Val} {i : Itv} (hk : numKindsDiffer vl vr = false) (hne : vl ≠ vr)
    (hr : NumIn i vr) : Excl i vl := by
  intro k hlo hhi
  cases vr with
  | int m =>
      obtain ⟨h1, h2⟩ := hr
      have := h1 k hlo; have := h2 k hhi
      cases vl <;> simp_all [NumNe, numKindsDiffer] <;> omega
  | dec m q =>
      obtain ⟨h1, h2⟩ := hr
      have := h1 k hlo; have := h2 k hhi
      cases vl <;> simp_all [NumNe, numKindsDiffer]
      omega
  | _ => simp [NumIn] at hr; rw [hr.1] at hlo; cases hlo

/-! ## Path conditions -/

theorem narrowTo1_shape {st st' : AState} {e : Expr} {i : Itv} (h : narrowTo1 st e i = some st') :
    AState.shape st' = AState.shape st := by
  unfold narrowTo1 at h
  repeat' (split at h)
  all_goals first
    | exact narrowCollectionField_shape h
    | (simp only [Option.some.injEq] at h; subst h; first | rfl | exact AState.shape_set _ _ _)
    | (cases h)
    | (simp at h; done)
    | (simp at h; obtain ⟨-, rfl⟩ := h; first | rfl | exact AState.shape_set _ _ _)

theorem narrowTo_shape {st st' : AState} {e : Expr} {i : Itv} (h : narrowTo st e i = some st') :
    AState.shape st' = AState.shape st := by
  unfold narrowTo at h
  split at h
  · split at h <;> exact narrowTo1_shape h
  · split at h <;> exact narrowTo1_shape h
  · exact narrowTo1_shape h

theorem narrowKey_shape {st st' : AState} {e : Expr} {i : Itv} (h : narrowKey st e i = some st') :
    AState.shape st' = AState.shape st := by
  unfold narrowKey at h
  repeat' (split at h)
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; first | rfl | exact AState.shape_set _ _ _)
    | (cases h)

theorem exclude_shape {st st' : AState} {e : Expr} {i : Itv} (h : exclude st e i = some st') :
    AState.shape st' = AState.shape st := by
  unfold exclude at h
  repeat' (split at h)
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; first | rfl | exact AState.shape_set _ _ _)
    | (cases h)
    | (simp at h; done)
    | (simp at h; obtain ⟨-, rfl⟩ := h; first | rfl | exact AState.shape_set _ _ _)

theorem updPath_shape {st st' : AState} {l : Expr} {f : AVal → Option AVal}
    (h : updPath st l f = some st') : AState.shape st' = AState.shape st := by
  unfold updPath at h
  repeat' (split at h)
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; rfl)
    | (simp only [Option.map_eq_some_iff] at h; obtain ⟨a, -, rfl⟩ := h; first | exact AState.shape_set _ _ _ | skip)
    | (cases h)

theorem refineBoolEq_shape {st st' : AState} {l r : Expr} {same : Bool}
    (h : refineBoolEq st l r same = some st') : AState.shape st' = AState.shape st := by
  unfold refineBoolEq at h
  repeat' (split at h)
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; first | rfl | exact AState.shape_set _ _ _)
    | exact updPath_shape h
    | (cases h)

theorem refineNone_shape {st st' : AState} {l r : Expr} {same : Bool}
    (h : refineNone st l r same = some st') : AState.shape st' = AState.shape st := by
  unfold refineNone noneVar at h
  repeat' (split at h)
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; first | rfl | exact AState.shape_set _ _ _)
    | (cases h)

theorem ordLess_eq {st st' : AState} {l r : Expr} {strict : Bool}
    (h : ordLess st l r strict = some st') : st' = st := by
  unfold ordLess at h
  split at h
  · cases strict <;> simp only [ite_true, ite_false, Bool.false_eq_true] at h <;> split at h <;> simp_all
  · simp_all

theorem narrowLess_shape {st st' : AState} {l r : Expr} {strict : Bool}
    (h : narrowLess st l r strict = some st') : AState.shape st' = AState.shape st := by
  unfold narrowLess at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s0, h0, s1, h1, s2, h2, s3, h3, h4⟩ := h
  rw [narrowKey_shape h4, narrowKey_shape h3, narrowTo_shape h2, narrowTo_shape h1, ordLess_eq h0]

theorem joinOpt_shape {a b : Option AState} {st j : AState}
    (ha : ∀ x, a = some x → AState.shape x = AState.shape st)
    (hb : ∀ x, b = some x → AState.shape x = AState.shape st) (h : joinOpt a b = some j) :
    AState.shape j = AState.shape st := by
  cases a <;> cases b <;> simp only [joinOpt, reduceCtorEq, Option.some.injEq] at h
  · exact hb _ (h ▸ rfl)
  · exact ha _ (h ▸ rfl)
  · subst h
    rw [AState.shape_join ((ha _ rfl).trans (hb _ rfl).symm), ha _ rfl]

/-- What `refine` returns has the state's names and types. -/
theorem refine_shape : ∀ (n : Nat) (c : Expr) (b : Bool) (st st' : AState), sizeOf c < n →
    refine st c b = some st' → AState.shape st' = AState.shape st
  | 0, _, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, st, st', hs, h => by
      have ih := refine_shape n
      unfold refine at h
      split at h
      all_goals first
        | (simp only [Option.some.injEq] at h; subst h; rfl)
        | (split at h
           · simp only [Option.some.injEq] at h; subst h; rfl
           · cases h)
        | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
           obtain ⟨s0, h0, s1, h1, s2, h2, h3⟩ := h
           first
             | rw [narrowTo_shape h3, narrowTo_shape h2, refineNone_shape h1, refineBoolEq_shape h0]
             | rw [exclude_shape h3, exclude_shape h2, refineNone_shape h1, refineBoolEq_shape h0])
        | exact ih _ _ _ _ (by simp at hs ⊢; omega) h
        | exact narrowLess_shape h
        | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
           obtain ⟨s1, h1, h2⟩ := h
           first
             | rw [ih _ _ _ _ (by simp at hs ⊢; omega) h2, ih _ _ _ _ (by simp at hs ⊢; omega) h1]
             | rw [narrowTo_shape h2, narrowTo_shape h1]
             | rw [exclude_shape h2, exclude_shape h1])
        | (refine joinOpt_shape (fun x hx => ih _ _ _ _ (by simp at hs ⊢; omega) hx) (fun x hx => ?_) h
           simp only [Option.bind_eq_some_iff] at hx
           obtain ⟨s1, h1, h2⟩ := hx
           rw [ih _ _ _ _ (by simp at hs ⊢; omega) h2, ih _ _ _ _ (by simp at hs ⊢; omega) h1])
        | (split at h
           · split at h
             · simp only [Option.some.injEq] at h; subst h; rfl
             · cases h
           · simp only [Option.some.injEq] at h; subst h; exact AState.shape_set _ _ _)
        | (split at h
           · split at h
             · split at h
               · simp only [Option.some.injEq] at h; subst h; rfl
               · cases h
             · simp only [Option.some.injEq] at h; subst h; exact AState.shape_set _ _ _
           · simp only [Option.some.injEq] at h; subst h; rfl)


/-! ## Narrowing floats by key (finding #480) -/

/-- What an abstraction's keys say of a value: nothing (no ends), or it is a float, not
NaN, with its key in them. -/
def KeyKnown (i : Itv) (v : Val) : Prop :=
  (i.lo = none ∧ i.hi = none) ∨ ∃ f b, v = .flt f b ∧ fnan? b = false ∧ i.mem (fltKey b)

/-- What narrowing a float variable needs: its key in `i` if it is a float that is not NaN. -/
def KeyIn (i : Itv) (v : Val) : Prop := ∀ f b, v = .flt f b → fnan? b = false → i.mem (fltKey b)

theorem conc_keyKnown {a : AVal} {w : Val} (h : Conc a w) : KeyKnown a.keys w := by
  cases h with
  | fltv hk => exact .inr ⟨_, _, rfl, hk.1, Itv.mem_range hk.2.1 hk.2.2⟩
  | _ => exact .inl ⟨rfl, rfl⟩

theorem keyIn_of_none {i : Itv} {v : Val} (h : i.lo = none ∧ i.hi = none) : KeyIn i v := by
  intro f b _ _; constructor
  · intro l hl; rw [h.1] at hl; cases hl
  · intro u hu; rw [h.2] at hu; cases hu

/-- Two floats `cmpVal` orders by key when neither is NaN. -/
theorem flt_cmp {f g : Fmt} {a b : UInt64} {o : Ordering} (h : cmpVal (.flt f a) (.flt g b) = some o)
    (ha : fnan? a = false) (hb : fnan? b = false) : o = compare (fltKey a) (fltKey b) := by
  simp only [cmpVal] at h
  split at h
  · cases h
  · rw [ha, hb] at h; simp at h; exact h.symm

theorem cmp_keys {a b : Int} {o : Ordering} {strict : Bool} (e : o = compare a b)
    (ho : if strict then o = .lt else o ≠ .gt) : if strict then a < b else a ≤ b := by
  subst e
  rcases int_compare_cases a b with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;>
    rw [e] at ho <;> cases strict <;> simp at ho ⊢ <;> omega

theorem cmp_keys_rev {a b : Int} {o : Ordering} {strict : Bool} (e : o = compare a b)
    (ho : if strict then o = .gt else o ≠ .lt) : if strict then b < a else b ≤ a := by
  subst e
  rcases int_compare_cases a b with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ <;>
    rw [e] at ho <;> cases strict <;> simp at ho ⊢ <;> omega

/-- `vl` before `vr` (strictly, or not), on keys. -/
theorem key_rel {vl vr : Val} {o : Ordering} {strict : Bool} (h : cmpVal vl vr = some o)
    (ho : if strict then o = .lt else o ≠ .gt) :
    (∀ i, KeyKnown i vr → KeyIn (below i strict) vl) ∧ (∀ i, KeyKnown i vl → KeyIn (above i strict) vr) := by
  constructor
  · intro i hk f a hl ha
    rcases hk with hn | ⟨g, b, rfl, hb, hm⟩
    · exact keyIn_of_none (below_none hn) f a hl ha
    · subst hl
      exact below_mem hm (cmp_keys (flt_cmp h ha hb) ho)
  · intro i hk g b hr hb
    rcases hk with hn | ⟨f, a, rfl, ha, hm⟩
    · exact keyIn_of_none (above_none hn) g b hr hb
    · subst hr
      exact above_mem hm (cmp_keys (flt_cmp h ha hb) ho)

/-- `vr` before `vl` (strictly, or not), on keys, read off `cmpVal vl vr`. -/
theorem key_rev {vl vr : Val} {o : Ordering} {strict : Bool} (h : cmpVal vl vr = some o)
    (ho : if strict then o = .gt else o ≠ .lt) :
    (∀ i, KeyKnown i vl → KeyIn (below i strict) vr) ∧ (∀ i, KeyKnown i vr → KeyIn (above i strict) vl) := by
  constructor
  · intro i hk g b hr hb
    rcases hk with hn | ⟨f, a, rfl, ha, hm⟩
    · exact keyIn_of_none (below_none hn) g b hr hb
    · subst hr
      exact below_mem hm (cmp_keys_rev (flt_cmp h ha hb) ho)
  · intro i hk f a hl ha
    rcases hk with hn | ⟨g, b, rfl, hb, hm⟩
    · exact keyIn_of_none (above_none hn) f a hl ha
    · subst hl
      exact above_mem hm (cmp_keys_rev (flt_cmp h ha hb) ho)

theorem narrowKey_sound {st : AState} {env : List (String × Binding)} {e : Expr} {i : Itv} {w : Val}
    {cx : Ctx} (hc : Covers st env) (he : Evals cx env e w) (hi : KeyIn i w) :
    ∃ st', narrowKey st e i = some st' ∧ Covers st' env := by
  unfold narrowKey
  split
  · rename_i x
    obtain ⟨b, hb, hv⟩ := he.var
    have hx := hc x b w hb hv
    split
    · rename_i f l h hj
      rw [hj] at hx
      cases hx with
      | fltv hk =>
          rename_i y
          obtain ⟨hn, h1, h2⟩ := hk
          have hm := hi _ _ rfl hn
          have hl' : keyLo l i.lo ≤ fltKey y := by
            unfold keyLo; split
            · rename_i a ea; have := hm.1 a ea; omega
            · exact h1
          have hh' : fltKey y ≤ keyHi h i.hi := by
            unfold keyHi; split
            · rename_i a ea; have := hm.2 a ea; omega
            · exact h2
          rw [if_neg (by omega)]
          refine ⟨_, rfl, Covers.set hc fun b' w' hb' hv' => ?_⟩
          rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
          exact .fltv ⟨hn, hl', hh'⟩
    · exact ⟨st, rfl, hc⟩
  · exact ⟨st, rfl, hc⟩

section sound
variable {cx : Ctx} (ho : OracleFits cx)
include ho

/-- `ordLess` keeps every frame where the two values compare as `OrdRel` says. -/
theorem ordLess_sound {st : AState} {env : List (String × Binding)} {l r : Expr} {vl vr : Val}
    {strict : Bool} (hc : Covers st env) (hf : EnvFits env) (hl : Evals cx env l vl)
    (hr : Evals cx env r vr) (hord : OrdRel strict vl vr) : ordLess st l r strict = some st := by
  unfold ordLess
  split
  · rename_i e a f c hla hrc
    obtain rfl := exact_conc hla (hl.conc ho hc hf)
    obtain rfl := exact_conc hrc (hr.conc ho hc hf)
    by_cases hef : e = f
    · subst hef
      have := hord e a e c rfl rfl rfl
      cases strict <;> simp_all
    · have : (e == f) = false := by simpa using hef
      simp [this]
  · rfl

/-- `l < r` (or `l <= r`) narrows both sides soundly. -/
theorem narrowLess_sound {st : AState} {env : List (String × Binding)} {l r : Expr} {vl vr : Val}
    {strict : Bool} (hc : Covers st env) (hf : EnvFits env) (hl : Evals cx env l vl)
    (hr : Evals cx env r vr)
    (hrel : (∀ i, NumIn i vr → NumIn (below i strict) vl) ∧ (∀ i, NumIn i vl → NumIn (above i strict) vr))
    (hkey : (∀ i, KeyKnown i vr → KeyIn (below i strict) vl) ∧ (∀ i, KeyKnown i vl → KeyIn (above i strict) vr))
    (hord : OrdRel strict vl vr) :
    ∃ st', narrowLess st l r strict = some st' ∧ Covers st' env := by
  have h0 := ordLess_sound ho hc hf hl hr hord
  obtain ⟨st1, h1, hc1, _⟩ := narrowTo_sound ho hc hf hl (hrel.1 _ (conc_numIn (hr.conc ho hc hf)))
  obtain ⟨st2, h2, hc2, _⟩ := narrowTo_sound ho hc1 hf hr (hrel.2 _ (conc_numIn (hl.conc ho hc1 hf)))
  obtain ⟨st3, h3, hc3⟩ := narrowKey_sound hc2 hl (hkey.1 _ (conc_keyKnown (hr.conc ho hc2 hf)))
  obtain ⟨st4, h4, hc4⟩ := narrowKey_sound hc3 hr (hkey.2 _ (conc_keyKnown (hl.conc ho hc3 hf)))
  exact ⟨st4, by simp only [narrowLess, h0, h1, Option.bind_eq_bind, Option.bind_some, h2, h3, h4], hc4⟩

/-- A variable, or a field of a record variable, known as `f` of what the state knows of it keeps
the frame covered when `f` keeps every value its argument admits. -/
theorem updPath_sound {st : AState} {env : List (String × Binding)} {l : Expr} {vl : Val}
    {f : AVal → Option AVal} (hc : Covers st env) (hl : Evals cx env l vl)
    (hf : ∀ cur, Conc cur vl → ∃ a, f cur = some a ∧ Conc a vl) :
    ∃ st', updPath st l f = some st' ∧ Covers st' env := by
  unfold updPath
  split
  · next x =>
    obtain ⟨b, hb, hv⟩ := hl.var
    obtain ⟨a, ha, hca⟩ := hf _ (hc x b vl hb hv)
    refine ⟨st.set x a, by simp [ha], Covers.set hc fun b' w' hb' hv' => ?_⟩
    rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'; exact hca
  · next x g =>
    split
    · next fs hfs =>
      obtain ⟨nm, fvs, hrv, hu⟩ := hl.field
      obtain ⟨b, hb, hv⟩ := hrv.var
      have hx := hc x b _ hb hv
      rw [hfs] at hx
      cases hx with
      | record _ hcf =>
        obtain ⟨a0, ha0, hca0⟩ := hcf.lookup g _ hu
        obtain ⟨a, ha, hca⟩ := hf ((fs.lookup g).getD .top) (by rw [ha0]; exact hca0)
        refine ⟨st.set x (.record (setFieldAV fs g a)), by simp [ha], Covers.set hc fun b' w' hb' hv' => ?_⟩
        rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
        exact .record nm (hcf.setField g vl _ hu hca)
    · exact ⟨st, rfl, hc⟩
  · exact ⟨st, rfl, hc⟩

theorem mkLits_ok {nm : String} {o : Nat} : ∀ {L : List Nat}, o ∈ L →
    ∃ a, mkLits nm L = some a ∧ Conc a (.lit nm o)
  | [], h => absurd h (List.not_mem_nil)
  | [x], h => by
      simp only [List.mem_singleton] at h; subst h
      exact ⟨_, by simp [mkLits], .lit _ _⟩
  | x :: y :: l, h => ⟨_, by simp [mkLits], .litIn h⟩

/-- What `narrowExact` keeps: a value `vl` that admits `cur`, compared `same` to `rv` (known
exactly as `rav`), is admitted by the result. -/
theorem narrowExact_ok {rv vl : Val} {rav cur : AVal} {same : Bool} (cr : Conc rav rv) (cc : Conc cur vl)
    (hs : (vl == rv) = same) : ∃ a, narrowExact rv rav same cur = some a ∧ Conc a vl := by
  by_cases hlit : ∃ nm c, rv = .lit nm c
  · obtain ⟨nm, c, rfl⟩ := hlit
    cases same with
    | true =>
      have hv : vl = .lit nm c := by simpa using hs
      subst hv
      cases cur with
      | lits e os =>
        cases cc with
        | litIn hm => exact ⟨rav, by simp [narrowExact, hm], cr⟩
      | _ => exact ⟨rav, by simp [narrowExact], cr⟩
    | false =>
      have hne : vl ≠ .lit nm c := beq_eq_false_iff_ne.mp hs
      cases cur with
      | ofTy t =>
        cases t with
        | enum e lits =>
          by_cases he : e = nm
          · subst he
            cases cc with
            | ofTy hty =>
              cases hty with
              | enum hlt =>
                rename_i o
                have hoc : o ≠ c := fun h => hne (by rw [h])
                have hm : o ∈ List.filter (· != c) (List.range lits.length) := by
                  simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq]
                  exact ⟨hlt, hoc⟩
                obtain ⟨a, ha, hca⟩ := mkLits_ok ho (nm := e) hm
                exact ⟨a, by simp [narrowExact, ha], hca⟩
          · exact ⟨_, by simp [narrowExact, he], cc⟩
        | enumSub e lits w =>
          -- no value has the type of an enumeration subset (finding #2780)
          cases cc with
          | ofTy hty => cases hty
        | _ => exact ⟨_, by simp [narrowExact], cc⟩
      | lits e os =>
        by_cases he : e = nm
        · subst he
          cases cc with
          | litIn hm =>
            rename_i o
            have hoc : o ≠ c := fun h => hne (by rw [h])
            have hm' : o ∈ List.filter (· != c) os := by
              simp only [List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hm, hoc⟩
            obtain ⟨a, ha, hca⟩ := mkLits_ok ho (nm := e) hm'
            exact ⟨a, by simp [narrowExact, ha], hca⟩
        · exact ⟨_, by simp [narrowExact, he], cc⟩
      | _ => exact ⟨_, by simp [narrowExact], cc⟩
  · have h1 : ∀ b, narrowExact rv rav b cur = if b then some rav else some cur := by
      intro b
      cases b <;> cases rv <;> simp [narrowExact] <;> (try exact absurd ⟨_, _, rfl⟩ hlit)
    cases same with
    | true =>
      have hv : vl = rv := by simpa using hs
      subst hv
      exact ⟨rav, by rw [h1]; rfl, cr⟩
    | false => exact ⟨cur, by rw [h1]; rfl, cc⟩

/-- Equality of Booleans: `l == r` is `same` in the frame. -/
theorem refineBoolEq_sound {st : AState} {env : List (String × Binding)} {l r : Expr} {vl vr : Val}
    {same : Bool} (hc : Covers st env) (hf : EnvFits env) (hl : Evals cx env l vl)
    (hr : Evals cx env r vr) (hs : (vl == vr) = same) :
    ∃ st', refineBoolEq st l r same = some st' ∧ Covers st' env := by
  have cl := hl.conc ho hc hf
  have cr := hr.conc ho hc hf
  -- a variable whose value is `w` may be set to anything that admits `w`
  have setv : ∀ x (a : AVal), Evals cx env (.var x) vl → Conc a vl → Covers (st.set x a) env :=
    fun x a hx ha => by
      obtain ⟨b, hb, hv⟩ := hx.var
      exact Covers.set hc fun b' w' hb' hv' => by
        rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'; exact ha
  have setr : ∀ x (a : AVal), Evals cx env (.var x) vr → Conc a vr → Covers (st.set x a) env :=
    fun x a hx ha => by
      obtain ⟨b, hb, hv⟩ := hx.var
      exact Covers.set hc fun b' w' hb' hv' => by
        rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'; exact ha
  have kn : ∀ {a : AVal} {v w : Val}, a.exact = some v → Conc a w → w = v :=
    fun {a v w} hk hw => by
      cases a <;> simp only [AVal.exact, reduceCtorEq, Option.some.injEq] at hk
      all_goals (subst hk; cases hw; rfl)
  -- a field of a record variable whose value is `w` may be set to anything that admits `w`
  have setf : ∀ x f (a : AVal) (w : Val) (fs : List (String × AVal)), Evals cx env (.field (.var x) f) w →
      st.get x = .record fs → Conc a w → Covers (st.set x (.record (setFieldAV fs f a))) env :=
    fun x f a w fs he hfs ha => by
      obtain ⟨nm, fvs, hrv, hu⟩ := he.field
      obtain ⟨b, hb, hv⟩ := hrv.var
      have hx := hc x b _ hb hv
      rw [hfs] at hx
      cases hx with
      | record _ hcf =>
        exact Covers.set hc fun b' w' hb' hv' => by
          rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
          exact .record nm (hcf.setField f w _ hu ha)
  unfold refineBoolEq
  split
  · next a c hla hrc =>
    obtain rfl := kn hla cl
    obtain rfl := kn hrc cr
    exact ⟨st, by simp [hs], hc⟩
  · next c hrc =>
    obtain rfl := kn hrc cr
    refine updPath_sound ho hc hl fun cur cc => ?_
    exact narrowExact_ok ho cr cc hs
  · next a hla _ =>
    obtain rfl := kn hla cl
    refine updPath_sound ho hc hr fun cur cc => ?_
    have hs' : (vr == vl) = same := by
      rw [← hs]
      by_cases h : vl = vr
      · subst h; rfl
      · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    exact narrowExact_ok ho cl cc hs'
  · exact ⟨st, rfl, hc⟩

theorem conc_isBot {e : AVal} {w : Val} (hb : e.isBot = true) (h : Conc e w) : False := by
  cases e <;> simp [AVal.isBot] at hb; cases h

/-- `x == NONE` is `same`: `noneVar` keeps the frame (`x?`, R-08-CHECK-1). -/
theorem noneVar_sound {st : AState} {env : List (String × Binding)} {x : String} {w : Val}
    {same : Bool} (hc : Covers st env) (hx : Evals cx env (.var x) w) (hs : (w == Val.none) = same) :
    ∃ st', noneVar st x same = some st' ∧ Covers st' env := by
  obtain ⟨b, hb, hv⟩ := hx.var
  have cw : Conc (st.get x) w := hc x b w hb hv
  have setv : ∀ a, Conc a w → Covers (st.set x a) env := fun a ha =>
    Covers.set hc fun b' w' hb' hv' => by rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'; exact ha
  cases same <;> cases hg : st.get x <;> simp only [noneVar, hg] <;> rw [hg] at cw
  all_goals first
    | exact ⟨_, rfl, hc⟩
    | (cases cw; simp at hs; done)
    | (obtain rfl : w = .none := by simpa using hs
       exact ⟨_, rfl, setv _ (.none _)⟩)
    | (cases cw with
       | none => simp at hs
       | some h =>
         split
         · rename_i hbot; exact (conc_isBot ho hbot h).elim
         · exact ⟨_, rfl, setv _ (.present h)⟩)

/-- `l == r` is `same` with one side the literal `NONE`: `refineNone` keeps the frame. -/
theorem refineNone_sound {st : AState} {env : List (String × Binding)} {l r : Expr} {vl vr : Val}
    {same : Bool} (hc : Covers st env) (hl : Evals cx env l vl) (hr : Evals cx env r vr)
    (hs : (vl == vr) = same) : ∃ st', refineNone st l r same = some st' ∧ Covers st' env := by
  unfold refineNone
  split
  · obtain rfl := hr.val; exact noneVar_sound ho hc hl hs
  · obtain rfl := hl.val; refine noneVar_sound ho hc hr ?_
    rw [← hs]
    by_cases h : vr = Val.none
    · subst h; rfl
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  · exact ⟨st, rfl, hc⟩

/-- `l == r` holds: narrow each side to the other's interval. -/
theorem narrowEq_sound {st : AState} {env : List (String × Binding)} {l r : Expr} {v : Val}
    (hc : Covers st env) (hf : EnvFits env) (hl : Evals cx env l v) (hr : Evals cx env r v) :
    ∃ st', (do let st ← narrowTo st l (peval st r).itv; narrowTo st r (peval st l).itv) = some st' ∧
      Covers st' env := by
  obtain ⟨st1, h1, hc1, _⟩ := narrowTo_sound ho hc hf hl (conc_numIn (hr.conc ho hc hf))
  obtain ⟨st2, h2, hc2, _⟩ := narrowTo_sound ho hc1 hf hr (conc_numIn (hl.conc ho hc1 hf))
  exact ⟨st2, by simp only [h1, Option.bind_eq_bind, Option.bind_some, h2], hc2⟩

/-- `l != r` holds: exclude each side's single value from the other. -/
theorem narrowNe_sound {st : AState} {env : List (String × Binding)} {l r : Expr} {vl vr : Val}
    (hc : Covers st env) (hf : EnvFits env) (hl : Evals cx env l vl) (hr : Evals cx env r vr)
    (hk : numKindsDiffer vl vr = false) (hne : vl ≠ vr) :
    ∃ st', (do let st ← exclude st l (peval st r).itv; exclude st r (peval st l).itv) = some st' ∧
      Covers st' env := by
  obtain ⟨st1, h1, hc1, _⟩ := exclude_sound ho hc hf hl (excl_of_ne hk hne (conc_numIn (hr.conc ho hc hf)))
  obtain ⟨st2, h2, hc2, _⟩ := exclude_sound ho hc1 hf hr
    (excl_of_ne (by rw [numKindsDiffer_comm]; exact hk) (Ne.symm hne) (conc_numIn (hl.conc ho hc1 hf)))
  exact ⟨st2, by simp only [h1, Option.bind_eq_bind, Option.bind_some, h2], hc2⟩

/-- **Path conditions are sound.** If `c` evaluates to `b` in a frame the
state covers, `refine` keeps a state that covers it. -/
theorem refine_sound : ∀ (n : Nat) (c : Expr) (b : Bool) (st : AState) (env : List (String × Binding)),
    sizeOf c < n → Covers st env → EnvFits env → Evals cx env c (.bool b) →
    ∃ st', refine st c b = some st' ∧ Covers st' env
  | 0, _, _, _, _, hs, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, st, env, hs, hc, hf, he => by
      have ih := refine_sound n
      unfold refine
      split
      · -- a literal
        have := he.val
        cases this
        exact ⟨st, by simp, hc⟩
      · -- not
        exact ih _ _ _ _ (by simp at hs ⊢; omega) hc hf he.not
      · -- and, true
        rename_i a c
        rcases he.and with ⟨_, h⟩ | ⟨ha, hc'⟩
        · cases h
        obtain ⟨st1, h1, hc1⟩ := ih a true st env (by simp at hs ⊢; omega) hc hf ha
        obtain ⟨st2, h2, hc2⟩ := ih c true st1 env (by simp at hs ⊢; omega) hc1 hf hc'
        exact ⟨st2, by simp only [h1, Option.bind_eq_bind, Option.bind_some, h2], hc2⟩
      · -- and, false
        rename_i a c
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c < n := by simp at hs ⊢; omega
        rcases he.and with ⟨ha, -⟩ | ⟨ha, hc'⟩
        · obtain ⟨st1, h1, hc1⟩ := ih a false st env hsa hc hf ha
          rw [h1]
          cases hX : (refine st a true).bind (refine · c false) with
          | none => exact ⟨st1, rfl, hc1⟩
          | some st2 =>
              refine ⟨_, rfl, Covers.join_left hc1 ?_⟩
              simp only [Option.bind_eq_some_iff] at hX
              obtain ⟨s0, h0, h2⟩ := hX
              rw [refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h1, refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h2,
                refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h0]
        · obtain ⟨st1, h1, hc1⟩ := ih a true st env hsa hc hf ha
          obtain ⟨st2, h2, hc2⟩ := ih c false st1 env hsc hc1 hf hc'
          have hX : (refine st a true).bind (refine · c false) = some st2 := by simp [h1, h2]
          rw [hX]
          cases hA : refine st a false with
          | none => exact ⟨st2, rfl, hc2⟩
          | some st0 =>
              refine ⟨_, rfl, Covers.join_right hc2 ?_⟩
              rw [refine_shape _ _ _ _ _ (Nat.lt_succ_self _) hA, refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h2,
                refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h1]
      · -- or, true
        rename_i a c
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c < n := by simp at hs ⊢; omega
        rcases he.or with ⟨ha, -⟩ | ⟨ha, hc'⟩
        · obtain ⟨st1, h1, hc1⟩ := ih a true st env hsa hc hf ha
          rw [h1]
          cases hX : (refine st a false).bind (refine · c true) with
          | none => exact ⟨st1, rfl, hc1⟩
          | some st2 =>
              refine ⟨_, rfl, Covers.join_left hc1 ?_⟩
              simp only [Option.bind_eq_some_iff] at hX
              obtain ⟨s0, h0, h2⟩ := hX
              rw [refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h1, refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h2,
                refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h0]
        · obtain ⟨st1, h1, hc1⟩ := ih a false st env hsa hc hf ha
          obtain ⟨st2, h2, hc2⟩ := ih c true st1 env hsc hc1 hf hc'
          have hX : (refine st a false).bind (refine · c true) = some st2 := by simp [h1, h2]
          rw [hX]
          cases hA : refine st a true with
          | none => exact ⟨st2, rfl, hc2⟩
          | some st0 =>
              refine ⟨_, rfl, Covers.join_right hc2 ?_⟩
              rw [refine_shape _ _ _ _ _ (Nat.lt_succ_self _) hA, refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h2,
                refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h1]
      · -- or, false
        rename_i a c
        rcases he.or with ⟨_, h⟩ | ⟨ha, hc'⟩
        · cases h
        obtain ⟨st1, h1, hc1⟩ := ih a false st env (by simp at hs ⊢; omega) hc hf ha
        obtain ⟨st2, h2, hc2⟩ := ih c false st1 env (by simp at hs ⊢; omega) hc1 hf hc'
        exact ⟨st2, by simp only [h1, Option.bind_eq_bind, Option.bind_some, h2], hc2⟩
      · -- l < r
        obtain ⟨vl, vr, o, hl, hr, hcmp, hb⟩ := he.cmp (.inl rfl)
        have : o = .lt := by simpa using hb.symm
        exact narrowLess_sound ho hc hf hl hr (order_rel hcmp (by simpa using this)) (key_rel hcmp (by simpa using this))
          (ord_rel hcmp (by simpa using this))
      · -- not (l < r)
        obtain ⟨vl, vr, o, hl, hr, hcmp, hb⟩ := he.cmp (.inl rfl)
        have : o ≠ .lt := by simpa using hb.symm
        exact narrowLess_sound ho hc hf hr hl (order_rev (strict := false) hcmp (by simpa using this))
          (key_rev (strict := false) hcmp (by simpa using this)) (ord_rev (strict := false) hcmp (by simpa using this))
      · -- l <= r
        obtain ⟨vl, vr, o, hl, hr, hcmp, hb⟩ := he.cmp (.inr rfl)
        have : o ≠ .gt := by simpa using hb.symm
        exact narrowLess_sound ho hc hf hl hr (order_rel (strict := false) hcmp (by simpa using this))
          (key_rel (strict := false) hcmp (by simpa using this)) (ord_rel (strict := false) hcmp (by simpa using this))
      · -- not (l <= r)
        obtain ⟨vl, vr, o, hl, hr, hcmp, hb⟩ := he.cmp (.inr rfl)
        have : o = .gt := by simpa using hb.symm
        exact narrowLess_sound ho hc hf hr hl (order_rev (strict := true) hcmp (by simpa using this))
          (key_rev (strict := true) hcmp (by simpa using this)) (ord_rev (strict := true) hcmp (by simpa using this))
      · -- l == r
        obtain ⟨vl, vr, hl, hr, hk, hb⟩ := he.eqne (.inl rfl)
        have : vl = vr := by simpa using hb.symm
        subst this
        obtain ⟨st0, h0, hc0⟩ := refineBoolEq_sound ho hc hf hl hr (same := true) (by simp)
        obtain ⟨st1, h1, hc1⟩ := refineNone_sound ho hc0 hl hr (same := true) (by simp)
        obtain ⟨st2, h2, hc2⟩ := narrowEq_sound ho hc1 hf hl hr
        exact ⟨st2, by simp only [h0, h1, Option.bind_eq_bind, Option.bind_some]; exact h2, hc2⟩
      · -- not (l != r)
        obtain ⟨vl, vr, hl, hr, hk, hb⟩ := he.eqne (.inr rfl)
        have : vl = vr := by simpa using hb.symm
        subst this
        obtain ⟨st0, h0, hc0⟩ := refineBoolEq_sound ho hc hf hl hr (same := true) (by simp)
        obtain ⟨st1, h1, hc1⟩ := refineNone_sound ho hc0 hl hr (same := true) (by simp)
        obtain ⟨st2, h2, hc2⟩ := narrowEq_sound ho hc1 hf hl hr
        exact ⟨st2, by simp only [h0, h1, Option.bind_eq_bind, Option.bind_some]; exact h2, hc2⟩
      · -- l != r
        obtain ⟨vl, vr, hl, hr, hk, hb⟩ := he.eqne (.inr rfl)
        have : vl ≠ vr := by simpa using hb.symm
        obtain ⟨st0, h0, hc0⟩ := refineBoolEq_sound ho hc hf hl hr (same := false) (by simpa using this)
        obtain ⟨st1, h1, hc1⟩ := refineNone_sound ho hc0 hl hr (same := false) (by simpa using this)
        obtain ⟨st2, h2, hc2⟩ := narrowNe_sound ho hc1 hf hl hr hk this
        exact ⟨st2, by simp only [h0, h1, Option.bind_eq_bind, Option.bind_some]; exact h2, hc2⟩
      · -- not (l == r)
        obtain ⟨vl, vr, hl, hr, hk, hb⟩ := he.eqne (.inl rfl)
        have : vl ≠ vr := by simpa using hb.symm
        obtain ⟨st0, h0, hc0⟩ := refineBoolEq_sound ho hc hf hl hr (same := false) (by simpa using this)
        obtain ⟨st1, h1, hc1⟩ := refineNone_sound ho hc0 hl hr (same := false) (by simpa using this)
        obtain ⟨st2, h2, hc2⟩ := narrowNe_sound ho hc1 hf hl hr hk this
        exact ⟨st2, by simp only [h0, h1, Option.bind_eq_bind, Option.bind_some]; exact h2, hc2⟩
      · -- a Boolean variable (finding #460)
        rename_i x
        obtain ⟨bd, hb, hv⟩ := he.var
        have hx := hc x bd _ hb hv
        split
        · rename_i v hv'
          rw [hv'] at hx
          cases hx
          exact ⟨st, by simp, hc⟩
        · exact ⟨_, rfl, Covers.set hc fun b' w' hb' hv'' => by
            rw [hb] at hb'; cases hb'; rw [hv] at hv''; cases hv''; exact .bool _⟩
      · -- a Boolean field of a record variable (finding #1329)
        rename_i x f
        obtain ⟨nm, fvs, hrv, hu⟩ := he.field
        obtain ⟨bd, hb, hv⟩ := hrv.var
        have hx := hc x bd _ hb hv
        split
        · rename_i fs hfs
          rw [hfs] at hx
          cases hx with
          | record _ hcf =>
            split
            · rename_i v hv'
              obtain ⟨a, ha, hca⟩ := hcf.lookup f _ hu
              rw [hv'] at ha; cases ha
              cases hca
              exact ⟨st, by simp, hc⟩
            · exact ⟨_, rfl, Covers.set hc fun b' w' hb' hv'' => by
                rw [hb] at hb'; cases hb'; rw [hv] at hv''; cases hv''
                exact .record nm (hcf.setField f _ _ hu (.bool _))⟩
        · exact ⟨st, rfl, hc⟩
      · -- a proof-mode opaque term (finding #910) never evaluates
        exact he.opaque.elim
      · exact ⟨st, rfl, hc⟩

/-- **Obligation 4.** A condition the analysis proves never evaluates to
`false` in a covered frame (`require`, `ensure`, invariants). -/
theorem proven_sound {st : AState} {env : List (String × Binding)} {c : Expr}
    (hc : Covers st env) (hf : EnvFits env) (hp : proven st c = true) :
    ¬ Evals cx env c (.bool false) := by
  intro he
  obtain ⟨st', h, -⟩ := refine_sound ho (sizeOf c + 1) c false st env (Nat.lt_succ_self _) hc hf he
  unfold proven at hp
  rw [h] at hp
  cases hp

/-- Assuming conditions that all hold keeps the frame covered. -/
theorem assumeAll_sound {env : List (String × Binding)} (hf : EnvFits env) :
    ∀ (cs : List Expr) (st : AState), Covers st env → (∀ c ∈ cs, Evals cx env c (.bool true)) →
      ∃ st', assumeAll st cs = some st' ∧ Covers st' env
  | [], st, hc, _ => ⟨st, rfl, hc⟩
  | c :: cs, st, hc, hcs => by
      obtain ⟨st1, h1, hc1⟩ := refine_sound ho (sizeOf c + 1) c true st env (Nat.lt_succ_self _) hc hf
        (hcs c (List.mem_cons_self ..))
      obtain ⟨st2, h2, hc2⟩ := assumeAll_sound hf cs st1 hc1 fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      refine ⟨st2, ?_, hc2⟩
      unfold assumeAll at h2 ⊢
      simp only [List.foldlM_cons, h1]
      exact h2

end sound

end Core
