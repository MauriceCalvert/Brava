/-
Featherweight Brava — what `ablockL` needs about lists of states (finding #1359): joining states of
one shape (`joinAll`), `mapM` over alternatives, and moving a block's start state to another of the
same shape (`spost_start`).
-/
import Featherweight.StmtProof
import Featherweight.EntryAlts

namespace Core

open Core.Proof

theorem sameShape_spec {y : AFState} {ys : List AFState} (h : sameShape y ys = true) :
    ∀ z ∈ ys, AState.shape z.b = AState.shape y.b := by
  intro z hz
  have := List.all_eq_true.mp h z hz
  exact beq_iff_eq.mp this

theorem sameShape_of {y : AFState} {ys : List AFState} (h : ∀ z ∈ ys, AState.shape z.b = AState.shape y.b) :
    sameShape y ys = true := by
  unfold sameShape
  exact List.all_eq_true.mpr fun z hz => beq_iff_eq.mpr (h z hz)

theorem joinAll_shape {S : List (String × Ty)} : ∀ (ys : List AFState) (acc : AFState),
    AState.shape acc.b = S → (∀ z ∈ ys, AState.shape z.b = S) → AState.shape (Proof.joinAll acc ys).b = S
  | [], acc, h, _ => h
  | z :: rest, acc, h, hz => by
      unfold Proof.joinAll
      simp only [List.foldl_cons]
      have hzS := hz z (List.mem_cons_self ..)
      have h' : AState.shape (joinS acc z).b = S := by
        show AState.shape (acc.b.join z.b) = S
        rw [AState.shape_join (h.trans hzS.symm)]; exact h
      exact joinAll_shape rest (joinS acc z) h' (fun w hw => hz w (List.mem_cons_of_mem _ hw))

/-- The join of states of one shape holds what any one of them holds. -/
theorem joinAll_hold {pg : Program} {Γ : Env} {env : List (String × Binding)} :
    ∀ (ys : List AFState) (acc : AFState) (S : List (String × Ty)), AState.shape acc.b = S →
      (∀ z ∈ ys, AState.shape z.b = S) → ∀ x ∈ acc :: ys,
      (RelDom.FHolds pg x.f env → RelDom.FHolds pg (Proof.joinAll acc ys).f env) ∧
      (SInv pg x.b Γ env → SInv pg (Proof.joinAll acc ys).b Γ env)
  | [], acc, S, hacc, _, x, hx => by
      have : x = acc := by simpa using hx
      subst this; exact ⟨id, id⟩
  | z :: rest, acc, S, hacc, hz, x, hx => by
      have hzS := hz z (List.mem_cons_self ..)
      have hsh : AState.shape acc.b = AState.shape z.b := hacc.trans hzS.symm
      have hS' : AState.shape (joinS acc z).b = S := by
        show AState.shape (acc.b.join z.b) = S
        rw [AState.shape_join hsh]; exact hacc
      have ih := joinAll_hold (pg := pg) (Γ := Γ) (env := env) rest (joinS acc z) S hS'
        (fun w hw => hz w (List.mem_cons_of_mem _ hw))
      have key := ih (joinS acc z) (List.mem_cons_self ..)
      unfold Proof.joinAll
      simp only [List.foldl_cons]
      show (RelDom.FHolds pg x.f env → RelDom.FHolds pg (Proof.joinAll (joinS acc z) rest).f env) ∧
        (SInv pg x.b Γ env → SInv pg (Proof.joinAll (joinS acc z) rest).b Γ env)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨fun h => key.1 (RelDom.fholds_factsJoin_left h), fun h => key.2 (SInv.join_left h hsh)⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨fun h => key.1 (RelDom.fholds_factsJoin_right h), fun h => key.2 (SInv.join_right h hsh)⟩
        · exact ih x (List.mem_cons_of_mem _ hx)

theorem mapM_ok_mem {α β : Type} {f : α → P β} : ∀ {as : List α} {fs : List β}, as.mapM f = .ok fs →
    ∀ x ∈ fs, ∃ a ∈ as, f a = .ok x
  | [], fs, h, x, hx => by
      simp only [List.mapM_nil, except_pure_eq_ok] at h
      subst h; cases hx
  | a :: as, fs, h, x, hx => by
      simp only [List.mapM_cons, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨b, hb, bs, hbs, rfl⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨a', ha', h'⟩ := mapM_ok_mem hbs x hx
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem mapM_ok_of_mem {α β : Type} {f : α → P β} : ∀ {as : List α} {fs : List β}, as.mapM f = .ok fs →
    ∀ a ∈ as, ∃ x ∈ fs, f a = .ok x
  | [], fs, h, a, ha => by cases ha
  | a0 :: as, fs, h, a, ha => by
      simp only [List.mapM_cons, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨b, hb, bs, hbs, rfl⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨x, hx, h'⟩ := mapM_ok_of_mem hbs a ha
        exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩

theorem aligned_start {a st x : AState} {env env' : List (String × Binding)}
    (hsh : AState.shape a = AState.shape st) (h : Aligned a env x env') : Aligned st env x env' := by
  have hl : a.length = st.length := by simpa [AState.shape] using congrArg List.length hsh
  obtain ⟨l1, s1, p1, e1, n1⟩ := h
  refine ⟨by omega, ?_, ?_, e1, n1⟩
  · have : kept st x = kept a x := by simp [kept, hl]
    rw [this, s1, hsh]
  · have : pushed st x = pushed a x := by simp [pushed, hl]
    rw [this]; exact p1

/-- Another end state of the same shape (same names, same types) is aligned alike. -/
theorem aligned_end {st x x' : AState} {env env' : List (String × Binding)}
    (hsh : AState.shape x' = AState.shape x) (h : Aligned st env x env') : Aligned st env x' env' := by
  have hl : x'.length = x.length := by simpa [AState.shape] using congrArg List.length hsh
  obtain ⟨l1, s1, p1, e1, n1⟩ := h
  refine ⟨by omega, ?_, ?_, e1, n1⟩
  · have : kept st x' = x'.drop (x.length - st.length) := by simp [kept, hl]
    rw [this, shape_drop, hsh, ← shape_drop]
    exact s1
  · intro y hy
    apply p1
    have hmap : x'.map Prod.fst = x.map Prod.fst := by
      have := congrArg (List.map Prod.fst) hsh
      simpa [AState.shape, List.map_map, Function.comp_def] using this
    have : pushed st x' = x'.take (x.length - st.length) := by simp [pushed, hl]
    rw [this] at hy
    have hx : pushed st x = x.take (x.length - st.length) := rfl
    rw [hx, List.map_take, ← hmap, ← List.map_take]
    exact hy

theorem atPoint_end {pg : Program} {st a a' : AState} {Γ Γ' : Env} {env env' : List (String × Binding)}
    {b : List Stmt} (hsh : AState.shape a' = AState.shape a) (hs : SInv pg a' Γ' env')
    (h : AtPoint pg st Γ env b a Γ' env') : AtPoint pg st Γ env b a' Γ' env' :=
  ⟨hs, h.2.1, h.2.2.1, aligned_end hsh h.2.2.2⟩

theorem atPoint_start {pg : Program} {a st st' : AState} {Γ Γ' : Env} {env env' : List (String × Binding)}
    {b : List Stmt} (hsh : AState.shape a = AState.shape st) (h : AtPoint pg a Γ env b st' Γ' env') :
    AtPoint pg st Γ env b st' Γ' env' :=
  ⟨h.1, h.2.1, h.2.2.1, aligned_start hsh h.2.2.2⟩

/-- A block's guarantee from one start state is its guarantee from any other of the same shape. -/
theorem spost_start {pg : Program} {fc : PCx} {a st : AFState} {Γ : Env} {env : List (String × Binding)}
    {b : List Stmt} {fl : Flow} {r : Option Env} {p : Except Signal Unit × St}
    (hsh : AState.shape a.b = AState.shape st.b) (h : SPost pg fc a Γ env b fl r p) :
    SPost pg fc st Γ env b fl r p := by
  obtain ⟨q, s'⟩ := p
  cases q with
  | ok u =>
      obtain ⟨st', Γ', h1, h2, hf, ha⟩ := h
      exact ⟨st', Γ', h1, h2, hf, atPoint_start hsh ha⟩
  | error e =>
      cases e with
      | next =>
          obtain ⟨st', hm, Γ', hf, ha⟩ := h
          exact ⟨st', hm, Γ', hf, atPoint_start hsh ha⟩
      | exit =>
          obtain ⟨st', hm, Γ', hf, ha⟩ := h
          exact ⟨st', hm, Γ', hf, atPoint_start hsh ha⟩
      | ret v =>
          obtain ⟨st', Γ', envr, pre, a0, a', t, ha, rest⟩ := h
          exact ⟨st', Γ', envr, pre, a0, a', t, atPoint_start hsh ha, rest⟩
      | panic p => exact h
      | fatal => trivial
      | stuck _ => trivial
      | fuel => trivial

theorem tyOf_shape {a b : AState} (h : AState.shape a = AState.shape b) (x : String) : a.tyOf x = b.tyOf x := by
  have key : ∀ {a b : AState}, AState.shape a = AState.shape b → ∀ t, a.tyOf x = some t → b.tyOf x = some t := by
    intro a b hs t ht
    unfold AState.tyOf at ht ⊢
    obtain ⟨⟨t', v⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨v', hb⟩ := AState.lookup_shape hs hl
    simp [hb]
  cases ha : a.tyOf x with
  | some t => exact (key h t ha).symm
  | none =>
      cases hb : b.tyOf x with
      | none => rfl
      | some t => exact absurd (key h.symm t hb) (by simp [ha])

theorem stmEns_shape {p : Program} {a b : AState} (h : AState.shape a = AState.shape b) (stm : Stmt) :
    stmEns p a stm = stmEns p b stm := by
  cases stm with
  | assign x e =>
      cases e <;> simp [stmEns, tyOf_shape h]
  | decl x t e => cases e <;> simp [stmEns]
  | _ => simp [stmEns]

end Core
