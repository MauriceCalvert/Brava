/-
Featherweight Brava — T5: the statement-level rules (`KS`).
-/
import Featherweight.T5Inv

namespace Core
namespace Deloan

open Core.Proof

section
variable {p : Program} {F : Fn} {L : Option (List Param)}

abbrev SS (p : Program) (F : Fn) (L : Option (List Param)) (x y : M α) : Prop :=
  Sim (KS p F L) (fun a b : α => a = b) x y

theorem KS_S {s0 s : St} : (KS p F L).S s0 s ↔
    (SameBut (EnvRev (loanedNames p)) s0 s ∧ Inv p F s.env ∧ (∀ ps, L = some ps → LiveP ps s.env)) := Iff.rfl

theorem ESig_nr {e : Signal} (h : ∀ v, e ≠ .ret v) (t0 t : St) : ESig p F L e e t0 t := by
  cases L
  · rfl
  · exact .inl ⟨rfl, h⟩

theorem ESig_noCtl {e : Signal} (h : NoCtl e) (t0 t : St) : ESig p F L e e t0 t :=
  ESig_nr (fun v hv => by subst hv; exact h) t0 t

theorem ResR.imp' {R R' : α → β → Prop} {E E' : Signal → Signal → Prop} {r : Except Signal α}
    {r' : Except Signal β} (hR : ∀ a b, R a b → R' a b) (hE : ∀ e e', r = .error e → E e e' → E' e e') :
    ResR R E r r' → ResR R' E' r r' := by
  cases r <;> cases r' <;> simp only [ResR] <;> first | exact hR _ _ | exact hE _ _ rfl | exact id

theorem resRS_refl {t0 t : St} (r : Except Signal α) (h : ∀ e, r = .error e → ∀ v, e ≠ .ret v) :
    ResR (fun a b : α => a = b) (fun e e' => (KS p F L).E e e' t0 t) r r := by
  cases r with
  | ok a => rfl
  | error e => exact ESig_nr (h e rfl) t0 t

theorem bad_stuck (m : String) : Bad Good5 (stuck m : M α) := fun _ h => h

namespace SS

theorem ofBad {x y : M α} (h : Bad Good5 x) : SS p F L x y := Sim.ofBad h

theorem pure' (a : α) : SS p F L (pure a : M α) (pure a) := Sim.pure' rfl
theorem throw' {e : Signal} (h : ∀ v, e ≠ .ret v) : SS p F L (throw e : M α) (throw e) :=
  Sim.throw' fun _ _ _ _ => ESig_nr h _ _
theorem stuck' (m : String) : SS p F L (stuck m : M α) (stuck m) := throw' fun _ h => by cases h
theorem raise' (g : Catalogue) : SS p F L (raise g : M α) (raise g) := throw' fun _ h => by cases h

theorem bind' {x y : M α} {f g : α → M β} (hx : SS p F L x y) (hf : ∀ a, SS p F L (f a) (g a)) :
    SS p F L (x >>= f) (y >>= g) := Sim.bind' hx fun a _ h => h ▸ hf a

theorem map' {x y : M α} {f : α → β} (hx : SS p F L x y) : SS p F L (f <$> x) (f <$> y) := by
  simp only [← bind_pure_comp]; exact bind' hx fun _ => pure' _

theorem forIn' {l : List α} {f g : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a ∈ l, SS p F L (f a ⟨⟩) (g a ⟨⟩)) :
    SS p F L (forIn l ⟨⟩ f) (forIn l ⟨⟩ g) := Sim.forIn' hf

theorem ofConstNC {x : M α} (hx : Const.Is x) (hnc : NC x) : SS p F L x x := by
  obtain ⟨r, hr⟩ := hx
  refine Sim.ofConst hr hr fun s0 s _ _ => resRS_refl r fun e he v hv => ?_
  subst hv
  exact hnc s0 _ (by rw [hr s0]; exact he)

/-- An expression-level relation, for a computation that ends with no jump and leaves
the rewritten frame alone. -/
theorem ofSX {x y : M α} (hx : SX (loanedNames p) false x y) (hnc : NC x) (hy : EnvPres y) : SS p F L x y := by
  intro s0 s ⟨⟨hsame, henv⟩, hI, hL⟩ hg
  obtain ⟨hres, hsame', henv'⟩ := hx s0 s ⟨hsame, henv⟩ hg
  have he : ((ExceptT.run y).run s).2.env = s.env := hy s
  refine ⟨ResR.imp' (fun _ _ h => h) (fun e e' hr hee => ?_) hres, ⟨hsame', henv'⟩, he ▸ hI, fun ps h => he ▸ hL ps h⟩
  have := KX_E.mp hee
  subst this
  exact ESig_noCtl (hnc s0 e hr) _ _

/-- A step that ignores the frame and can only fail or panic. -/
theorem envFree {x : M α} (hx : EnvFree x) (hnc : NC x) : SS p F L x x := by
  intro s0 s ⟨⟨hsame, henv⟩, hI, hL⟩ hg
  have h0 := hx s0 s0.env
  have h1 := hx s0 s.env
  rw [show ({ s0 with env := s0.env } : St) = s0 from rfl] at h0
  rw [hsame, h1]
  have hn := hnc s0
  revert h0 hn
  generalize (ExceptT.run x).run s0 = q
  obtain ⟨r, t⟩ := q
  intro h0 hn
  have ht : t.env = s0.env := congrArg (fun q => q.2.env) h0
  refine ⟨resRS_refl r fun e he v hv => by subst hv; exact hn _ he, ⟨rfl, ?_⟩, hI, hL⟩
  show EnvRev _ t.env s.env
  rw [ht]; exact henv

end SS

/-! ## Frame operations -/

theorem declare_run (x : String) (ty : Option Ty) (v : Val) (s : St) : (ExceptT.run (declare x ty v)).run s =
    if (s.env.lookup x).isSome then (.error (.stuck s!"{x} declared twice (R-11-SHADOW-1)"), s)
    else (.ok (), { s with env := (x, ⟨ty, some v⟩) :: s.env }) := by
  unfold declare
  simp only [run_bind_eq]
  have : (ExceptT.run (get : M St)).run s = (.ok s, s) := rfl
  rw [this]
  dsimp only
  split
  · simp only [run_bind_eq]; rfl
  · rfl

/-- `declare`: the obligations of the new binding for `Inv`. -/
theorem SS.declareU' {x : String} {ty : Option Ty} {v : Val} (hf : FreshName x)
    (ht : TypedName p F x → ∀ t, ty = some t → t.hasPosition = false → HasTy t v)
    (hl : x ∈ loanedNames p → ∀ t, ty = some t → LoanTy t)
    (hp : ∀ q ∈ F.params, x = q.name → ty = some q.ty)
    (hps : ∀ ps, L = some ps → x ∉ ps.map (·.name)) : SS p F L (declare x ty v) (declare x ty v) := by
  intro s0 s ⟨⟨hsame, henv⟩, hI, hL⟩ hg
  rw [declare_run] at hg ⊢
  rw [declare_run]
  have hnames := EnvRev.names henv
  have hiff : (s.env.lookup x).isSome = (s0.env.lookup x).isSome := by
    rcases EnvRev.lookup henv x with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _⟩ <;> rw [h1, h2] <;> rfl
  rw [hiff]
  by_cases hn : (s0.env.lookup x).isSome = true
  · simp only [hn, ↓reduceIte] at hg; exact hg.elim
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    have hn' : s.env.lookup x = none := Option.not_isSome_iff_eq_none.mp (hiff ▸ hn)
    refine ⟨by simp [ResR], ⟨by rw [hsame], .cons ⟨rfl, rfl, .inl rfl⟩ henv⟩, ?_, ?_⟩
    · exact hI.cons' (lookup_none_iff.mp hn') hf ht hl hp
    · intro ps hps'
      exact (hL ps hps').cons (hps ps hps')

theorem SS.declare' {x : String} {ty : Option Ty} {v : Val} (hf : FreshName x)
    (ht : ∀ t, ty = some t → t.hasPosition = false → HasTy t v)
    (hl : x ∈ loanedNames p → ∀ t, ty = some t → LoanTy t)
    (hp : ∀ q ∈ F.params, x = q.name → ty = some q.ty)
    (hps : ∀ ps, L = some ps → x ∉ ps.map (·.name)) : SS p F L (declare x ty v) (declare x ty v) :=
  SS.declareU' hf (fun _ => ht) hl hp hps

theorem lookup_run (x : String) (s : St) : (ExceptT.run (lookup x)).run s =
    ((match s.env.lookup x with
      | some b => .ok b
      | none => .error (.stuck s!"unbound name {x}")), s) := by
  unfold lookup
  simp only [run_bind_eq]
  have : (ExceptT.run (get : M St)).run s = (.ok s, s) := rfl
  rw [this]
  dsimp only
  cases s.env.lookup x <;> rfl

theorem setVal_run (x : String) (o : Option Val) (s : St) : (ExceptT.run (setVal x o)).run s =
    (.ok (), { s with env := updateEnv x (fun b => { b with val := o }) s.env }) := rfl

/-- A lookup: the original's binding is the rewritten one, or dead. -/
theorem SS.lookupBind {x : String} {k k' : Binding → M β}
    (h : ∀ b0 b, b.ty = b0.ty → (b.val = b0.val ∨ (b0.val = none ∧ x ∈ loanedNames p)) →
      SS p F L (k b0) (k' b)) :
    SS p F L (lookup x >>= k) (lookup x >>= k') := by
  intro s0 s hS hg
  obtain ⟨⟨hsame, henv⟩, hI, hL⟩ := hS
  simp only [run_bind_eq, lookup_run] at hg ⊢
  rcases EnvRev.lookup henv x with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _, ht, hr⟩
  · rw [h1] at hg; exact hg.elim
  · rw [h1] at hg ⊢; rw [h2]
    exact h b0 b ht hr s0 s ⟨⟨hsame, henv⟩, hI, hL⟩ hg

/-- `checkPos` reads the list a position refers to: the original reads it only live. -/
theorem SS.checkPos' : ∀ (t : Ty) (v : Val), SS p F L (checkPos t v) (checkPos t v)
  | t, v => by
    unfold checkPos
    split
    · refine SS.lookupBind fun b0 b _ hv => ?_
      rcases hv with hv | ⟨hn, _⟩
      · rw [hv]
        exact SS.ofConstNC (by constp) (by ncp)
      · rw [hn]; exact SS.ofBad (bad_stuck _)
    · exact SS.checkPos' _ _
    · exact SS.pure' _

theorem SS.conform' (t : Ty) (v : Val) : SS p F L (conform t v) (conform t v) :=
  SS.envFree (envFree_conform t v) (conform_nc t v)

theorem releaseId_nc (cx : Ctx) (h : HandleId) : NC (releaseId cx h) := by
  intro s e
  rw [releaseId_run]
  split
  · cases cx.oracle releaseGw [.handle h] s.gwCalls <;> intro he <;> cases he <;> trivial
  · intro he; cases he; trivial

theorem releaseUnwind_nc (cx : Ctx) : ∀ (q : Panic) (hs : List HandleId), NC (releaseUnwind (releaseId cx) q hs)
  | _, [] => by rw [releaseUnwind]; exact NC.pure' _
  | _, _ :: _ => by
      rw [releaseUnwind]
      exact NC.bind' (releaseId_nc cx _) fun r => by cases r <;> exact releaseUnwind_nc cx _ _

theorem releaseAll_nc (cx : Ctx) : ∀ (hs : List HandleId), NC (releaseAll (releaseId cx) hs)
  | [] => by rw [releaseAll]; exact NC.pure' _
  | _ :: _ => by
      rw [releaseAll]
      exact NC.bind' (releaseId_nc cx _) fun r => by
        cases r
        · exact releaseAll_nc cx _
        · exact NC.map' (releaseUnwind_nc cx _ _)

theorem SS.releaseId' (cx : Ctx) (h : HandleId) : SS p F L (releaseId cx h) (releaseId cx h) :=
  SS.envFree (envFree_releaseId cx h) (releaseId_nc cx h)

theorem SS.releaseUnwind' (cx : Ctx) (q : Panic) (hs : List HandleId) :
    SS p F L (releaseUnwind (releaseId cx) q hs) (releaseUnwind (releaseId cx) q hs) :=
  SS.envFree (envFree_releaseUnwind cx q hs) (releaseUnwind_nc cx q hs)

theorem SS.releaseAll' (cx : Ctx) (hs : List HandleId) : SS p F L (releaseAll (releaseId cx) hs) (releaseAll (releaseId cx) hs) :=
  SS.envFree (envFree_releaseAll cx hs) (releaseAll_nc cx hs)

theorem withScope_run (z : M α) (s : St) : (ExceptT.run (withScope z)).run s =
    (((ExceptT.run z).run s).1, { ((ExceptT.run z).run s).2 with
      env := ((ExceptT.run z).run s).2.env.drop (((ExceptT.run z).run s).2.env.length - s.env.length) }) := by
  unfold withScope
  simp only [run_bind_eq, attempt_run]
  have : (ExceptT.run (get : M St)).run s = (.ok s, s) := rfl
  rw [this]
  dsimp only
  generalize (ExceptT.run z).run s = q
  obtain ⟨r, t⟩ := q
  cases r <;> rfl

theorem ESig_drop {e e' : Signal} {t0 t : St} (h : ESig p F L e e' t0 t) (k0 k : Nat) :
    ESig p F L e e' { t0 with env := t0.env.drop k0 } { t with env := t.env.drop k } := by
  cases L with
  | none => exact h
  | some ps =>
      rcases h with h | ⟨v, fins, eret, h1, h2, h3, h4, h5⟩
      · exact .inl h
      · exact .inr ⟨v, fins, eret, h1, h2, h3, (List.drop_suffix k _).trans h4, h5⟩

theorem vrel_names {A : List String} : ∀ {e1 e2 : BEnv}, All2 (VRel A) e1 e2 → e2.map Prod.fst = e1.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons h r => by simp [h.1, vrel_names r]

/-- A scope: what it declares is dropped on every exit; the parameters of a loan copy
stay (they were declared before the scope, and `Frame` keeps the older bindings). -/
theorem SS.withScope' {x y : M α} {A : List String} (h : SS p F L x y) (hF : FrameP A y) :
    SS p F L (withScope x) (withScope y) := by
  intro s0 s hS hg
  obtain ⟨⟨hsame, henv⟩, hI, hL⟩ := hS
  rw [withScope_run] at hg ⊢
  rw [withScope_run]
  have hfr := hF s.env s (Frame.refl A hI.nd)
  have key := h s0 s ⟨⟨hsame, henv⟩, hI, hL⟩ hg
  revert key hfr
  generalize (ExceptT.run x).run s0 = q0
  generalize (ExceptT.run y).run s = q
  obtain ⟨r0, t0⟩ := q0
  obtain ⟨r, t⟩ := q
  intro hfr key
  obtain ⟨hres, ⟨hsame', henv'⟩, hI', hL'⟩ := key
  have hfr' : Frame A s.env t.env := by cases r <;> exact hfr
  have hlen : t.env.length = t0.env.length := EnvRev.length henv'
  have hlen0 : s.env.length = s0.env.length := EnvRev.length henv
  dsimp only
  rw [hlen, hlen0]
  refine ⟨ResR.imp' (fun _ _ h => h) (fun e e' _ hE => ESig_drop hE _ _) hres, ⟨?_, EnvRev.drop _ henv'⟩,
    hI'.suffix (List.drop_suffix _ _), ?_⟩
  · dsimp only at hsame' ⊢
    cases t; cases t0
    simp only [St.mk.injEq] at hsame' ⊢
    exact ⟨trivial, hsame'.2⟩
  · intro ps hps
    have hd := Frame.drop hfr'
    rw [hlen] at hd
    show LiveP ps (t.env.drop (t0.env.length - s0.env.length))
    rw [← hlen0]
    refine (hL' ps hps).suffix (List.drop_suffix _ _) hI'.nd fun q hq => ?_
    rw [vrel_names hd]
    obtain ⟨b, v, h1, _⟩ := hL ps hps q hq
    exact List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup h1)

end

end Deloan
end Core
