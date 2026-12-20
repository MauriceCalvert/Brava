import Counted.InvB

/-!
# The validator's environment operations against the semantics'

Each abstract operation of `Validate.lean` that succeeds on a state the variables agree with
(`EnvOK`) has a concrete counterpart in `Model.lean` that succeeds, and the results agree again.
-/

namespace Counted

set_option linter.deprecated false

variable {h : Heap} {P : Nat → Prop} {n : Nat}

theorem look_eq {a : AState} {x : Nat} {k : AK} (hl : look n a x = k) (hk : k ≠ .dead) :
    x < n ∧ a x = k := by
  unfold look at hl; split at hl
  · exact ⟨by assumption, hl⟩
  · exact absurd hl.symm hk

theorem EnvOK.len {a : AState} {env : List Bind} {L : List Nat} (he : EnvOK h P n a env L) :
    env.length = n := he.1

theorem EnvOK.at {a : AState} {env : List Bind} {L : List Nat} (he : EnvOK h P n a env L) {v : Nat}
    (hv : v < n) (hL : v ∉ L) : ∃ b, env[v]? = some b ∧ BindOK h P (a v) b := by
  have hv' : v < env.length := he.1 ▸ hv
  exact ⟨env[v], List.getElem?_eq_getElem hv', (he.2 v hv').2 hL⟩

theorem EnvOK.notL {a : AState} {env : List Bind} {L : List Nat} (he : EnvOK h P n a env L) {v : Nat}
    (hv : v < n) (ho : (a v).isOwn = false) : v ∉ L := by
  intro hL
  have hv' : v < env.length := he.1 ▸ hv
  obtain ⟨d, hd⟩ := ((he.2 v hv').1 hL).2
  rw [hd] at ho; simp [AK.isOwn] at ho

theorem BindOK.not_own {k : AK} {b : Bind} (hb : BindOK h P k b) (hk : k.isOwn = false) :
    b.isOwn = false := by
  cases k with
  | dead => exact hb
  | raw => obtain ⟨m, rfl⟩ := hb; rfl
  | own d => simp [AK.isOwn] at hk
  | bor d => obtain ⟨x, c, rfl, _⟩ := hb; rfl

/-- Changing one variable outside `L`. -/
theorem EnvOK.set {a : AState} {env : List Bind} {L : List Nat} (he : EnvOK h P n a env L) {t : Nat}
    (ht : t < n) (htL : t ∉ L) (k : AK) (b : Bind) (hb : BindOK h P k b) :
    EnvOK h P n (setA a t k) (env.set t b) L := by
  refine ⟨by simp [he.1], fun v hv => ?_⟩
  simp only [List.length_set] at hv
  by_cases e : v = t
  · subst e
    refine ⟨fun hL => absurd hL htL, fun _ => ?_⟩
    simp only [List.getElem_set_self, setA, ite_true]; exact hb
  · have := he.2 v hv
    simp only [List.getElem_set_ne (Ne.symm e), setA, e, ite_false]
    exact this

theorem readRaw_sim {a : AState} {env : List Bind} {L : List Nat} (he : EnvOK h P n a env L) {x : Nat}
    (hl : look n a x = .raw) : ∃ m, readRaw env x = some m ∧ env[x]? = some (.raw m) := by
  obtain ⟨hx, hax⟩ := look_eq hl (by simp)
  obtain ⟨b, hb, hk⟩ := he.at hx (he.notL hx (by simp [hax, AK.isOwn]))
  rw [hax] at hk; obtain ⟨m, rfl⟩ := hk
  exact ⟨m, by simp [readRaw, hb], hb⟩

theorem aTake_sim {a a1 : AState} {env : List Bind} (he : EnvOK h P n a env []) {x d : Nat}
    (ht : aTake n a x = some (d, a1)) :
    ∃ y c e1, takeOwn env x = some (y, e1) ∧ env[x]? = some (.own y) ∧ h y = some c ∧ c.desc = d ∧
      EnvOK h P n a1 e1 [] := by
  unfold aTake at ht
  split at ht
  next d' hl =>
    simp at ht; obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨hx, hax⟩ := look_eq hl (by simp)
    obtain ⟨b, hb, hk⟩ := he.at hx (by simp)
    rw [hax] at hk; obtain ⟨y, c, rfl, hy, hd⟩ := hk
    exact ⟨y, c, env.set x .none, by simp [takeOwn, hb], hb, hy, hd,
      he.set hx (by simp) .dead .none (by simp [BindOK, Bind.isOwn])⟩
  next => simp at ht

theorem aDef_sim {a a' : AState} {env : List Bind} {L : List Nat} (he : EnvOK h P n a env L) {t : Nat}
    {k : AK} (hd : aDef n a t k = some a') {b : Bind} (hb : BindOK h P k b) :
    ∃ e', defv env t b = some e' ∧ EnvOK h P n a' e' L := by
  unfold aDef at hd
  split at hd
  next hc =>
    simp at hd; subst hd
    obtain ⟨ht, hno⟩ := hc
    have htL := he.notL ht hno
    obtain ⟨b0, hb0, hk0⟩ := he.at ht htL
    have hb0o := hk0.not_own hno
    refine ⟨env.set t b, ?_, he.set ht htL k b hb⟩
    unfold defv; rw [hb0]
    cases b0 <;> simp_all [Bind.isOwn]
  next => simp at hd

theorem takeVals_cons_raw {env : List Bind} {x : Nat} {xs : List Nat} {m : Int}
    (hx : env[x]? = some (.raw m)) :
    takeVals env (x :: xs) = (takeVals env xs).map fun r => (.raw m :: r.1, r.2) := by
  simp [takeVals, hx]

theorem takeVals_cons_own {env : List Bind} {x : Nat} {xs : List Nat} {y : Nat}
    (hx : env[x]? = some (.own y)) :
    takeVals env (x :: xs) = (takeVals (env.set x .none) xs).map fun r => (.ref y :: r.1, r.2) := by
  simp [takeVals, hx]

theorem aVals_sim : ∀ {a a1 : AState} {env : List Bind} {xs : List Nat} {ks : List Kind},
    EnvOK h P n a env [] → aVals n a xs ks = some a1 →
    ∃ ws e1, takeVals env xs = some (ws, e1) ∧ FieldsOK h ks ws ∧ EnvOK h P n a1 e1 []
  | a, a1, env, [], [], he, hv => by
    simp [aVals] at hv; subst hv; exact ⟨[], env, rfl, trivial, he⟩
  | a, a1, env, x :: xs, .raw :: ks, he, hv => by
    simp only [aVals] at hv
    split at hv
    next hl =>
      obtain ⟨m, _, hx⟩ := readRaw_sim he hl
      obtain ⟨ws, e1, h1, h2, h3⟩ := aVals_sim he hv
      exact ⟨.raw m :: ws, e1, by rw [takeVals_cons_raw hx, h1]; rfl, ⟨⟨m, rfl⟩, h2⟩, h3⟩
    next => simp at hv
  | a, a1, env, x :: xs, .ref d :: ks, he, hv => by
    simp only [aVals] at hv
    split at hv
    next hl =>
      have ht : aTake n a x = some (d, setA a x .dead) := by simp [aTake, hl]
      obtain ⟨y, c, e0, ht', hx, hy, hd, he'⟩ := aTake_sim he ht
      obtain ⟨ws, e1, h1, h2, h3⟩ := aVals_sim he' hv
      have : e0 = env.set x .none := (takeOwn_some ht').2
      subst this
      exact ⟨.ref y :: ws, e1, by rw [takeVals_cons_own hx, h1]; rfl, ⟨⟨y, c, rfl, hy, hd⟩, h2⟩, h3⟩
    next => simp at hv
  | _, _, _, [], _ :: _, _, hv => by simp [aVals] at hv
  | _, _, _, _ :: _, [], _, hv => by simp [aVals] at hv

theorem takeVal_of_takeVals {env : List Bind} {y : Nat} {ws : List Word} {e : List Bind}
    (h1 : takeVals env [y] = some (ws, e)) : ∃ w, ws = [w] ∧ takeVal env y = some (w, e) := by
  obtain ⟨w, ws', e1, h2, h3, rfl⟩ := takeVals_cons h1
  simp [takeVals] at h3; obtain ⟨rfl, rfl⟩ := h3
  exact ⟨w, rfl, h2⟩

theorem FieldOK.bind {k : Kind} {w : Word} (hw : FieldOK h k w) : BindOK h P k.ak w.toBind := by
  cases k with
  | raw => obtain ⟨m, rfl⟩ := hw; exact ⟨m, rfl⟩
  | ref d => obtain ⟨b, c, rfl, hb, hd⟩ := hw; exact ⟨b, c, rfl, hb, hd⟩

theorem aDefs_sim {L : List Nat} : ∀ {a a' : AState} {env : List Bind} {ts : List Nat} {ks : List Kind}
    {ws : List Word}, EnvOK h P n a env L → aDefs n a ts ks = some a' → FieldsOK h ks ws →
    ∃ e', defvs env ts ws = some e' ∧ EnvOK h P n a' e' L
  | a, a', env, [], [], [], he, hd, _ => by simp [aDefs] at hd; subst hd; exact ⟨env, rfl, he⟩
  | a, a', env, t :: ts, k :: ks, w :: ws, he, hd, ⟨hw, hws⟩ => by
    simp only [aDefs] at hd
    cases h1 : aDef n a t k.ak with
    | none => simp [h1] at hd
    | some a1 =>
      simp [h1] at hd
      obtain ⟨e1, h2, h3⟩ := aDef_sim he h1 (hw.bind)
      obtain ⟨e', h4, h5⟩ := aDefs_sim h3 hd hws
      exact ⟨e', by simp [defvs, h2, h4], h5⟩
  | _, _, _, [], [], _ :: _, _, _, hf => hf.elim
  | _, _, _, [], _ :: _, _, _, hd, _ => by simp [aDefs] at hd
  | _, _, _, _ :: _, [], _, _, hd, _ => by simp [aDefs] at hd
  | _, _, _, _ :: _, _ :: _, [], _, _, hf => hf.elim

def loanKinds : List Param → List Kind
  | [] => []
  | q :: qs => if q.loan then q.kind :: loanKinds qs else loanKinds qs

theorem aLoans_sim : ∀ {a a2 : AState} {env : List Bind} {ps : List Param},
    EnvOK h P n a env [] → aLoans n a ps = some a2 →
    ∃ ls e2, takeLoans env ps = some (ls, e2) ∧ FieldsOK h (loanKinds ps) (ls.map .ref) ∧
      EnvOK h P n a2 e2 []
  | a, a2, env, [], he, hl => by simp [aLoans] at hl; subst hl; exact ⟨[], env, rfl, trivial, he⟩
  | a, a2, env, q :: qs, he, hl => by
    simp only [aLoans] at hl
    split at hl
    next hq =>
      split at hl
      next d hk =>
        split at hl
        next hlk =>
          have ht : aTake n a q.v = some (d, setA a q.v .dead) := by simp [aTake, hlk]
          obtain ⟨y, c, e0, ht', _, hy, hd, he'⟩ := aTake_sim he ht
          obtain ⟨ls, e2, h1, h2, h3⟩ := aLoans_sim he' hl
          refine ⟨y :: ls, e2, ?_, ?_, h3⟩
          · simp [takeLoans, hq, ht', h1]
          · simp only [loanKinds, hq, ite_true, hk, List.map_cons]
            exact ⟨⟨y, c, rfl, hy, hd⟩, h2⟩
        next => simp at hl
      next => simp at hl
    next hq =>
      obtain ⟨ls, e2, h1, h2, h3⟩ := aLoans_sim he hl
      exact ⟨ls, e2, by simp [takeLoans, hq, h1], by simpa [loanKinds, hq] using h2, h3⟩

theorem aNoOwn_sim {a : AState} {env : List Bind} (he : EnvOK h P n a env []) (hn : aNoOwn n a = true) :
    noOwn env = true := by
  unfold noOwn; rw [List.all_eq_true]
  intro b hb
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hb
  have hvn : v < n := he.1 ▸ hv
  have ha : (a v).isOwn = false := by
    unfold aNoOwn at hn; rw [List.all_eq_true] at hn
    have := hn v (List.mem_range.mpr hvn); simpa using this
  have := ((he.2 v hv).2 (by simp)).not_own ha
  simp [this]

theorem fits_sim {a b : AState} {env : List Bind} (he : EnvOK h P n a env []) (hf : fits n a b = true) :
    EnvOK h P n b env [] := by
  refine ⟨he.1, fun v hv => ⟨fun hL => by simp at hL, fun _ => ?_⟩⟩
  have hvn : v < n := he.1 ▸ hv
  have hk : fitsK (a v) (b v) = true := by
    unfold fits at hf; rw [List.all_eq_true] at hf; exact hf v (List.mem_range.mpr hvn)
  have hb := (he.2 v hv).2 (by simp)
  unfold fitsK at hk
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hk
  rcases hk with e | ⟨e1, e2⟩
  · rw [← e]; exact hb
  · rw [e1]
    show env[v].isOwn = false
    rcases e2 with e2 | e2
    · rw [e2] at hb; obtain ⟨m, hm⟩ := hb; rw [hm]; rfl
    · revert e2 hb; cases a v <;> simp
      intro hb; obtain ⟨x, c, hx, _⟩ := hb; rw [hx]; rfl

/-! ## Loans -/

def LoanAlign (n : Nat) (a : AState) : List Nat → List Kind → Prop
  | [], [] => True
  | v :: vs, k :: ks => (∃ d, k = .ref d ∧ look n a v = .own d) ∧ LoanAlign n a vs ks
  | _, _ => False

theorem argsOK_align {a : AState} {Lall : List Nat} : ∀ {ps : List Param} {args : List Arg},
    argsOK n a Lall ps args = true → LoanAlign n a (loanVars args) (loanKinds ps)
  | [], [], _ => trivial
  | q :: qs, g :: gs, h1 => by
    simp only [argsOK, Bool.and_eq_true] at h1
    obtain ⟨h2, h3⟩ := h1
    have ih := argsOK_align h3
    rcases q with ⟨qv, qk, ql⟩
    cases qk <;> cases ql <;> cases g <;> simp [argOK] at h2 <;>
      simp only [loanVars, loanKinds, ite_true, Bool.false_eq_true, ite_false] <;>
      first | exact ih | exact ⟨⟨_, rfl, h2⟩, ih⟩
  | [], _ :: _, h1 => by simp [argsOK] at h1
  | _ :: _, [], h1 => by simp [argsOK] at h1

theorem restoreLoans_sim {a : AState} : ∀ {vs : List Nat} {ks : List Kind} {ls : List Nat}
    {env : List Bind}, EnvOK h P n a env vs → LoanAlign n a vs ks → nodupB vs = true →
    FieldsOK h ks (ls.map .ref) → ∃ e', restoreLoans env vs ls = some e' ∧ EnvOK h P n a e' []
  | [], [], [], env, he, _, _, _ => ⟨env, rfl, he⟩
  | v :: vs, k :: ks, l :: ls, env, he, ⟨⟨d, hk, hl⟩, hal⟩, hnd, ⟨hf, hfs⟩ => by
    subst hk
    obtain ⟨hv, hav⟩ := look_eq hl (by simp)
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hnd
    have hv' : v < env.length := he.1 ▸ hv
    have hnone : env[v] = .none := ((he.2 v hv').1 (by simp)).1
    obtain ⟨b, c, hb, hc, hd⟩ := hf
    simp only [Word.ref.injEq] at hb; subst hb
    have he' : EnvOK h P n a (env.set v (.own l)) vs := by
      refine ⟨by simp [he.1], fun w hw => ?_⟩
      simp only [List.length_set] at hw
      by_cases e : w = v
      · subst e
        refine ⟨fun hL => absurd hL hnd.1, fun _ => ?_⟩
        simp only [List.getElem_set_self, hav]; exact ⟨l, c, rfl, hc, hd⟩
      · have := he.2 w hw
        simp only [List.getElem_set_ne (Ne.symm e)]
        exact ⟨fun hL => this.1 (by simp [hL]), fun hL => this.2 (by simp [e, hL])⟩
    obtain ⟨e', h1, h2⟩ := restoreLoans_sim he' hal hnd.2 hfs
    refine ⟨e', ?_, h2⟩
    simp only [restoreLoans]
    have : defv env v (.own l) = some (env.set v (.own l)) := by
      simp [defv, List.getElem?_eq_getElem hv', hnone]
    rw [this]; exact h1
  | [], [], _ :: _, _, _, _, _, hf => hf.elim
  | [], _ :: _, _, _, _, hal, _, _ => hal.elim
  | _ :: _, [], _, _, _, hal, _, _ => hal.elim
  | _ :: _, _ :: _, [], _, _, _, _, hf => hf.elim

end Counted
