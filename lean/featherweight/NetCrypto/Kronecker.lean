/-!
# Polynomial identities by Kronecker substitution

`check k e` decides, with a handful of big-integer operations, that a ring
expression `e` over the variables `0 .. k - 1` is the zero polynomial:

* `absB e` bounds the sum of the absolute values of the coefficients of `e`
  (all variables at one, subtraction counted as addition), so every
  coefficient of the expanded polynomial is below `N = 2 absB e + 1` in half;
* `degB i e` bounds the degree of `e` in variable `i`;
* variable `j` is replaced by `N ^ s_j`, `s_0 = 1`, `s_(j+1) = s_j (d_j + 1)`,
  and `evalI` evaluates `e` there in `Int`.

When the value is zero, every coefficient is zero (signed digits in base
`N ^ s_j` are unique), and `e` denotes zero in every commutative ring
(`check_sound`). The expanded polynomial is never computed: the proof works
with the dense normal form `HP` (nested coefficient lists), which only the
proof manipulates. The kernel evaluates `evalI`, `absB` and `degB`, written
with recursors so that `decide +kernel` runs them on shared subterms once.
-/
namespace NetCrypto.Kronecker
open Lean.Grind

/-- Ring expressions over numbered variables. -/
inductive PE where
  | num (k : Int)
  | var (i : Nat)
  | add (a b : PE)
  | sub (a b : PE)
  | mul (a b : PE)
  | pow (a : PE) (k : Nat)

section denote
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type} [CommRing α]

def PE.denote (xs : List α) : PE → α
  | .num k => Int.cast k
  | .var i => xs.getD i 0
  | .add a b => a.denote xs + b.denote xs
  | .sub a b => a.denote xs - b.denote xs
  | .mul a b => a.denote xs * b.denote xs
  | .pow a k => a.denote xs ^ k

end denote

/-! ### What the kernel evaluates -/

noncomputable def evalI (xs : List Int) (e : PE) : Int :=
  PE.rec (motive := fun _ => Int) (fun k => k) (fun i => xs.getD i 0)
    (fun _ _ a b => Int.add a b) (fun _ _ a b => Int.sub a b) (fun _ _ a b => Int.mul a b)
    (fun _ k a => Int.pow a k) e

noncomputable def absB (e : PE) : Nat :=
  PE.rec (motive := fun _ => Nat) (fun k => k.natAbs) (fun _ => 1)
    (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.mul a b)
    (fun _ k a => Nat.pow a k) e

noncomputable def degB (i : Nat) (e : PE) : Nat :=
  PE.rec (motive := fun _ => Nat) (fun _ => 0) (fun j => Bool.rec 0 1 (Nat.beq j i))
    (fun _ _ a b => Nat.max a b) (fun _ _ a b => Nat.max a b) (fun _ _ a b => Nat.add a b)
    (fun _ k a => Nat.mul k a) e

noncomputable def varsBelow (n : Nat) (e : PE) : Bool :=
  PE.rec (motive := fun _ => Bool) (fun _ => true) (fun j => Nat.blt j n)
    (fun _ _ a b => a.and b) (fun _ _ a b => a.and b) (fun _ _ a b => a.and b)
    (fun _ _ a => a) e

/-- The exponents `s_j`. -/
def sOf (d : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => sOf d j * (d j + 1)

/-- The substitution point `N ^ s_j` for `j < k`. -/
noncomputable def kronPt (N : Nat) (d : Nat → Nat) (k : Nat) : List Int :=
  (List.range k).map fun j => Int.ofNat (Nat.pow N (sOf d j))

noncomputable def check (k : Nat) (e : PE) : Bool :=
  (varsBelow k e).and
    (Int.beq' (evalI (kronPt (Nat.add (Nat.mul 2 (absB e)) 1) (fun i => degB i e) k) e) 0)

/-! ### Generic list operations -/

section lists
variable {T : Type}

def addL (f : T → T → T) : List T → List T → List T
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => f a b :: addL f as bs

def mulL (add mul : T → T → T) (zero : T) : List T → List T → List T
  | [], _ => []
  | c :: cs, ds => addL add (ds.map (mul c)) (zero :: mulL add mul zero cs ds)

def sumL (g : T → Nat) : List T → Nat
  | [] => 0
  | c :: cs => g c + sumL g cs

def hornerL {α : Type} [CommRing α] (g : T → α) (x : α) : List T → α
  | [] => 0
  | c :: cs => g c + x * hornerL g x cs

theorem length_addL (f : T → T → T) : ∀ (as bs : List T),
    (addL f as bs).length = max as.length bs.length
  | [], bs => by simp [addL]
  | a :: as, [] => by simp [addL]
  | a :: as, b :: bs => by simp [addL, length_addL f as bs, Nat.succ_max_succ]

theorem forall_addL (f : T → T → T) (P : T → Prop) (hf : ∀ a b, P a → P b → P (f a b)) :
    ∀ (as bs : List T), (∀ a ∈ as, P a) → (∀ b ∈ bs, P b) → ∀ c ∈ addL f as bs, P c
  | [], bs, _, hb => by simpa [addL] using hb
  | a :: as, [], ha, _ => by simpa [addL] using ha
  | a :: as, b :: bs, ha, hb => by
    intro c hc
    simp only [addL, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hf a b (ha a (by simp)) (hb b (by simp))
    · exact forall_addL f P hf as bs (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) c hc

theorem length_mulL (add mul : T → T → T) (zero : T) (ds : List T) : ∀ (cs : List T),
    (mulL add mul zero cs ds).length + 1 ≤ cs.length + max ds.length 1
  | [] => by simp only [mulL, List.length_nil]; omega
  | c :: cs => by
    have := length_mulL add mul zero ds cs
    simp only [mulL, length_addL, List.length_map, List.length_cons]
    omega

theorem forall_mulL (add mul : T → T → T) (zero : T) (P Pa Pb : T → Prop)
    (hadd : ∀ a b, P a → P b → P (add a b)) (hmul : ∀ a b, Pa a → Pb b → P (mul a b)) (hz : P zero)
    (ds : List T) (hd : ∀ b ∈ ds, Pb b) : ∀ (cs : List T), (∀ a ∈ cs, Pa a) →
      ∀ c ∈ mulL add mul zero cs ds, P c
  | [], _ => by simp [mulL]
  | c :: cs, hc => by
    simp only [mulL]
    apply forall_addL add P hadd
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact hmul c b (hc c (by simp)) (hd b hb)
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hz
      · exact forall_mulL add mul zero P Pa Pb hadd hmul hz ds hd cs (fun a ha => hc a (by simp [ha])) x hx

theorem le_sumL (g : T → Nat) : ∀ (cs : List T) (c : T), c ∈ cs → g c ≤ sumL g cs
  | [], _, h => by simp at h
  | a :: cs, c, h => by
    simp only [List.mem_cons] at h
    simp only [sumL]
    rcases h with rfl | h
    · omega
    · have := le_sumL g cs c h; omega

theorem sumL_addL (f : T → T → T) (g : T → Nat) (hf : ∀ a b, g (f a b) ≤ g a + g b) :
    ∀ (as bs : List T), sumL g (addL f as bs) ≤ sumL g as + sumL g bs
  | [], bs => by simp [addL, sumL]
  | a :: as, [] => by simp [addL, sumL]
  | a :: as, b :: bs => by
    simp only [addL, sumL]
    have := hf a b; have := sumL_addL f g hf as bs; omega

theorem sumL_map (mul : T → T → T) (g : T → Nat) (c : T) (hm : ∀ d, g (mul c d) ≤ g c * g d) :
    ∀ (ds : List T), sumL g (ds.map (mul c)) ≤ g c * sumL g ds
  | [] => by simp [sumL]
  | d :: ds => by
    simp only [List.map_cons, sumL, Nat.mul_add]
    have := hm d; have := sumL_map mul g c hm ds; omega

theorem sumL_mulL (add mul : T → T → T) (zero : T) (g : T → Nat)
    (hadd : ∀ a b, g (add a b) ≤ g a + g b) (hmul : ∀ a b, g (mul a b) ≤ g a * g b) (hz : g zero = 0)
    (ds : List T) : ∀ (cs : List T), sumL g (mulL add mul zero cs ds) ≤ sumL g cs * sumL g ds
  | [] => by simp [mulL, sumL]
  | c :: cs => by
    simp only [mulL, sumL]
    have h1 := sumL_addL add g hadd (ds.map (mul c)) (zero :: mulL add mul zero cs ds)
    have h2 := sumL_map mul g c (fun d => hmul c d) ds
    have h3 := sumL_mulL add mul zero g hadd hmul hz ds cs
    simp only [sumL, hz] at h1
    rw [Nat.add_mul]
    omega

section ring
variable {α : Type} [CommRing α]

theorem hornerL_nil (g : T → α) (x : α) : hornerL g x [] = 0 := rfl
theorem hornerL_cons (g : T → α) (x : α) (c : T) (cs : List T) :
    hornerL g x (c :: cs) = g c + x * hornerL g x cs := rfl

theorem hornerL_zero (g : T → α) (x : α) : ∀ (cs : List T), (∀ c ∈ cs, g c = 0) → hornerL g x cs = 0
  | [], _ => rfl
  | c :: cs, h => by
    rw [hornerL_cons, h c (by simp), hornerL_zero g x cs (fun y hy => h y (by simp [hy]))]
    grind

theorem hornerL_addL (f : T → T → T) (g : T → α) (x : α) (hf : ∀ a b, g (f a b) = g a + g b) :
    ∀ (as bs : List T), hornerL g x (addL f as bs) = hornerL g x as + hornerL g x bs
  | [], bs => by simp only [addL, hornerL]; grind
  | a :: as, [] => by simp only [addL, hornerL]; grind
  | a :: as, b :: bs => by
    simp only [addL, hornerL]
    rw [hf, hornerL_addL f g x hf as bs]
    grind

theorem hornerL_map (mul : T → T → T) (g : T → α) (x : α) (c : T) (hm : ∀ d, g (mul c d) = g c * g d) :
    ∀ (ds : List T), hornerL g x (ds.map (mul c)) = g c * hornerL g x ds
  | [] => by simp only [List.map_nil, hornerL]; grind
  | d :: ds => by
    simp only [List.map_cons, hornerL]
    rw [hm, hornerL_map mul g x c hm ds]
    grind

theorem hornerL_mulL (add mul : T → T → T) (zero : T) (g : T → α) (x : α)
    (hadd : ∀ a b, g (add a b) = g a + g b) (hmul : ∀ a b, g (mul a b) = g a * g b) (hz : g zero = 0)
    (ds : List T) : ∀ (cs : List T),
      hornerL g x (mulL add mul zero cs ds) = hornerL g x cs * hornerL g x ds
  | [] => by simp only [mulL, hornerL]; grind
  | c :: cs => by
    simp only [mulL, hornerL]
    rw [hornerL_addL add g x hadd, hornerL_map mul g x c (fun d => hmul c d)]
    simp only [hornerL]
    rw [hz, hornerL_mulL add mul zero g x hadd hmul hz ds cs]
    grind

end ring
end lists

/-! ### Dense normal forms -/

/-- Polynomials in the variables `0 .. k - 1`: level `k + 1` is a list of
coefficients of powers of variable `k`. -/
abbrev HP (k : Nat) : Type := Nat.rec (motive := fun _ => Type) Int (fun _ T => List T) k

def HP.zero : (k : Nat) → HP k
  | 0 => (0 : Int)
  | k + 1 => ([] : List (HP k))

def HP.const : (k : Nat) → Int → HP k
  | 0, c => c
  | k + 1, c => [HP.const k c]

def HP.add : (k : Nat) → HP k → HP k → HP k
  | 0, a, b => Int.add a b
  | k + 1, as, bs => addL (HP.add k) as bs

def HP.mul : (k : Nat) → HP k → HP k → HP k
  | 0, a, b => Int.mul a b
  | k + 1, as, bs => mulL (HP.add k) (HP.mul k) (HP.zero k) as bs

def HP.var : (k : Nat) → Nat → HP k
  | 0, _ => (0 : Int)
  | k + 1, i => if i = k then [HP.zero k, HP.const k 1] else [HP.var k i]

def HP.pow (k : Nat) (a : HP k) : Nat → HP k
  | 0 => HP.const k 1
  | n + 1 => HP.mul k (HP.pow k a n) a

def toHP (k : Nat) : PE → HP k
  | .num c => HP.const k c
  | .var i => HP.var k i
  | .add a b => HP.add k (toHP k a) (toHP k b)
  | .sub a b => HP.add k (toHP k a) (HP.mul k (HP.const k (-1)) (toHP k b))
  | .mul a b => HP.mul k (toHP k a) (toHP k b)
  | .pow a n => HP.pow k (toHP k a) n

section hpdenote
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type} [CommRing α]

def HP.denote (xs : List α) : (k : Nat) → HP k → α
  | 0, c => Int.cast (R := α) c
  | k + 1, cs => hornerL (HP.denote xs k) (xs.getD k 0) cs

variable (xs : List α)

theorem denote_zero : ∀ k, HP.denote xs k (HP.zero k) = 0
  | 0 => Ring.intCast_zero
  | _ + 1 => rfl

theorem denote_const : ∀ k (c : Int), HP.denote xs k (HP.const k c) = Int.cast (R := α) c
  | 0, _ => rfl
  | k + 1, c => by
    show hornerL (HP.denote xs k) _ [HP.const k c] = _
    simp only [hornerL, denote_const k c, Semiring.mul_zero, Semiring.add_zero]

theorem denote_add : ∀ k (a b : HP k), HP.denote xs k (HP.add k a b) = HP.denote xs k a + HP.denote xs k b
  | 0, a, b => by
    show Int.cast (R := α) (Int.add a b) = Int.cast (R := α) a + Int.cast (R := α) b
    exact Ring.intCast_add a b
  | k + 1, a, b => hornerL_addL (HP.add k) (HP.denote xs k) _ (denote_add k) a b

theorem denote_mul : ∀ k (a b : HP k), HP.denote xs k (HP.mul k a b) = HP.denote xs k a * HP.denote xs k b
  | 0, a, b => by
    show Int.cast (R := α) (Int.mul a b) = Int.cast (R := α) a * Int.cast (R := α) b
    exact Ring.intCast_mul a b
  | k + 1, a, b => hornerL_mulL (HP.add k) (HP.mul k) (HP.zero k) (HP.denote xs k) _
      (denote_add xs k) (denote_mul k) (denote_zero xs k) b a

theorem denote_var : ∀ k i, i < k → HP.denote xs k (HP.var k i) = xs.getD i 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
    by_cases e : i = k
    · subst e
      show hornerL (HP.denote xs i) _ (if i = i then [HP.zero i, HP.const i 1] else _) = _
      rw [if_pos rfl, hornerL_cons, hornerL_cons, hornerL_nil, denote_zero, denote_const, Ring.intCast_one]
      grind
    · show hornerL (HP.denote xs k) _ (if i = k then _ else [HP.var k i]) = _
      rw [if_neg e, hornerL_cons, hornerL_nil, denote_var k i (by omega)]
      grind

theorem denote_pow (k : Nat) (a : HP k) : ∀ n, HP.denote xs k (HP.pow k a n) = HP.denote xs k a ^ n
  | 0 => by simp [HP.pow, denote_const, Ring.intCast_one, Semiring.pow_zero]
  | n + 1 => by
    simp only [HP.pow, denote_mul, denote_pow k a n, Semiring.pow_succ]

theorem toHP_denote (k : Nat) : ∀ (e : PE), varsBelow k e = true → HP.denote xs k (toHP k e) = e.denote xs
  | .num c, _ => denote_const xs k c
  | .var i, h => by
    have : i < k := Nat.blt_eq.mp h
    exact denote_var xs k i this
  | .add a b, h => by
    have h' : varsBelow k a = true ∧ varsBelow k b = true := by
      simpa [varsBelow, Bool.and_eq_true] using h
    simp only [toHP, denote_add, toHP_denote k a h'.1, toHP_denote k b h'.2, PE.denote]
  | .sub a b, h => by
    have h' : varsBelow k a = true ∧ varsBelow k b = true := by
      simpa [varsBelow, Bool.and_eq_true] using h
    simp only [toHP, denote_add, denote_mul, denote_const, toHP_denote k a h'.1, toHP_denote k b h'.2,
      PE.denote, Ring.intCast_neg, Ring.intCast_one]
    grind
  | .mul a b, h => by
    have h' : varsBelow k a = true ∧ varsBelow k b = true := by
      simpa [varsBelow, Bool.and_eq_true] using h
    simp only [toHP, denote_mul, toHP_denote k a h'.1, toHP_denote k b h'.2, PE.denote]
  | .pow a n, h => by
    have h' : varsBelow k a = true := h
    simp only [toHP, denote_pow, toHP_denote k a h', PE.denote]

end hpdenote

/-! ### Coefficient bounds -/

def HP.l1 : (k : Nat) → HP k → Nat
  | 0, c => Int.natAbs c
  | k + 1, cs => sumL (HP.l1 k) cs

theorem l1_zero : ∀ k, HP.l1 k (HP.zero k) = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem l1_const : ∀ k (c : Int), HP.l1 k (HP.const k c) = c.natAbs
  | 0, _ => rfl
  | k + 1, c => by show HP.l1 k (HP.const k c) + 0 = _; rw [l1_const k c]; rfl

theorem l1_add : ∀ k (a b : HP k), HP.l1 k (HP.add k a b) ≤ HP.l1 k a + HP.l1 k b
  | 0, a, b => Int.natAbs_add_le (a : Int) b
  | k + 1, a, b => sumL_addL (HP.add k) (HP.l1 k) (l1_add k) a b

theorem l1_mul : ∀ k (a b : HP k), HP.l1 k (HP.mul k a b) ≤ HP.l1 k a * HP.l1 k b
  | 0, a, b => Nat.le_of_eq (Int.natAbs_mul (a : Int) b)
  | k + 1, a, b => sumL_mulL (HP.add k) (HP.mul k) (HP.zero k) (HP.l1 k) (l1_add k) (l1_mul k) (l1_zero k) b a

theorem l1_var : ∀ k i, HP.l1 k (HP.var k i) ≤ 1
  | 0, _ => Nat.zero_le _
  | k + 1, i => by
    by_cases e : i = k
    · show sumL (HP.l1 k) (if i = k then _ else _) ≤ 1
      rw [if_pos e]; simp only [sumL, l1_zero, l1_const]; decide
    · show sumL (HP.l1 k) (if i = k then _ else _) ≤ 1
      rw [if_neg e]; simp only [sumL]; have := l1_var k i; omega

theorem l1_pow (k : Nat) (a : HP k) : ∀ n, HP.l1 k (HP.pow k a n) ≤ HP.l1 k a ^ n
  | 0 => by simp [HP.pow, l1_const]
  | n + 1 => by
    simp only [HP.pow, Nat.pow_succ]
    exact Nat.le_trans (l1_mul k _ _) (Nat.mul_le_mul_right _ (l1_pow k a n))

theorem toHP_l1 (k : Nat) : ∀ (e : PE), HP.l1 k (toHP k e) ≤ absB e
  | .num c => by simp [toHP, l1_const, absB]
  | .var i => l1_var k i
  | .add a b => Nat.le_trans (l1_add k _ _) (Nat.add_le_add (toHP_l1 k a) (toHP_l1 k b))
  | .sub a b => by
    refine Nat.le_trans (l1_add k _ _) (Nat.add_le_add (toHP_l1 k a) ?_)
    refine Nat.le_trans (l1_mul k _ _) ?_
    rw [l1_const]; show 1 * _ ≤ _; rw [Nat.one_mul]; exact toHP_l1 k b
  | .mul a b => Nat.le_trans (l1_mul k _ _) (Nat.mul_le_mul (toHP_l1 k a) (toHP_l1 k b))
  | .pow a n => Nat.le_trans (l1_pow k _ n) (Nat.pow_le_pow_left (toHP_l1 k a) n)

/-- Every leaf coefficient is at most `M` in absolute value. -/
def HP.Leaves : (k : Nat) → HP k → Nat → Prop
  | 0, c, M => c.natAbs ≤ M
  | k + 1, cs, M => ∀ c ∈ cs, HP.Leaves k c M

theorem leaves_mono : ∀ k (h : HP k) (M M' : Nat), M ≤ M' → HP.Leaves k h M → HP.Leaves k h M'
  | 0, _, _, _, hm, h => Nat.le_trans h hm
  | k + 1, _, M, M', hm, h => fun c hc => leaves_mono k c M M' hm (h c hc)

theorem leaves_l1 : ∀ k (h : HP k), HP.Leaves k h (HP.l1 k h)
  | 0, _ => Nat.le_refl _
  | k + 1, cs => fun c hc => leaves_mono k c _ _ (le_sumL (HP.l1 k) cs c hc) (leaves_l1 k c)

/-! ### Degree bounds -/

/-- The lists at level `j + 1` have at most `d j + 1` entries. -/
def HP.Bnd : (k : Nat) → (Nat → Nat) → HP k → Prop
  | 0, _, _ => True
  | k + 1, d, cs => cs.length ≤ d k + 1 ∧ ∀ c ∈ cs, HP.Bnd k d c

theorem bnd_mono : ∀ k (d d' : Nat → Nat) (h : HP k), (∀ i, d i ≤ d' i) → HP.Bnd k d h → HP.Bnd k d' h
  | 0, _, _, _, _, _ => trivial
  | k + 1, d, d', _, hd, ⟨l, hc⟩ => ⟨Nat.le_trans l (Nat.add_le_add_right (hd k) 1),
      fun c m => bnd_mono k d d' c hd (hc c m)⟩

theorem bnd_zero : ∀ k (d : Nat → Nat), HP.Bnd k d (HP.zero k)
  | 0, _ => trivial
  | _ + 1, _ => ⟨Nat.zero_le _, fun _ h => by simp [HP.zero] at h⟩

theorem bnd_const : ∀ k (d : Nat → Nat) (c : Int), HP.Bnd k d (HP.const k c)
  | 0, _, _ => trivial
  | k + 1, d, c => ⟨by show 1 ≤ _; omega, fun x hx => by
      change x ∈ [HP.const k c] at hx
      simp only [List.mem_singleton] at hx; subst hx; exact bnd_const k d c⟩

theorem bnd_add : ∀ k (d : Nat → Nat) (a b : HP k), HP.Bnd k d a → HP.Bnd k d b → HP.Bnd k d (HP.add k a b)
  | 0, _, _, _, _, _ => trivial
  | k + 1, d, a, b, ⟨la, ha⟩, ⟨lb, hb⟩ => by
    refine ⟨?_, forall_addL (HP.add k) (HP.Bnd k d) (bnd_add k d) a b ha hb⟩
    show (addL (HP.add k) a b).length ≤ _
    rw [length_addL]; omega

theorem bnd_mul : ∀ k (da db : Nat → Nat) (a b : HP k), HP.Bnd k da a → HP.Bnd k db b →
    HP.Bnd k (fun i => da i + db i) (HP.mul k a b)
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, da, db, a, b, ⟨la, ha⟩, ⟨lb, hb⟩ => by
    refine ⟨?_, forall_mulL (HP.add k) (HP.mul k) (HP.zero k) (HP.Bnd k (fun i => da i + db i))
      (HP.Bnd k da) (HP.Bnd k db) (bnd_add k _) (bnd_mul k da db) (bnd_zero k _) b hb a ha⟩
    show (mulL (HP.add k) (HP.mul k) (HP.zero k) a b).length ≤ _
    have := length_mulL (HP.add k) (HP.mul k) (HP.zero k) b a
    have : max b.length 1 ≤ db k + 1 := by omega
    show _ ≤ da k + db k + 1
    omega

theorem bnd_var : ∀ k i, HP.Bnd k (fun j => if j = i then 1 else 0) (HP.var k i)
  | 0, _ => trivial
  | k + 1, i => by
    by_cases e : i = k
    · show HP.Bnd (k + 1) _ (if i = k then _ else _)
      rw [if_pos e]
      refine ⟨by simp [e], fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact bnd_zero k _
      · exact bnd_const k _ _
    · show HP.Bnd (k + 1) _ (if i = k then _ else _)
      rw [if_neg e]
      refine ⟨by simp, fun c hc => ?_⟩
      simp only [List.mem_singleton] at hc; subst hc; exact bnd_var k i

theorem bnd_pow (k : Nat) (d : Nat → Nat) (a : HP k) (ha : HP.Bnd k d a) :
    ∀ n, HP.Bnd k (fun i => n * d i) (HP.pow k a n)
  | 0 => bnd_const k _ 1
  | n + 1 => by
    have := bnd_mul k _ d _ a (bnd_pow k d a ha n) ha
    refine bnd_mono k _ _ _ (fun i => ?_) this
    simp only [Nat.succ_mul]; omega

theorem degB_num (i : Nat) (c : Int) : degB i (.num c) = 0 := rfl
theorem degB_add (i : Nat) (a b : PE) : degB i (.add a b) = max (degB i a) (degB i b) := rfl
theorem degB_sub (i : Nat) (a b : PE) : degB i (.sub a b) = max (degB i a) (degB i b) := rfl
theorem degB_mul (i : Nat) (a b : PE) : degB i (.mul a b) = degB i a + degB i b := rfl
theorem degB_pow (i : Nat) (a : PE) (n : Nat) : degB i (.pow a n) = n * degB i a := rfl
theorem degB_var (i j : Nat) : degB i (.var j) = if j = i then 1 else 0 := by
  show (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq j i)) = _
  by_cases h : j = i
  · subst h; simp
  · have : Nat.beq j i = false := by
      cases hh : Nat.beq j i
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [this, if_neg h]

theorem toHP_bnd (k : Nat) : ∀ (e : PE), HP.Bnd k (fun i => degB i e) (toHP k e)
  | .num c => bnd_const k _ c
  | .var j => by
    have := bnd_var k j
    refine bnd_mono k _ _ _ (fun i => ?_) this
    rw [degB_var]; by_cases h : i = j <;> simp [h, eq_comm]
  | .add a b => by
    apply bnd_add
    · exact bnd_mono k _ _ _ (fun i => by rw [degB_add]; omega) (toHP_bnd k a)
    · exact bnd_mono k _ _ _ (fun i => by rw [degB_add]; omega) (toHP_bnd k b)
  | .sub a b => by
    apply bnd_add
    · exact bnd_mono k _ _ _ (fun i => by rw [degB_sub]; omega) (toHP_bnd k a)
    · have := bnd_mul k (fun _ => 0) _ _ _ (bnd_const k _ (-1)) (toHP_bnd k b)
      exact bnd_mono k _ _ _ (fun i => by simp only [degB_sub]; omega) this
  | .mul a b => bnd_mul k _ _ _ _ (toHP_bnd k a) (toHP_bnd k b)
  | .pow a n => bnd_pow k _ _ (toHP_bnd k a) n

/-! ### Signed digits -/

section kron
attribute [local instance] Semiring.natCast Ring.intCast

theorem intCast_int (c : Int) : (Int.cast (R := Int) c) = c := rfl

theorem horner_bound {T : Type} (g : T → Int) (B : Nat) : ∀ (cs : List T),
    (∀ c ∈ cs, 2 * (g c).natAbs < B) → 2 * (hornerL g (B : Int) cs).natAbs + 1 ≤ B ^ cs.length
  | [], _ => by simp [hornerL]
  | c :: cs, h => by
    have ih := horner_bound g B cs (fun x hx => h x (by simp [hx]))
    have hc := h c (by simp)
    simp only [hornerL, List.length_cons, Nat.pow_succ]
    have t1 : (g c + (B : Int) * hornerL g (B : Int) cs).natAbs ≤
        (g c).natAbs + B * (hornerL g (B : Int) cs).natAbs := by
      refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_refl _
    have t2 : B * (2 * (hornerL g (B : Int) cs).natAbs + 1) ≤ B * B ^ cs.length :=
      Nat.mul_le_mul_left B ih
    rw [Nat.mul_comm (B ^ cs.length) B]
    rw [Nat.mul_add, Nat.mul_one] at t2
    have : B * (2 * (hornerL g (B : Int) cs).natAbs) = 2 * (B * (hornerL g (B : Int) cs).natAbs) := by
      rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
    omega

theorem horner_digits {T : Type} (g : T → Int) (B : Nat) : ∀ (cs : List T),
    (∀ c ∈ cs, 2 * (g c).natAbs < B) → hornerL g (B : Int) cs = 0 → ∀ c ∈ cs, g c = 0
  | [], _, _ => by simp
  | c :: cs, h, z => by
    have hc := h c (by simp)
    simp only [hornerL] at z
    have rest : hornerL g (B : Int) cs = 0 := by
      apply Classical.byContradiction; intro ne
      have : 1 ≤ (hornerL g (B : Int) cs).natAbs := by
        have := Int.natAbs_pos.mpr ne; omega
      have e1 : (g c).natAbs = ((B : Int) * hornerL g (B : Int) cs).natAbs := by
        have : g c = -((B : Int) * hornerL g (B : Int) cs) := by omega
        rw [this, Int.natAbs_neg]
      rw [Int.natAbs_mul, Int.natAbs_natCast] at e1
      have : B ≤ B * (hornerL g (B : Int) cs).natAbs := by
        have := Nat.mul_le_mul_left B this; simpa using this
      omega
    rw [rest] at z
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have : (B : Int) * 0 = 0 := by simp
      omega
    · exact horner_digits g B cs (fun y hy => h y (by simp [hy])) rest x hx

/-- The substitution point: entry `j` is `N ^ s_j`. -/
def PtOK (N : Nat) (d : Nat → Nat) (xs : List Int) (k : Nat) : Prop :=
  ∀ j < k, xs.getD j 0 = ((N ^ sOf d j : Nat) : Int)

theorem eval_bound (N M : Nat) (d : Nat → Nat) (xs : List Int) (hN : 2 * M < N) :
    ∀ k (h : HP k), PtOK N d xs k → HP.Bnd k d h → HP.Leaves k h M →
      2 * (HP.denote xs k h).natAbs < N ^ sOf d k
  | 0, c, _, _, hl => by
    show 2 * (Int.cast (R := Int) c).natAbs < N ^ 1
    rw [intCast_int, Nat.pow_one]; have : c.natAbs ≤ M := hl; omega
  | k + 1, cs, hp, ⟨len, hb⟩, hl => by
    show 2 * (hornerL (HP.denote xs k) (xs.getD k 0) cs).natAbs < N ^ (sOf d k * (d k + 1))
    rw [hp k (by omega), Nat.pow_mul]
    have each : ∀ c ∈ cs, 2 * (HP.denote xs k c).natAbs < N ^ sOf d k :=
      fun c m => eval_bound N M d xs hN k c (fun j hj => hp j (by omega)) (hb c m) (hl c m)
    have := horner_bound (HP.denote xs k) (N ^ sOf d k) cs each
    have pos : 1 ≤ N ^ sOf d k := by apply Nat.pow_pos; omega
    have : (N ^ sOf d k) ^ cs.length ≤ (N ^ sOf d k) ^ (d k + 1) := Nat.pow_le_pow_right pos len
    omega

theorem eval_zero (N M : Nat) (d : Nat → Nat) (xs : List Int) (hN : 2 * M < N) :
    ∀ k (h : HP k), PtOK N d xs k → HP.Bnd k d h → HP.Leaves k h M → HP.denote xs k h = 0 →
      ∀ {α : Type} [CommRing α] (ys : List α), HP.denote ys k h = 0
  | 0, c, _, _, _, z, α, _, ys => by
    have : @Eq Int c 0 := z
    show Int.cast (R := α) c = 0
    rw [this, Ring.intCast_zero]
  | k + 1, cs, hp, ⟨_, hb⟩, hl, z, α, _, ys => by
    have z' : hornerL (HP.denote xs k) ((N ^ sOf d k : Nat) : Int) cs = 0 := by
      rw [← hp k (by omega)]; exact z
    have each : ∀ c ∈ cs, 2 * (HP.denote xs k c).natAbs < N ^ sOf d k :=
      fun c m => eval_bound N M d xs hN k c (fun j hj => hp j (by omega)) (hb c m) (hl c m)
    have zs := horner_digits (HP.denote xs k) (N ^ sOf d k) cs each z'
    have all : ∀ c ∈ cs, HP.denote ys k c = 0 :=
      fun c m => eval_zero N M d xs hN k c (fun j hj => hp j (by omega)) (hb c m) (hl c m) (zs c m) ys
    show hornerL (HP.denote ys k) _ cs = 0
    exact hornerL_zero _ _ cs all

end kron

/-! ### Soundness of `check` -/

theorem evalI_eq (xs : List Int) : ∀ (e : PE), evalI xs e = e.denote xs
  | .num _ => rfl
  | .var _ => rfl
  | .add a b => by show Int.add (evalI xs a) (evalI xs b) = _; rw [evalI_eq xs a, evalI_eq xs b]; rfl
  | .sub a b => by show Int.sub (evalI xs a) (evalI xs b) = _; rw [evalI_eq xs a, evalI_eq xs b]; rfl
  | .mul a b => by show Int.mul (evalI xs a) (evalI xs b) = _; rw [evalI_eq xs a, evalI_eq xs b]; rfl
  | .pow a n => by show Int.pow (evalI xs a) n = _; rw [evalI_eq xs a]; rfl

theorem kronPt_ok (N : Nat) (d : Nat → Nat) (k : Nat) : PtOK N d (kronPt N d k) k := by
  intro j hj
  simp [kronPt, List.getD_eq_getElem?_getD, hj]

/-- A passing check proves that the expression is zero in every commutative ring. -/
theorem check_sound {k : Nat} {e : PE} (h : check k e = true) {α : Type} [CommRing α] (ys : List α) :
    e.denote ys = 0 := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hv, hz⟩ := h
  have hz : evalI (kronPt (2 * absB e + 1) (fun i => degB i e) k) e = 0 := by
    have := (Int.beq'_eq _ _ ▸ hz : _); exact this
  let xs := kronPt (2 * absB e + 1) (fun i => degB i e) k
  have z : HP.denote xs k (toHP k e) = 0 := by
    rw [toHP_denote xs k e hv, ← evalI_eq]; exact hz
  have := eval_zero (2 * absB e + 1) (absB e) (fun i => degB i e) xs (by omega) k (toHP k e)
    (kronPt_ok _ _ k) (toHP_bnd k e) (leaves_mono k _ _ _ (toHP_l1 k e) (leaves_l1 k _)) z ys
  rwa [toHP_denote ys k e hv] at this

end NetCrypto.Kronecker
