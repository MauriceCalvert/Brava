/-!
Primality of the P-256 moduli, and Fermat's little theorem.

`inverse_rep` (P256Domain) computes an inverse as `x ^ (m - 2)`, which is
correct when `m` is prime. This file proves, with the core library only:

* `fermat`: for a prime `q` and `a` not divisible by `q`,
  `a ^ (q - 1) % q = 1`. The proof is the binomial one:
  `(x + 1) ^ q ≡ x ^ q + 1 (mod q)`, so `x ^ q ≡ x` by induction.
* `pocklington`: `N` is prime when `a ^ (N - 1) ≡ 1 (mod N)` and, for
  distinct primes `q` dividing `N - 1` whose product `F` has `F * F > N`,
  `a ^ ((N - 1) / q) - 1` is coprime to `N`.
* `prime_of_trial`: a small prime by trial division.

The certificates for `p` and `n` themselves are in `P256Certificates`.
-/
namespace NetCrypto.P256Prime

def IsPrime (q : Nat) : Prop := 2 ≤ q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

/-! ### Divisibility facts -/

theorem coprime_of_prime_not_dvd {q a : Nat} (hq : IsPrime q) (h : ¬ q ∣ a) :
    Nat.Coprime q a := by
  rcases hq.2 (Nat.gcd q a) (Nat.gcd_dvd_left q a) with g | g
  · exact g
  · exact absurd (g ▸ Nat.gcd_dvd_right q a) h

theorem prime_dvd_mul {q a b : Nat} (hq : IsPrime q) (h : q ∣ a * b) : q ∣ a ∨ q ∣ b := by
  by_cases ha : q ∣ a
  · exact Or.inl ha
  · exact Or.inr ((coprime_of_prime_not_dvd hq ha).dvd_of_dvd_mul_left h)

theorem not_dvd_of_pos_lt {q k : Nat} (h0 : 0 < k) (hk : k < q) : ¬ q ∣ k := by
  intro h
  have := Nat.le_of_dvd h0 h
  omega

/-- Every number from 2 has a prime factor. -/
theorem exists_prime_factor : ∀ m, 2 ≤ m → ∃ q, IsPrime q ∧ q ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases hp : ∀ d, d ∣ m → d = 1 ∨ d = m
    · exact ⟨m, ⟨hm, hp⟩, Nat.dvd_refl m⟩
    · simp only [Classical.not_forall, not_or] at hp
      obtain ⟨d, hd, h1, hm'⟩ := hp
      have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have dle : d ≤ m := Nat.le_of_dvd (by omega) hd
      obtain ⟨q, hq, hqd⟩ := ih d (by omega) (by omega)
      exact ⟨q, hq, Nat.dvd_trans hqd hd⟩

/-! ### The binomial theorem -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt (n := n) (k := k) (by omega),
      choose_eq_zero_of_lt (n := n) (k := k + 1) (by omega)]

theorem choose_one : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose]; rw [choose_one n]; omega

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [choose]; rw [choose_self n, choose_eq_zero_of_lt (by omega)]

theorem succ_mul_choose : ∀ n k : Nat, (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    simp only [choose]
    rw [choose_one]; omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    have e1 : choose (n + 1 + 1) (k + 1 + 1) = choose (n + 1) (k + 1) + choose (n + 1) (k + 1 + 1) := rfl
    have e2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [e1, e2]
    rw [e2] at h1
    grind

/-- `sumTo m f = f 0 + ... + f (m - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumTo m f + f m

theorem sumTo_shift (f : Nat → Nat) : ∀ m, sumTo (m + 1) f = f 0 + sumTo m (fun k => f (k + 1))
  | 0 => by simp [sumTo]
  | m + 1 => by
    rw [sumTo, sumTo_shift f m, sumTo]
    omega

theorem sumTo_add (f g : Nat → Nat) : ∀ m, sumTo m (fun k => f k + g k) = sumTo m f + sumTo m g
  | 0 => rfl
  | m + 1 => by simp only [sumTo, sumTo_add f g m]; omega

theorem sumTo_mul (c : Nat) (f : Nat → Nat) : ∀ m, c * sumTo m f = sumTo m (fun k => c * f k)
  | 0 => by simp [sumTo]
  | m + 1 => by simp only [sumTo, Nat.mul_add, sumTo_mul c f m]

theorem sumTo_congr {f g : Nat → Nat} : ∀ m, (∀ k, k < m → f k = g k) → sumTo m f = sumTo m g
  | 0, _ => rfl
  | m + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr m (fun k hk => h k (by omega)), h m (by omega)]

theorem dvd_sumTo {q : Nat} {f : Nat → Nat} : ∀ m, (∀ k, k < m → q ∣ f k) → q ∣ sumTo m f
  | 0, _ => Nat.dvd_zero q
  | m + 1, h => Nat.dvd_add (dvd_sumTo m (fun k hk => h k (by omega))) (h m (by omega))

theorem binomial (x : Nat) : ∀ n, (x + 1) ^ n = sumTo (n + 1) (fun k => choose n k * x ^ k)
  | 0 => by simp [sumTo, choose]
  | n + 1 => by
    rw [Nat.pow_succ, binomial x n]
    -- right side: split off k = 0 and Pascal's rule
    rw [sumTo_shift _ (n + 1)]
    simp only [choose, Nat.pow_zero, Nat.mul_one]
    have pascal : sumTo (n + 1) (fun k => (choose n k + choose n (k + 1)) * x ^ (k + 1)) =
        sumTo (n + 1) (fun k => x * (choose n k * x ^ k)) +
          sumTo (n + 1) (fun k => choose n (k + 1) * x ^ (k + 1)) := by
      rw [← sumTo_add]
      apply sumTo_congr
      intro k _
      rw [Nat.add_mul, Nat.pow_succ]
      ac_rfl
    rw [pascal, ← sumTo_mul]
    have tail : 1 + sumTo (n + 1) (fun k => choose n (k + 1) * x ^ (k + 1)) =
        sumTo (n + 1) (fun k => choose n k * x ^ k) := by
      have s := sumTo_shift (fun k => choose n k * x ^ k) (n + 1)
      simp only [choose, Nat.pow_zero, Nat.mul_one] at s
      rw [sumTo] at s
      rw [choose_eq_zero_of_lt (n := n) (k := n + 1) (by omega)] at s
      omega
    rw [Nat.mul_add, Nat.mul_one]
    have hc : sumTo (n + 1) (fun k => choose n k * x ^ k) * x = x * sumTo (n + 1) (fun k => choose n k * x ^ k) :=
      Nat.mul_comm _ _
    omega

theorem sumTo_ends (f : Nat → Nat) (m : Nat) :
    sumTo (m + 2) f = f 0 + sumTo m (fun k => f (k + 1)) + f (m + 1) := by
  rw [sumTo, sumTo_shift]

/-! ### Fermat's little theorem -/

theorem prime_dvd_choose {q k : Nat} (hq : IsPrime q) (h0 : 0 < k) (hk : k < q) :
    q ∣ choose q k := by
  have e := succ_mul_choose (q - 1) (k - 1)
  have hq1 : q - 1 + 1 = q := by have := hq.1; omega
  have hk1 : k - 1 + 1 = k := by omega
  rw [hq1, hk1] at e
  have d : q ∣ choose q k * k := e ▸ Nat.dvd_mul_right q _
  rcases prime_dvd_mul hq d with h | h
  · exact h
  · exact absurd h (not_dvd_of_pos_lt h0 hk)

theorem freshman {q : Nat} (hq : IsPrime q) (x : Nat) : (x + 1) ^ q % q = (x ^ q + 1) % q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by have := hq.1; omega⟩
  rw [binomial x (m + 2), show m + 2 + 1 = (m + 1) + 2 by omega, sumTo_ends]
  rw [show choose (m + 2) 0 = 1 from rfl, Nat.pow_zero, Nat.mul_one]
  rw [show m + 1 + 1 = m + 2 by omega, choose_self, Nat.one_mul]
  have mid : (m + 2) ∣ sumTo (m + 1) (fun k => choose (m + 2) (k + 1) * x ^ (k + 1)) := by
    apply dvd_sumTo
    intro k hk
    exact Nat.dvd_mul_right_of_dvd (prime_dvd_choose hq (by omega) (by omega)) _
  obtain ⟨c, hc⟩ := mid
  rw [hc]
  have : 1 + (m + 2) * c + x ^ (m + 2) = (x ^ (m + 2) + 1) + (m + 2) * c := by omega
  rw [this, Nat.add_mul_mod_self_left]

theorem pow_self_mod {q : Nat} (hq : IsPrime q) : ∀ x, x ^ q % q = x % q
  | 0 => by
    have := hq.1
    rw [Nat.zero_pow (by omega)]
  | x + 1 => by
    rw [freshman hq x, Nat.add_mod, pow_self_mod hq x, ← Nat.add_mod]

theorem fermat {q a : Nat} (hq : IsPrime q) (ha : a % q ≠ 0) : a ^ (q - 1) % q = 1 := by
  have q2 := hq.1
  have nd : ¬ q ∣ a := fun h => ha (Nat.mod_eq_zero_of_dvd h)
  have e := pow_self_mod hq a
  -- q ∣ a * (a ^ (q - 1) - 1)
  have apos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha
    · exact h
  have pw : a ^ q = a * a ^ (q - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have one_le : 1 ≤ a ^ (q - 1) := Nat.pow_pos apos
  have dv : q ∣ a * (a ^ (q - 1) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← pw]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
  rcases prime_dvd_mul hq dv with h | h
  · exact absurd h nd
  · obtain ⟨c, hc⟩ := h
    have : a ^ (q - 1) = 1 + q * c := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ### Pocklington's criterion -/

/-- If `b ^ x` and `b ^ y` are 1 modulo `p`, so is `b ^ gcd x y`
(Euclid's algorithm on the exponents; no inverse is needed). -/
theorem pow_gcd_mod {b p : Nat} (hp : 2 ≤ p) :
    ∀ x y, b ^ x % p = 1 → b ^ y % p = 1 → b ^ Nat.gcd x y % p = 1 := by
  intro x y
  induction x, y using Nat.gcd.induction with
  | H0 y => intro _ hy; rwa [Nat.gcd_zero_left]
  | H1 x y hx ih =>
    intro hbx hby
    rw [Nat.gcd_rec]
    apply ih _ hbx
    have split : b ^ y = (b ^ x) ^ (y / x) * b ^ (y % x) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [split, Nat.mul_mod, Nat.pow_mod, hbx, Nat.one_pow, h1, Nat.one_mul, Nat.mod_mod] at hby
    exact hby

theorem coprime_of_distinct_primes {q r : Nat} (hq : IsPrime q) (hr : IsPrime r) (h : q ≠ r) :
    Nat.Coprime q r := by
  apply coprime_of_prime_not_dvd hq
  intro d
  rcases hr.2 q d with e | e
  · have := hq.1; omega
  · exact h e

theorem coprime_prod {q : Nat} (hq : IsPrime q) :
    ∀ rs : List Nat, (∀ r ∈ rs, IsPrime r ∧ r ≠ q) → Nat.Coprime q rs.prod
  | [], _ => by simp [Nat.Coprime]
  | r :: rs, h => by
    rw [List.prod_cons]
    have hr := h r (by simp)
    exact Nat.Coprime.mul_right (coprime_of_distinct_primes hq hr.1 (Ne.symm hr.2))
      (coprime_prod hq rs (fun t ht => h t (by simp [ht])))

theorem prod_dvd_of_primes (m : Nat) :
    ∀ qs : List Nat, qs.Nodup → (∀ q ∈ qs, IsPrime q ∧ q ∣ m) → qs.prod ∣ m
  | [], _, _ => by simp
  | q :: qs, nd, h => by
    rw [List.prod_cons]
    have hq := h q (by simp)
    have nd' := List.nodup_cons.mp nd
    have rest := prod_dvd_of_primes m qs nd'.2 (fun r hr => h r (by simp [hr]))
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hq.2 rest
    apply coprime_prod hq.1
    intro r hr
    exact ⟨(h r (by simp [hr])).1, fun e => nd'.1 (e ▸ hr)⟩

/-- The step of Pocklington's criterion: a prime factor `p` of `N` has
`q ∣ p - 1` for each prime `q` of the certificate. -/
theorem pock_step {N a q p : Nat} (hN : 2 ≤ N) (hp : IsPrime p) (hpN : p ∣ N)
    (hq : IsPrime q) (hqN : q ∣ N - 1) (hfermat : a ^ (N - 1) % N = 1)
    (hg : Nat.gcd ((a ^ ((N - 1) / q) + (N - 1)) % N) N = 1) : q ∣ p - 1 := by
  have p2 := hp.1
  have hfp : a ^ (N - 1) % p = 1 := by
    rw [← Nat.mod_mod_of_dvd _ hpN, hfermat, Nat.mod_eq_of_lt (by omega)]
  have nd : a % p ≠ 0 := by
    intro h0
    rw [Nat.pow_mod, h0, Nat.zero_pow (by omega), Nat.zero_mod] at hfp
    omega
  have flt := fermat hp nd
  obtain ⟨m, hm⟩ := hqN
  have hdiv : (N - 1) / q = m := by
    rw [hm]; exact Nat.mul_div_cancel_left m (by have := hq.1; omega)
  rw [hdiv] at hg
  -- b = a ^ m: b ^ q and b ^ (p - 1) are 1 modulo p, b is not
  have bq : (a ^ m) ^ q % p = 1 := by rw [← Nat.pow_mul, Nat.mul_comm, ← hm]; exact hfp
  have bp : (a ^ m) ^ (p - 1) % p = 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod, flt, Nat.one_pow,
      Nat.mod_eq_of_lt (by omega)]
  have bne : (a ^ m) % p ≠ 1 := by
    intro b1
    have bpos : 1 ≤ a ^ m := by
      rcases Nat.eq_zero_or_pos (a ^ m) with z | z
      · rw [z] at b1; simp at b1
      · exact z
    have dvb : p ∣ a ^ m - 1 := by
      apply Nat.dvd_of_mod_eq_zero
      apply Nat.sub_mod_eq_zero_of_mod_eq
      rw [b1, Nat.mod_eq_of_lt (by omega)]
    have dvc : p ∣ (a ^ m + (N - 1)) % N := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mod_mod_of_dvd _ hpN]
      have : a ^ m + (N - 1) = (a ^ m - 1) + N := by omega
      rw [this]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add dvb hpN)
    have := Nat.dvd_gcd dvc hpN
    rw [hg] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  refine Classical.byContradiction fun nq => ?_
  have cop := coprime_of_prime_not_dvd hq nq
  have := pow_gcd_mod (b := a ^ m) p2 q (p - 1) bq bp
  rw [cop.gcd_eq_one, Nat.pow_one] at this
  exact bne this

/-- Pocklington's criterion with a squarefree factored part. -/
theorem pocklington (N a : Nat) (qs : List Nat) (hN : 2 ≤ N)
    (hfermat : a ^ (N - 1) % N = 1)
    (hqs : ∀ q ∈ qs, IsPrime q ∧ q ∣ N - 1 ∧ Nat.gcd ((a ^ ((N - 1) / q) + (N - 1)) % N) N = 1)
    (nd : qs.Nodup) (big : N < qs.prod * qs.prod) : IsPrime N := by
  refine ⟨hN, fun d hd => ?_⟩
  by_cases d1 : d = 1
  · exact Or.inl d1
  by_cases dN : d = N
  · exact Or.inr dN
  exfalso
  obtain ⟨e, he⟩ := hd
  have dpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  have d2 : 2 ≤ d := by omega
  have e2 : 2 ≤ e := by
    rcases Nat.lt_or_ge e 2 with z | z
    · have : e = 0 ∨ e = 1 := by omega
      rcases this with rfl | rfl <;> simp at he <;> omega
    · exact z
  -- the smaller of the two factors has its square at most N
  obtain ⟨s, s2, sN, ss⟩ : ∃ s, 2 ≤ s ∧ s ∣ N ∧ s * s ≤ N := by
    rcases Nat.le_total d e with h | h
    · exact ⟨d, d2, ⟨e, he⟩, he ▸ Nat.mul_le_mul_left d h⟩
    · exact ⟨e, e2, ⟨d, by rw [he, Nat.mul_comm]⟩, he ▸ (Nat.mul_comm d e ▸ Nat.mul_le_mul_left e h)⟩
  obtain ⟨p, hp, hps⟩ := exists_prime_factor s s2
  have hpN : p ∣ N := Nat.dvd_trans hps sN
  have ple : p ≤ s := Nat.le_of_dvd (by omega) hps
  have pp : p * p ≤ N := Nat.le_trans (Nat.mul_le_mul ple ple) ss
  have fd : qs.prod ∣ p - 1 := prod_dvd_of_primes (p - 1) qs nd (fun q hq =>
    ⟨(hqs q hq).1, pock_step hN hp hpN (hqs q hq).1 (hqs q hq).2.1 hfermat (hqs q hq).2.2⟩)
  have p2 := hp.1
  have fle : qs.prod ≤ p - 1 := Nat.le_of_dvd (by omega) fd
  have : qs.prod * qs.prod ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The certificate check of `pocklington`, by `powMod`, for `decide`. -/
def pockCheck (N a : Nat) (qs : List Nat) : Bool :=
  2 ≤ N && Nat.powMod a (N - 1) N == 1 && decide qs.Nodup && N < qs.prod * qs.prod &&
    qs.all (fun q => (N - 1) % q == 0 && Nat.gcd ((Nat.powMod a ((N - 1) / q) N + (N - 1)) % N) N == 1)

theorem pocklington_check (N a : Nat) (qs : List Nat) (hqs : ∀ q ∈ qs, IsPrime q)
    (h : pockCheck N a qs = true) : IsPrime N := by
  simp only [pockCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Nat.powMod_def] at h
  obtain ⟨⟨⟨⟨hN, hf⟩, nd⟩, big⟩, hall⟩ := h
  refine pocklington N a qs hN hf (fun q hq => ⟨hqs q hq, ?_, ?_⟩) nd big
  · exact Nat.dvd_of_mod_eq_zero (hall q hq).1
  · have := (hall q hq).2
    rwa [Nat.mod_add_mod] at this

/-! ### Trial division -/

/-- No divisor from `d` while `d * d ≤ n` (`fuel` bounds the steps). -/
def trial (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else (n % d != 0 && trial n fuel (d + 1))

theorem trial_sound (n : Nat) : ∀ fuel d, trial n fuel d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0
  | 0, _, h => by simp [trial] at h
  | fuel + 1, d, h => by
    intro e de en
    simp only [trial] at h
    split at h
    · have : d * d ≤ e * e := Nat.mul_le_mul de de
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le de with q | q
      · subst q; exact h.1
      · exact trial_sound n fuel (d + 1) h.2 e q en

theorem prime_of_trial (n : Nat) (h : (2 ≤ n && trial n n 2) = true) : IsPrime n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨n2, ht⟩ := h
  refine ⟨n2, fun m hm => ?_⟩
  by_cases m1 : m = 1
  · exact Or.inl m1
  by_cases mn : m = n
  · exact Or.inr mn
  exfalso
  obtain ⟨k, hk⟩ := hm
  have mpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  have k2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with z | z
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp at hk <;> omega
    · exact z
  rcases Nat.le_total m k with h | h
  · exact trial_sound n n 2 ht m (by omega) (hk ▸ Nat.mul_le_mul_left m h)
      (Nat.mod_eq_zero_of_dvd ⟨k, hk⟩)
  · exact trial_sound n n 2 ht k k2 (hk ▸ (Nat.mul_comm m k ▸ Nat.mul_le_mul_left k h))
      (Nat.mod_eq_zero_of_dvd ⟨m, by rw [hk, Nat.mul_comm]⟩)

example : IsPrime 65537 := prime_of_trial 65537 (by decide +kernel)

end NetCrypto.P256Prime
