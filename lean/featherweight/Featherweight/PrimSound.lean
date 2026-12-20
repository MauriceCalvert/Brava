/-
Featherweight Brava — primitives the analysis accepts raise no logic panic
(obligations 2 and 3; towards T7).

`aprim` discharges a divisor (non-zero), a subscript (in `1..count`, by
interval or by a position's type, R51) and `first`/`last` (non-empty). From
arguments its abstractions admit, `evalPrim` then raises no logic panic,
and its result is admitted by `aprim`'s.
-/
import Featherweight.ExprT7

namespace Core

open Core.Proof

/-- A subscript's index lies in `1..count` of its list or string: by a position's type
(R51), or by the facts in scope (`relSubscript`, finding #756). -/
def IndexValid (vs : List Val) : Prop :=
  ∀ xs i rest, vs = .list xs :: .int i :: rest → 1 ≤ i ∧ i ≤ xs.length

/-- A slice's bounds are valid: `1 <= a`, `b <= count(xs)`, `a <= b + 1` (`sliceCheck`'s test,
R-17-LIST-13). -/
def SliceValid (vs : List Val) : Prop :=
  ∀ a b n, sliceBounds vs = some (a, b, n) → 1 ≤ a ∧ b ≤ (n : Int) ∧ a ≤ b + 1

/-- What the flag `positioned` of `aprim` promises of a primitive's operands: a subscript's
index in range (`IndexValid`), a slice's bounds valid (`SliceValid`). -/
def PosValid (op : Prim) (vs : List Val) : Prop :=
  (op ≠ .sliceCheck → IndexValid vs) ∧ (op = .sliceCheck → SliceValid vs)

theorem sliceBounds_some {vs : List Val} {a b : Int} {n : Nat} (h : sliceBounds vs = some (a, b, n)) :
    ∃ xs, vs = [.list xs, .int a, .int b] ∧ n = xs.length := by
  unfold sliceBounds at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  · cases h

theorem PosValid.ofIndex {op : Prim} {vs : List Val} (hne : op ≠ .sliceCheck) (h : IndexValid vs) :
    PosValid op vs := ⟨fun _ => h, fun he => absurd he hne⟩

theorem relSubscript_ne {fc : PCx} {st : AState} {op : Prim} {args : List Expr}
    (h : relSubscript fc st op args = true) : op ≠ .sliceCheck := by
  rintro rfl; simp [relSubscript] at h

theorem positionedSubscript_ne {prog : Program} {fn : Fn} {st : AState} {op : Prim} {args : List Expr}
    (h : positionedSubscript prog fn st op args = true) : op ≠ .sliceCheck := by
  rintro rfl; simp [positionedSubscript] at h

/-- The facts bound the index of `p[i]` (`relSubscript`'s test, its arguments evaluated). -/
theorem rel_index_core {cx : Ctx} {fc : PCx} {st : AState} {n : Nat} {p : Expr} {i : Expr}
    {rest : List Expr} {s s1 : St} {vs : List Val}
    (hFs : RelDom.FHolds cx.prog fc.fs s.env) (hcov : Covers st s.env) (hP : fc.prog = cx.prog)
    (hb : (match RelDom.atomOf (.prim .count [p]), RelDom.linOf fc.prog i with
      | some ca, some l => RelDom.guarded st l && RelDom.atLeast1 fc.fs (RelDom.boxOf st) l &&
          RelDom.atMost0 fc.fs (RelDom.boxOf st) (l.sub (.atom ca))
      | _, _ => false) = true)
    (h1 : (ExceptT.run (evalArgs cx n (p :: i :: rest))).run s = (.ok vs, s1)) : IndexValid vs := by
  rw [hP] at hb
  cases hca : RelDom.atomOf (.prim .count [p]) with
  | none => simp [hca] at hb
  | some ca =>
  cases hl : RelDom.linOf cx.prog i with
  | none => simp [hca, hl] at hb
  | some l =>
    simp only [hca, hl, Bool.and_eq_true] at hb
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := hb
    have hpa : ∃ a, RelDom.atomOf p = some a := by
      cases hp' : RelDom.atomOf p with
      | none => simp [RelDom.atomOf, hp'] at hca
      | some a => exact ⟨a, rfl⟩
    obtain ⟨ap, hap⟩ := hpa
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := RelDom.evalArgs_cons_ok h1
    obtain ⟨k', rfl, vi, vs2, s3, hI, hR2, rfl⟩ := RelDom.evalArgs_cons_ok hR
    obtain ⟨rfl, hpx⟩ := RelDom.path_eval (k' + 1) p ap s s2 va hap hA
    obtain ⟨_, x, hx, hlx⟩ := RelDom.lin_val hcov hl hI
      (by simpa [RelDom.guarded, List.all_eq_true] using hg)
    obtain ⟨ρ, hρ, hbx⟩ := RelDom.exists_agree (pg := cx.prog) hcov
    have hH := hFs ρ hρ
    have e1 := RelDom.atLeast1_sound hH hbx hlo
    have e2 := RelDom.atMost0_sound hH hbx hhi
    rw [RelDom.Lin.eval_sub, RelDom.Lin.eval_atom] at e2
    rw [hlx ρ hρ] at e1 e2
    have hcnt : ∀ w m, RelDom.stepV (some va) RelDom.countF = some w → RelDom.numOf w = some m →
        ρ ca = m := by
      intro w m hw hm
      refine hρ.1 (.prim .count [p]) ca w m hca ?_ hm
      simp only [RelDom.pathVal]
      rw [hpx]; exact hw
    intro ls j r he
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    simp [RelDom.numOf] at hx; subst hx
    have := hcnt (.int ls.length) ls.length (by simp [RelDom.stepV]) rfl
    omega

/-- **A subscript the facts accept is in range** (finding #756). -/
theorem relSubscript_valid {cx : Ctx} {fc : PCx} {st : AState} {n : Nat} {op : Prim} {args : List Expr}
    {s s1 : St} {vs : List Val}
    (hFs : RelDom.FHolds cx.prog fc.fs s.env) (hcov : Covers st s.env) (hP : fc.prog = cx.prog)
    (hr : relSubscript fc st op args = true)
    (h1 : (ExceptT.run (evalArgs cx n args)).run s = (.ok vs, s1)) : IndexValid vs := by
  unfold relSubscript at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr; exact rel_index_core hFs hcov hP hr.2 h1
  · simp only [Bool.and_eq_true] at hr; exact rel_index_core hFs hcov hP hr.2 h1
  · simp only [Bool.and_eq_true] at hr; exact rel_index_core hFs hcov hP hr.2 h1
  · cases hr

/-- The facts bound both ends of `sliceCheck(p, a, b)` (`relSlice`'s test, its arguments
evaluated). -/
theorem rel_slice_core {cx : Ctx} {fc : PCx} {st : AState} {n : Nat} {p a b : Expr}
    {s s1 : St} {vs : List Val}
    (hFs : RelDom.FHolds cx.prog fc.fs s.env) (hcov : Covers st s.env) (hP : fc.prog = cx.prog)
    (hb : (match RelDom.atomOf (.prim .count [p]), RelDom.linOf fc.prog a, RelDom.linOf fc.prog b with
      | some ca, some la, some lb => RelDom.guarded st la && RelDom.guarded st lb &&
          (match RelDom.lower fc.fs (RelDom.boxOf st) la with
            | some v => decide (1 ≤ v) | none => false) &&
          (match RelDom.upper fc.fs (RelDom.boxOf st) (lb.sub (.atom ca)) with
            | some u => decide (u ≤ 0) | none => false) &&
          (match RelDom.upper fc.fs (RelDom.boxOf st) (la.sub lb) with
            | some u => decide (u ≤ 1) | none => false)
      | _, _, _ => false) = true)
    (h1 : (ExceptT.run (evalArgs cx n [p, a, b])).run s = (.ok vs, s1)) : SliceValid vs := by
  rw [hP] at hb
  cases hca : RelDom.atomOf (.prim .count [p]) with
  | none => simp [hca] at hb
  | some ca =>
  cases hla : RelDom.linOf cx.prog a with
  | none => simp [hca, hla] at hb
  | some la =>
  cases hlb : RelDom.linOf cx.prog b with
  | none => simp [hca, hla, hlb] at hb
  | some lb =>
    simp only [hca, hla, hlb, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨hga, hgb⟩, hlo⟩, hhi⟩, hab⟩ := hb
    cases hlw : RelDom.lower fc.fs (RelDom.boxOf st) la with
    | none => simp [hlw] at hlo
    | some v =>
    cases hup : RelDom.upper fc.fs (RelDom.boxOf st) (lb.sub (.atom ca)) with
    | none => simp [hup] at hhi
    | some u =>
    cases hup2 : RelDom.upper fc.fs (RelDom.boxOf st) (la.sub lb) with
    | none => simp [hup2] at hab
    | some w =>
    simp only [hlw, hup, hup2, decide_eq_true_eq] at hlo hhi hab
    have hpa : ∃ ap, RelDom.atomOf p = some ap := by
      cases hp' : RelDom.atomOf p with
      | none => simp [RelDom.atomOf, hp'] at hca
      | some x => exact ⟨x, rfl⟩
    obtain ⟨ap, hap⟩ := hpa
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := RelDom.evalArgs_cons_ok h1
    obtain ⟨k', rfl, vi, vs2, s3, hI, hR2, rfl⟩ := RelDom.evalArgs_cons_ok hR
    obtain ⟨k'', rfl, vj, vs3, s4, hJ, _, rfl⟩ := RelDom.evalArgs_cons_ok hR2
    obtain ⟨rfl, hpx⟩ := RelDom.path_eval _ p ap s s2 va hap hA
    obtain ⟨he3, x, hx, hlx⟩ := RelDom.lin_val hcov hla hI
      (by simpa [RelDom.guarded, List.all_eq_true] using hga)
    have hcov3 : Covers st s3.env := by rw [he3]; exact hcov
    obtain ⟨_, y, hy, hly⟩ := RelDom.lin_val hcov3 hlb hJ
      (by simpa [RelDom.guarded, List.all_eq_true] using hgb)
    obtain ⟨ρ, hρ, hbx⟩ := RelDom.exists_agree (pg := cx.prog) hcov
    have hH := hFs ρ hρ
    have e1 := RelDom.lower_sound hH hbx hlw
    have e2 := RelDom.upper_sound hH hbx hup
    have e3 := RelDom.upper_sound hH hbx hup2
    rw [RelDom.Lin.eval_sub, RelDom.Lin.eval_atom] at e2
    rw [RelDom.Lin.eval_sub] at e3
    have hρ3 : RelDom.PathAgree cx.prog ρ s3.env := by rw [he3]; exact hρ
    rw [hlx ρ hρ] at e1 e3
    rw [hly ρ hρ3] at e2 e3
    have hcnt : ∀ w m, RelDom.stepV (some va) RelDom.countF = some w → RelDom.numOf w = some m →
        ρ ca = m := by
      intro w m hw hm
      refine hρ.1 (.prim .count [p]) ca w m hca ?_ hm
      simp only [RelDom.pathVal]
      rw [hpx]; exact hw
    intro i j m hsb
    obtain ⟨ls, he, rfl⟩ := sliceBounds_some hsb
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl, -⟩ := he
    simp [RelDom.numOf] at hx hy; subst hx; subst hy
    have := hcnt (.int ls.length) ls.length (by simp [RelDom.stepV]) rfl
    omega

/-- **A slice the facts accept has valid bounds** (R-17-LIST-13). -/
theorem relSlice_valid {cx : Ctx} {fc : PCx} {st : AState} {n : Nat} {op : Prim} {args : List Expr}
    {s s1 : St} {vs : List Val}
    (hFs : RelDom.FHolds cx.prog fc.fs s.env) (hcov : Covers st s.env) (hP : fc.prog = cx.prog)
    (hr : relSlice fc st op args = true)
    (h1 : (ExceptT.run (evalArgs cx n args)).run s = (.ok vs, s1)) : PosValid op vs := by
  unfold relSlice at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr
    exact ⟨fun h => absurd rfl h, fun _ => rel_slice_core hFs hcov hP hr.2 h1⟩
  · cases hr

/-- The position operand of `next` / `previous` is in `1..MAX_LENGTH`. -/
def PosArgOk : Prim → List Val → Prop
  | .nextPos, [_, .int p] => 1 ≤ p ∧ p ≤ (MAX_LENGTH : Int)
  | .prevPos, [.int p] => 1 ≤ p ∧ p ≤ (MAX_LENGTH : Int)
  | _, _ => True

theorem index1_some {i : Int} {n : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) : ∃ k, index1 i n = some k ∧ k < n := by
  refine ⟨i.toNat - 1, by simp [index1, h1, h2], by omega⟩

/-- Bounds from the analysis: the index interval lies in `1..l.lo`. -/
theorem bounds_of_ok {iv l : Itv} {i : Int} {n : Nat} (hi : iv.mem i) (hl : l.mem n)
    (h : (match iv.lo, iv.hi, l.lo with
      | some lo, some hi, some m => decide (1 ≤ lo) && decide (hi ≤ m)
      | _, _, _ => false) = true) : 1 ≤ i ∧ i ≤ n := by
  split at h
  · rename_i lo' hi' m h1 h2 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := Itv.mem_lo hi h1; have := Itv.mem_hi hi h2; have := Itv.mem_lo hl h3
    omega
  · cases h

/-- The logic panics a primitive can raise, and when. -/
theorem prim_logic {op : Prim} {vs : List Val} {e : Signal} {s s' : St}
    (h : (ExceptT.run (evalPrim op vs)).run s = (.error e, s')) (hl : ¬ NoLogic e) :
    (e = .panic (.runtime .divisionByZero) ∧ (op = .quot ∨ op = .rem ∨ ∃ pa pb r m, op = .roundDiv pa pb r m)) ∨
    (e = .panic (.runtime .indexOutOfRange) ∧ (op = .index ∨ op = .update ∨ op = .remove ∨ op = .mapAt ∨
      op = .sliceCheck)) ∨
    (e = .panic (.runtime .assertError) ∧ (op = .first ∨ op = .last)) ∨
    (e = .panic (.runtime .rangeOverflow) ∧ op = .ipow) := by
  unfold evalPrim at h
  split at h
  all_goals (try simp only [run_pure, run_throw, stuck, raise, orderResult, grown] at h)
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise, grown] at h)))
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h)))
  all_goals (try (have hf := congrArg Prod.fst h; simp at hf; done))
  all_goals (cases h; simp_all [NoLogic, Panic.cls, Catalogue.cls])

/-- `IndexOutOfRange` comes from an index outside `1..count` of a list (a string
is one). -/
theorem ioor_shape {op : Prim} {vs : List Val} {s s' : St} (hop : op ≠ .mapAt) (hsl : op ≠ .sliceCheck)
    (h : (ExceptT.run (evalPrim op vs)).run s = (.error (.panic (.runtime .indexOutOfRange)), s')) :
    ∃ xs i rest, vs = .list xs :: .int i :: rest ∧ ¬(1 ≤ i ∧ i ≤ xs.length) := by
  unfold evalPrim at h
  split at h
  all_goals (try simp only [run_pure, run_throw, stuck, raise, orderResult, grown] at h)
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise, grown] at h)))
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h)))
  all_goals (try (have hf := congrArg Prod.fst h; simp at hf; done))
  all_goals (try (exact absurd rfl hop))
  all_goals (try (exact absurd rfl hsl))
  all_goals (
    rename_i heq; cases h
    refine ⟨_, _, _, rfl, fun ⟨h1, h2⟩ => ?_⟩
    obtain ⟨k, hk, hlt⟩ := index1_some h1 h2
    first
      | (simp only [hk, reduceCtorEq] at heq; done)
      | (simp only [hk, Option.bind_eq_bind, Option.bind_some] at heq
         simp [List.getElem?_eq_none_iff] at heq; omega))

theorem if_unproven {b : Bool} {x : P AVal} {k : PUnit → P AVal} {m : String} {r : AVal}
    (hr : (if b = true then x else ((unproven m : P PUnit) >>= k)) = .ok r) : b = true := by
  cases b
  · simp [unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
  · rfl

/-- The analysis's subscript arm accepted: by a position, or by bounds. -/
theorem aprim_index_ok {op : Prim} {avs : List AVal} {pos : Bool} {r : AVal}
    (hop : op = .index ∨ op = .update ∨ op = .remove) (hr : aprim op avs pos = .ok r) :
    pos = true ∨ ∃ l e iv rest, avs = .coll l e :: iv :: rest ∧
      (match iv.itv.lo, iv.itv.hi, l.lo with
        | some lo, some hi, some m => decide (1 ≤ lo) && decide (hi ≤ m)
        | _, _, _ => false) = true := by
  rcases hop with rfl | rfl | rfl <;> unfold aprim at hr <;> split at hr
  all_goals first
    | (dsimp only at hr
       have hc := if_unproven hr
       simp only [Bool.or_eq_true] at hc
       rcases hc with hp | hb
       · exact .inl hp
       · exact .inr ⟨_, _, _, _, rfl, hb⟩)
    | (split at hr
       · exact .inl ‹_›
       · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr)
    | contradiction
    | (exfalso; simp_all)
    | skip

/-- A primitive's `AssertError` comes from `first`/`last` of an empty list or set (their
`require count(s) >= 1`, finding #778). -/
theorem empty_shape {op : Prim} {vs : List Val} {s s' : St}
    (h : (ExceptT.run (evalPrim op vs)).run s = (.error (.panic (.runtime .assertError)), s')) :
    vs = [.list []] ∨ vs = [.set []] := by
  unfold evalPrim at h
  split at h
  all_goals (try simp only [run_pure, run_throw, stuck, raise, orderResult, grown] at h)
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise, grown] at h)))
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h)))
  all_goals (try (have hf := congrArg Prod.fst h; simp at hf; done))
  all_goals (rename_i heq; simp only [List.head?_eq_none_iff, List.getLast?_eq_none_iff] at heq; subst heq; first | exact .inl rfl | exact .inr rfl)

/-- Obligation 2 for `first`/`last`: an accepted collection is non-empty. -/
theorem first_no_empty {op : Prim} {avs : List AVal} {vs : List Val} {pos : Bool} {r : AVal} {s s' : St}
    (hop : op = .first ∨ op = .last)
    (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs) (hr : aprim op avs pos = .ok r) :
    (ExceptT.run (evalPrim op vs)).run s ≠ (.error (.panic (.runtime .assertError)), s') := by
  intro h
  rcases empty_shape h with rfl | rfl <;>
  · rcases hcs with _ | ⟨⟨hc, _⟩, _ | _⟩
    rename_i a
    rcases hop with rfl | rfl <;> unfold aprim at hr <;> split at hr <;>
      (try simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr)
    all_goals first
      | contradiction
      | (rename_i l e _
         split at hr
         · rename_i hn
           cases hc with
           | list hl _ | set hl _ =>
               split at hn
               · rename_i n hln
                 have := Itv.mem_lo hl hln
                 simp at hn this; omega
               · cases hn
         · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr)
      | skip
    all_goals (rename_i l e _ heq; simp only [List.cons.injEq, and_true] at heq; subst heq)
    all_goals (split at hr <;> (try simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr))
    all_goals (rename_i n hn; split at hr)
    all_goals (try (simp at hr; done))
    all_goals (rename_i h1; cases hc; rename_i hl _; have := Itv.mem_lo hl hn; simp at this; omega)

/-- Obligation 2 for a subscript: an accepted index is in range. -/
theorem index_no_oob {op : Prim} {avs : List AVal} {vs : List Val} {pos : Bool} {r : AVal} {s s' : St}
    (hop : op = .index ∨ op = .update ∨ op = .remove)
    (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs) (hpos : pos = true → PosValid op vs)
    (hr : aprim op avs pos = .ok r) :
    (ExceptT.run (evalPrim op vs)).run s ≠ (.error (.panic (.runtime .indexOutOfRange)), s') := by
  intro h
  have hnm : op ≠ .mapAt := by rcases hop with rfl | rfl | rfl <;> decide
  have hsl : op ≠ .sliceCheck := by rcases hop with rfl | rfl | rfl <;> decide
  rcases aprim_index_ok hop hr with hp | ⟨l, e, iv, rest, rfl, hb⟩
  · have hv := (hpos hp).1 hsl
    obtain ⟨xs', i', rest', he, hn⟩ := ioor_shape hnm hsl h
    exact hn (hv _ _ _ he)

  · rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨⟨c2, _⟩, _⟩⟩
    obtain ⟨xs', i', rest', he, hn⟩ := ioor_shape hnm hsl h
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases c1 with
    | list hl _ => exact hn (bounds_of_ok (conc_int_itv c2) hl hb)

/-- What a list or string operand's abstraction says of its length (`sliceLen`): the interval
of a collection, otherwise `0..MAX_LENGTH`. -/
theorem slice_len_mem {ax : AVal} {w : Val} {n : Nat} (hc : Conc ax w) (hf : Fits w)
    (hn : ∃ xs, w = .list xs ∧ n = xs.length) :
    (sliceLen ax).mem n := by
  have hlen : n ≤ MAX_LENGTH := by
    obtain ⟨xs, rfl, rfl⟩ := hn
    exact hf.list_inv.1
  cases ax
  all_goals (try exact len_mem hlen)
  obtain ⟨xs, rfl, rfl⟩ := hn
  cases hc with
  | list hl _ => exact hl

/-- The intervals accept only valid bounds. -/
theorem sliceItvOk_valid {ax aa ab : AVal} {a b : Int} {n : Nat} (hl : (sliceLen ax).mem n)
    (ha : aa.itv.mem a) (hb : ab.itv.mem b) (hok : sliceItvOk ax aa ab = true) :
    1 ≤ a ∧ b ≤ (n : Int) ∧ a ≤ b + 1 := by
  unfold sliceItvOk at hok
  split at hok
  · rename_i alo ahi blo bhi m h1 h2 h3 h4 h5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have := Itv.mem_lo ha h1; have := Itv.mem_hi ha h2
    have := Itv.mem_lo hb h3; have := Itv.mem_hi hb h4
    have := Itv.mem_lo hl h5
    omega
  · cases hok

/-- The analysis accepted a slice's bounds: by the facts (`positioned`) or by the intervals. -/
theorem aprim_slice_ok {xs a b r : AVal} {pos : Bool} (hr : aprim .sliceCheck [xs, a, b] pos = .ok r) :
    (pos || sliceItvOk xs a b) = true := by
  dsimp only [aprim] at hr
  split at hr
  · assumption
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr

/-- Obligation 2 for a slice's bounds: accepted bounds are valid (R-17-LIST-13). -/
theorem slice_no_oob {avs : List AVal} {vs : List Val} {pos : Bool} {r : AVal} {s s' : St}
    (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs) (hpos : pos = true → SliceValid vs)
    (hr : aprim .sliceCheck avs pos = .ok r) :
    (ExceptT.run (evalPrim .sliceCheck vs)).run s ≠ (.error (.panic (.runtime .indexOutOfRange)), s') := by
  intro h
  simp only [evalPrim] at h
  cases hsb : sliceBounds vs with
  | none =>
      simp only [hsb, stuck, run_throw] at h
      have hf := congrArg Prod.fst h; simp at hf
  | some t =>
    obtain ⟨a, b, n⟩ := t
    simp only [hsb] at h
    split at h
    · simp only [run_pure] at h
      have hf := congrArg Prod.fst h; simp at hf
    · rename_i hn
      apply hn
      obtain ⟨xs, rfl, hn'⟩ := sliceBounds_some hsb
      rcases hcs with _ | ⟨⟨c1, f1⟩, _ | ⟨⟨c2, _⟩, _ | ⟨⟨c3, _⟩, _ | _⟩⟩⟩
      rcases Bool.or_eq_true_iff.mp (aprim_slice_ok hr) with hp | hok
      · obtain ⟨h1, h2, -⟩ := hpos hp a b n hsb
        exact Or.inr ⟨h1, h2⟩
      · obtain ⟨h1, h2, -⟩ := sliceItvOk_valid
          (slice_len_mem c1 f1 ⟨_, rfl, hn'⟩)
          (conc_int_itv c2) (conc_int_itv c3) hok
        exact Or.inr ⟨h1, h2⟩

/-- **Obligations 2 and 3.** A primitive the analysis accepts raises no
logic panic. -/
theorem aprim_nologic {op : Prim} {avs : List AVal} {vs : List Val} {pos : Bool} {r : AVal}
    {e : Signal} {s s' : St}
    (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs) (hpos : pos = true → PosValid op vs)
    (hr : aprim op avs pos = .ok r) (h : (ExceptT.run (evalPrim op vs)).run s = (.error e, s')) :
    NoLogic e := by
  by_cases hn : NoLogic e
  · exact hn
  exfalso
  rcases prim_logic h hn with ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, rfl⟩
  · obtain ⟨_, va, vb, rfl⟩ := div0_source h
    rcases hcs with _ | ⟨_, _ | ⟨⟨c2, _⟩, _ | _⟩⟩
    rcases hop with rfl | rfl | ⟨pa, pb, r, m, rfl⟩
    · exact quot_no_div0 c2 hr h
    · exact rem_no_div0 c2 hr h
    · exact roundDiv_no_div0 c2 hr h
  · rcases hop with hop | hop | hop | rfl | rfl
    · exact index_no_oob (.inl hop) hcs hpos hr h
    · exact index_no_oob (.inr (.inl hop)) hcs hpos hr h
    · exact index_no_oob (.inr (.inr hop)) hcs hpos hr h
    · simp [aprim, unproven, throw, throwThe, MonadExceptOf.throw] at hr
    · exact slice_no_oob hcs (fun hp => (hpos hp).2 rfl) hr h
  · exact first_no_empty hop hcs hr h
  · rcases hcs with _ | ⟨_, _ | ⟨⟨c2, _⟩, _ | _⟩⟩
    all_goals first
      | exact ipow_no_neg c2 hr h
      | (simp only [evalPrim, stuck, run_throw] at h; cases h)

/-! ## What an accepted primitive returns -/

theorem insertSorted_length {v : Val} : ∀ {xs ys : List Val}, insertSorted v xs = some ys →
    ys.length = xs.length ∨ ys.length = xs.length + 1
  | [], ys, h => by simp [insertSorted] at h; subst h; exact .inr rfl
  | x :: xs, ys, h => by
      simp only [insertSorted] at h
      split at h
      · cases h; exact .inr rfl
      · cases h; exact .inl rfl
      · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨zs, hz, rfl⟩ := h
        rcases insertSorted_length hz with h | h <;> simp [h]
      · cases h

theorem insertEntry_length {k v : Val} : ∀ {es fs : List (Val × Val)}, insertEntry k v es = some fs →
    fs.length = es.length ∨ fs.length = es.length + 1
  | [], fs, h => by simp [insertEntry] at h; subst h; exact .inr rfl
  | e :: es, fs, h => by
      obtain ⟨k', v'⟩ := e
      simp only [insertEntry] at h
      split at h
      · cases h; exact .inr rfl
      · cases h; exact .inl rfl
      · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨gs, hg, rfl⟩ := h
        rcases insertEntry_length hg with h | h <;> simp [h]
      · cases h

theorem mem_add_01 {l : Itv} {n m : Nat} (hl : l.mem n) (h : m = n ∨ m = n + 1) :
    (l.add (.range 0 1)).mem m := by
  rcases h with rfl | rfl
  · have := Itv.add_mem hl (Itv.mem_range (show (0 : Int) ≤ 0 by omega) (show (0 : Int) ≤ 1 by omega))
    simpa using this
  · have := Itv.add_mem hl (Itv.mem_range (show (0 : Int) ≤ 1 by omega) (show (1 : Int) ≤ 1 by omega))
    simpa using this

theorem pos_range {n : Int} (h1 : 1 ≤ n) (h2 : n ≤ (MAX_LENGTH : Int)) :
    (Itv.range 1 Itv.maxLength).mem n := Itv.mem_range h1 (by rw [← maxLength_eq]; exact h2)

/-- The position operations return `NONE` or a value in `1..MAX_LENGTH`. -/
theorem posop_ok {op : Prim} {vs : List Val} {v : Val} {s s' : St}
    (hop : op = .firstPos ∨ op = .lastPos ∨ op = .tryPos ∨ op = .nextPos ∨ op = .prevPos)
    (hf : ∀ w ∈ vs, Fits w) (hpa : PosArgOk op vs)
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) :
    Conc (.opt (.num (.range 1 Itv.maxLength))) v := by
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> unfold evalPrim at h <;> split at h <;>
    (try simp only [run_pure, run_throw, stuck] at h) <;> (try cases h)
  all_goals (try contradiction)
  all_goals (rename_i xs; split)
  all_goals (try exact .none _)
  all_goals (refine .some (.int (pos_range ?_ ?_)))
  all_goals (try (have hx := (hf _ (List.mem_cons_self ..)).list_inv; simp [PosArgOk] at hpa))
  all_goals (try simp [PosArgOk] at hpa)
  all_goals (first | omega | (simp [MAX_LENGTH] at *; omega) | skip)
  all_goals (try (simp only [MAX_LENGTH]; decide))
  all_goals (rename_i hne; simp only [List.isEmpty_iff] at hne; have := List.length_pos_iff.mpr hne; omega)

section results
variable {s s' : St} {v : Val}

theorem index_ok {l : Itv} {e : AVal} {va vi : Val} (hc : Conc (.coll l e) va)
    (h : (ExceptT.run (evalPrim .index [va, vi])).run s = (.ok v, s')) : Conc e v := by
  cases hc with
  | list _ he =>
      cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
      split at h
      · cases h; rename_i k hk
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
        obtain ⟨j, _, hj⟩ := hk
        exact he _ (List.mem_of_getElem? hj)
      · cases h
  | set _ _ | iter _ => simp only [evalPrim, stuck] at h; cases vi <;> cases h

end results

section results2
variable {s s' : St} {v : Val}

/-- `x.value_or(d)` (finding #910): the value is the present one or the default, so the result's
abstraction admits it. -/
theorem valueOr_ok {a d : AVal} {va vd : Val} (ca : Conc a va) (cd : Conc d vd)
    (h : (ExceptT.run (evalPrim .valueOr [va, vd])).run s = (.ok v, s')) :
    Conc (valueOrA a d) v := by
  cases va <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
  all_goals cases ca <;> simp only [valueOrA] <;>
    first | exact .top _ | exact conc_join_right _ cd | exact conc_join_left _ ‹_› | assumption

/-- `cpList` (finding #1520): the text's elements are valid code points. -/
theorem cpList_ok {a : AVal} {va : Val} (ca : Conc a va)
    (h : (ExceptT.run (evalPrim .cpList [va])).run s = (.ok v, s')) : Conc (cpListA a) v := by
  cases va <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
  rename_i vs
  split at h
  · rename_i hv
    cases h
    have hv' := Bool.and_eq_true_iff.mp hv
    cases ca with
    | top _ =>
        exact .list (len_mem (of_decide_eq_true hv'.2)) fun w hw =>
          .ofTy (hasTy_cpLit (List.all_eq_true.mp hv'.1 w hw))
    | ofTy _ => exact .top _
    | list hl _ =>
        exact .list hl fun w hw => .ofTy (hasTy_cpLit (List.all_eq_true.mp hv'.1 w hw))
  · cases h

/-- Float widening preserves the binary64 bits and therefore the keys. -/
theorem fconvDouble_ok {f : Fmt} {lo hi : Int} {va v : Val} {s s' : St}
    (hc : Conc (.flt f lo hi) va)
    (h : (ExceptT.run (evalPrim (.fconv .double) [va])).run s = (.ok v, s')) :
    Conc (.flt .double lo hi) v := by
  cases hc with
  | fltv hk =>
      cases f <;> simp only [evalPrim, fltConv, run_pure] at h <;> cases h <;> exact .fltv hk

/-- Formatting a decimal or float returns valid code points within the collection bound. -/
theorem text_ok {va v : Val} {s s' : St}
    (h : (ExceptT.run (evalPrim .text [va])).run s = (.ok v, s')) :
    Conc (.coll .len (.ofTy codePointTy)) v := by
  cases va <;> simp only [evalPrim, stuck, run_throw] at h <;> (try cases h)
  all_goals
    obtain ⟨hlen, rfl⟩ := fits_maxLength_of_grown h
    exact Conc.str (len_mem hlen) fun c _ => conc_codePoint c

theorem textCp_ok {va v : Val} {s s' : St}
    (h : (ExceptT.run (evalPrim .textCp [va])).run s = (.ok v, s')) :
    Conc (.coll .len (.ofTy codePointTy)) v := by
  cases va <;> simp only [evalPrim, stuck, run_throw] at h <;> (try cases h)
  obtain ⟨hlen, rfl⟩ := fits_maxLength_of_grown h
  exact Conc.str (len_mem hlen) fun c _ => conc_codePoint c

/-- `cpList` is the identity on the text it marks. -/
theorem evalPrim_cpList {va : Val}
    (h : (ExceptT.run (evalPrim .cpList [va])).run s = (.ok v, s')) : v = va := by
  cases va <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
  split at h
  · cases h; rfl
  · cases h

theorem update_ok {l : Itv} {e w : AVal} {va vi vw : Val} (hc : Conc (.coll l e) va) (hw : Conc w vw)
    (h : (ExceptT.run (evalPrim .update [va, vi, vw])).run s = (.ok v, s')) : Conc (.coll l (e.join w)) v := by
  cases hc with
  | list hl he =>
      cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
      split at h
      · cases h
        refine .list (by simpa using hl) fun u hu => ?_
        rcases List.mem_or_eq_of_mem_set hu with hu | rfl
        · exact conc_join_left _ (he u hu)
        · exact conc_join_right _ hw
      · cases h
  | set _ _ | iter _ => simp only [evalPrim, stuck] at h; cases vi <;> cases h

theorem remove_ok {l : Itv} {e : AVal} {va vi : Val} (hc : Conc (.coll l e) va) (hf : Fits va)
    (h : (ExceptT.run (evalPrim .remove [va, vi])).run s = (.ok v, s')) :
    Conc (.coll ((l.sub (.pt 1)).meet .len) e) v := by
  cases hc with
  | @list _ _ xs hl he =>
      cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
      split at h
      · cases h
        rename_i k hk
        have hk' : k < xs.length := by
          simp only [index1] at hk; split at hk
          · cases hk; omega
          · cases hk
        have hlen : (xs.eraseIdx k).length = xs.length - 1 := by simp [List.length_eraseIdx, hk']
        have hx := hf.list_inv
        refine .list ?_ fun u hu => he u (List.mem_of_mem_eraseIdx hu)
        refine Itv.meet_mem ?_ (len_mem (by omega))
        have := Itv.sub_mem hl (Itv.mem_pt 1)
        rw [hlen]
        have : ((xs.length - 1 : Nat) : Int) = (xs.length : Int) - 1 := by omega
        rw [this]; exact Itv.sub_mem hl (Itv.mem_pt 1)
      · cases h
  | set _ _ | iter _ => simp only [evalPrim, stuck] at h; cases vi <;> cases h

theorem first_ok {op : Prim} {l : Itv} {e : AVal} {va : Val} (hop : op = .first ∨ op = .last)
    (hc : Conc (.coll l e) va) (h : (ExceptT.run (evalPrim op [va])).run s = (.ok v, s')) : Conc e v := by
  rcases hop with rfl | rfl <;> cases hc with
  | list _ he =>
      simp only [evalPrim, run_pure, run_throw, stuck, raise] at h
      split at h
      · cases h; rename_i hv
        first
          | exact he _ (List.mem_of_mem_head? (Option.mem_def.mpr hv))
          | exact he _ (List.mem_of_getLast? hv)
      · cases h
  | set _ _ | iter _ => simp only [evalPrim, stuck] at h; cases h

theorem append_ok {l : Itv} {e w : AVal} {va vw : Val} (hc : Conc (.coll l e) va) (hw : Conc w vw)
    (h : (ExceptT.run (evalPrim .append [va, vw])).run s = (.ok v, s')) :
    Conc (.coll ((l.add (.pt 1)).meet .len) (e.join w)) v := by
  cases hc with
  | list hl he =>
      simp only [evalPrim] at h
      obtain ⟨hn, rfl⟩ := fits_maxLength_of_grown h
      refine .list (Itv.meet_mem (by simpa using Itv.add_mem hl (Itv.mem_pt 1))
        (len_mem (by simpa using hn))) fun u hu => ?_
      rcases List.mem_append.mp hu with hu | hu
      · exact conc_join_left _ (he u hu)
      · simp at hu; subst hu; exact conc_join_right _ hw
  | set _ _ | iter _ => simp only [evalPrim, stuck] at h; cases h

theorem insertSet_ok {l : Itv} {e w : AVal} {va vw : Val} (hc : Conc (.coll l e) va) (hw : Conc w vw)
    (h : (ExceptT.run (evalPrim .insert [va, vw])).run s = (.ok v, s')) :
    Conc (.coll (l.add (.range 0 1)) (e.join w)) v := by
  cases hc with
  | set hl he =>
      simp only [evalPrim] at h
      split at h
      · rename_i ys hys
        obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
        refine .set (mem_add_01 hl (insertSorted_length hys)) fun u hu => ?_
        rcases insertSorted_mem hys u hu with rfl | hu
        · exact conc_join_right _ hw
        · exact conc_join_left _ (he u hu)
      · cases h
  | list _ _ | iter _ => simp only [evalPrim, stuck] at h; cases h

theorem insertMap_join_ok {l : Itv} {ka kv k w : AVal} {hs : List Val} {va vk vw : Val}
    (hc : Conc (.dict l ka kv hs) va) (hk : Conc k vk) (hw : Conc w vw)
    (h : (ExceptT.run (evalPrim .insert [va, vk, vw])).run s = (.ok v, s')) :
    Conc (.dict (l.add (.range 0 1)) (ka.join k) (kv.join w) []) v := by
  cases hc with
  | dict hl hka hkv _ =>
      simp only [evalPrim] at h
      split at h
      · rename_i es hes
        obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
        refine .dict (mem_add_01 hl (insertEntry_length hes)) (fun u hu => ?_) (fun u hu => ?_)
          (fun _ h => by cases h)
        · rcases insertEntry_mem hes u hu with rfl | hu
          · exact conc_join_right _ hk
          · exact conc_join_left _ (hka u hu)
        · rcases insertEntry_mem hes u hu with rfl | hu
          · exact conc_join_right _ hw
          · exact conc_join_left _ (hkv u hu)
      · cases h

theorem insertMap_ok {l : Itv} {ka kv k w : AVal} {hs : List Val} {va vk vw : Val}
    (hc : Conc (.dict l ka kv hs) va) (hk : Conc k vk) (hw : Conc w vw)
    (h : (ExceptT.run (evalPrim .insert [va, vk, vw])).run s = (.ok v, s')) :
    Conc (insertMapA l ka kv k w) v := by
  by_cases hz : l.hi = some 0
  · simp only [insertMapA, hz, ite_true]
    cases hc with
    | @dict _ _ _ _ es hl _ _ _ =>
        have hupper := hl.2 0 hz
        have hlen : es.length = 0 := by omega
        cases List.length_eq_zero_iff.mp hlen
        simp only [evalPrim, insertEntry] at h
        obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
        refine .dict (by simpa using Itv.mem_pt 1) (fun u hu => ?_) (fun u hu => ?_) (fun _ hu => by cases hu)
        · simp only [List.mem_singleton] at hu; subst u; exact hk
        · simp only [List.mem_singleton] at hu; subst u; exact hw
  · simpa only [insertMapA, hz, ite_false] using insertMap_join_ok hc hk hw h

theorem concat_ok {a b : Itv} {e f : AVal} {va vb : Val} (ha : Conc (.coll a e) va) (hb : Conc (.coll b f) vb)
    (h : (ExceptT.run (evalPrim .concat [va, vb])).run s = (.ok v, s')) :
    Conc (.coll (a.add b) (e.join f)) v := by
  cases ha with
  | list hla hea =>
      cases hb with
      | list hlb heb =>
          simp only [evalPrim] at h
          obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
          refine .list (by simpa using Itv.add_mem hla hlb) fun u hu => ?_
          rcases List.mem_append.mp hu with hu | hu
          · exact conc_join_left _ (hea u hu)
          · exact conc_join_right _ (heb u hu)
      | set _ _ | iter _ => simp only [evalPrim, stuck] at h; cases h
  | set _ _ | iter _ => cases hb <;> simp only [evalPrim, stuck] at h <;> cases h

theorem get_ok {l : Itv} {ka kv : AVal} {hs : List Val} {va vk : Val} (hc : Conc (.dict l ka kv hs) va)
    (h : (ExceptT.run (evalPrim .get [va, vk])).run s = (.ok v, s')) : Conc (.opt kv) v := by
  cases hc with
  | dict _ _ hkv _ =>
      simp only [evalPrim, run_pure] at h
      cases h
      split
      · rename_i w hw
        obtain ⟨kvp, hm, rfl⟩ := lookup_mem_snd hw
        exact .some (hkv kvp hm)
      · exact .none _

/-- An iterator of a list (a string is one) or set goes through what it holds (R-10-LOOP-4). -/
theorem iterOf_ok {l : Itv} {e : AVal} {va : Val} (hc : Conc (.coll l e) va)
    (h : (ExceptT.run (evalPrim .iterOf [va])).run s = (.ok v, s')) : Conc (.coll .top e) v := by
  cases hc with
  | list _ he => simp only [evalPrim, run_pure] at h; cases h; exact .iter he
  | set _ he => simp only [evalPrim, run_pure] at h; cases h; exact .iter he
  | iter _ => simp only [evalPrim, stuck] at h; cases h

/-- A map's iterator goes through its entries (R-17-MAP-9). -/
theorem iterOfMap_ok {l : Itv} {k w : AVal} {hs : List Val} {va : Val} (hc : Conc (.dict l k w hs) va)
    (h : (ExceptT.run (evalPrim .iterOf [va])).run s = (.ok v, s')) :
    Conc (.coll .top (.record [("key", k), ("value", w)])) v := by
  cases hc with
  | dict _ hk hw _ =>
      simp only [evalPrim, run_pure] at h; cases h
      exact .iter fun u hu => by
        simp only [List.mem_map] at hu
        obtain ⟨kv, hkv, rfl⟩ := hu
        exact .record _ (.cons (hk kv hkv) (.cons (hw kv hkv) .nil))

theorem iterNext_ok {l : Itv} {e : AVal} {va : Val} (hc : Conc (.coll l e) va)
    (h : (ExceptT.run (evalPrim .iterNext [va])).run s = (.ok v, s')) : Conc (.opt e) v := by
  cases hc with
  | iter he =>
      simp only [evalPrim, run_pure] at h; cases h
      split
      · rename_i w hw; exact .some (he w (List.mem_of_getElem? hw))
      · exact .none _
  | list _ _ | set _ _ => simp only [evalPrim, stuck] at h; cases h

theorem iterAdvance_ok {l : Itv} {e : AVal} {va : Val} (hc : Conc (.coll l e) va)
    (h : (ExceptT.run (evalPrim .iterAdvance [va])).run s = (.ok v, s')) : Conc (.coll l e) v := by
  cases hc with
  | iter he => simp only [evalPrim, run_pure] at h; cases h; exact .iter he
  | list _ _ | set _ _ => simp only [evalPrim, stuck] at h; cases h

theorem some_ok {a : AVal} {va : Val} (hc : Conc a va)
    (h : (ExceptT.run (evalPrim .some [va])).run s = (.ok v, s')) : Conc (.present a) v := by
  simp only [evalPrim, run_pure] at h; cases h; exact .present hc

end results2

theorem if_ok {b : Bool} {x : P AVal} {k : PUnit → P AVal} {m : String} {r : AVal}
    (hr : (if b = true then x else ((unproven m : P PUnit) >>= k)) = .ok r) : x = .ok r := by
  cases b
  · simp [unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
  · exact hr

theorem if_ok' {b : Bool} {x : P AVal} {m : String} {r : AVal}
    (hr : (if b = true then x else (unproven m : P AVal)) = .ok r) : x = .ok r := by
  cases b
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
  · exact hr

/-- **What an accepted primitive returns is admitted.** -/
theorem aprim_ok {op : Prim} {avs : List AVal} {vs : List Val} {pos : Bool} {r : AVal} {v : Val} {s s' : St}
    (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs) (hpa : PosArgOk op vs)
    (hr : aprim op avs pos = .ok r) (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) : Conc r v := by
  by_cases harith : op ∈ arithOps
  · exact aprim_arith_sound harith hcs hr h
  by_cases hrd : ∃ pa pb pr md, op = .roundDiv pa pb pr md
  · obtain ⟨pa, pb, pr, md, rfl⟩ := hrd
    rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨⟨c2, _⟩, _ | _⟩⟩
    all_goals first
      | exact roundDiv_sound c1 c2 hr h
      | (simp only [aprim, pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact .top _)
  by_cases hdi : ∃ places mode, op = .decInt places mode
  · obtain ⟨places, mode, rfl⟩ := hdi
    rcases hcs with _ | ⟨⟨c, _⟩, _ | _⟩
    all_goals first
      | exact decInt_sound c hr h
      | (simp only [aprim, pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact .top _)
  by_cases hpw : ∃ n, op = .pow n
  · obtain ⟨n, rfl⟩ := hpw
    rcases hcs with _ | ⟨⟨c1, _⟩, _ | _⟩
    all_goals first
      | exact pow_sound c1 hr h
      | (simp only [aprim, pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact .top _)
  by_cases hpi : op = .powI
  · subst hpi
    rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨⟨c2, _⟩, _ | _⟩⟩
    all_goals first
      | exact powI_sound c1 c2 hr h
      | (simp only [aprim, pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact .top _)
  by_cases hip : op = .ipow
  · subst hip
    rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨⟨c2, _⟩, _ | _⟩⟩
    all_goals first
      | exact ipow_sound c1 c2 hr h
      | (simp only [aprim, pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact .top _)
  by_cases hpr : op = .powR
  · subst hpr
    rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨⟨c2, _⟩, _ | _⟩⟩
    all_goals first
      | exact powR_sound c1 c2 hr h
      | (simp only [aprim, pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact .top _)
  have hfits : ∀ w ∈ vs, Fits w := fun w hw => by
    obtain ⟨a, _, _, hf⟩ := (hcs.mem_right w hw)
    exact hf
  unfold aprim at hr
  split at hr
  all_goals first
    | (exfalso; apply harith; decide)
    | (exfalso; exact hrd ⟨_, _, _, _, rfl⟩)
    | (exfalso; exact hdi ⟨_, _, rfl⟩)
    | (exfalso; exact hpw ⟨_, rfl⟩)
    | (exfalso; exact hpi rfl)
    | (exfalso; exact hip rfl)
    | (exfalso; exact hpr rfl)
    | skip
  all_goals (try (simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr; done))
  all_goals (try (dsimp only at hr))
  all_goals (first
    | (cases hr; exact .top _)
    | (cases hr; exact posop_ok (by simp) hfits hpa h)
    | (have hr' := if_ok hr; cases hr'
       rcases hcs with _ | ⟨⟨c1, f1⟩, _ | ⟨⟨c2, f2⟩, _ | ⟨⟨c3, f3⟩, _ | _⟩⟩⟩
       all_goals first
         | exact index_ok c1 h | exact update_ok c1 c3 h | exact remove_ok c1 f1 h
         | exact first_ok (.inl rfl) c1 h | exact first_ok (.inr rfl) c1 h)
    | (split at hr
       · have hr' := if_ok' hr; cases hr'
         rcases hcs with _ | ⟨⟨c1, f1⟩, _ | _⟩
         first | exact first_ok (.inl rfl) c1 h | exact first_ok (.inr rfl) c1 h
       · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr)
    | (cases hr
       rcases hcs with _ | ⟨⟨c1, f1⟩, _ | _⟩
       first | exact iterOf_ok c1 h | exact iterOfMap_ok c1 h | exact iterNext_ok c1 h | exact iterAdvance_ok c1 h | exact some_ok c1 h)
    | (cases hr
       rcases hcs with _ | ⟨⟨c1, f1⟩, _ | ⟨⟨c2, f2⟩, _ | ⟨⟨c3, f3⟩, _ | _⟩⟩⟩
       all_goals first
         | exact append_ok c1 c2 h | exact insertSet_ok c1 c2 h | exact insertMap_ok c1 c2 c3 h
         | exact concat_ok c1 c2 h | exact get_ok c1 h)
    | (split at hr
       · cases hr; exact .top _
       · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr)
    -- `valueOr` (finding #910): the present value or the default
    | (cases hr
       rcases hcs with _ | ⟨⟨c1, f1⟩, _ | ⟨⟨c2, f2⟩, _ | _⟩⟩
       exact valueOr_ok c1 c2 h)
    -- `cpList` (finding #1520): the text of a literal
    | (cases hr
       rcases hcs with _ | ⟨⟨c1, f1⟩, _ | _⟩
       exact cpList_ok c1 h)
    | (cases hr
       rcases hcs with _ | ⟨_, _ | _⟩
       first | exact text_ok h | exact textCp_ok h)
    | (cases hr
       rcases hcs with _ | ⟨⟨c1, _⟩, _ | _⟩
       exact fconvDouble_ok c1 h)
    -- `stepCheck` (finding #910): unproven when the step may be 0, else nothing known
    | (split at hr
       · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hr
       · cases hr; exact .top _))

/-! ## Map keys (finding #878)

A map lists keys it certainly holds (`AVal.dict`'s `has`). They are keys of its entries
(`Conc.dict`), so `mapAt` at one of them finds its value, and `get` there is present. An
`insert` at a literal key holds that key and keeps each key that orders apart from it
(`insertEntry` replaces only an entry whose key compares equal). -/

/-- A key of a map's entries is found by `lookup`. -/
theorem lookup_of_mem_keys {k : Val} : ∀ {es : List (Val × Val)}, k ∈ es.map Prod.fst →
    ∃ v, es.lookup k = some v
  | [], h => by simp at h
  | (k', v') :: es, h => by
      simp only [List.lookup_cons]
      split
      · exact ⟨_, rfl⟩
      · rename_i hne
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with rfl | h
        · simp at hne
        · exact lookup_of_mem_keys h

theorem insertEntry_key {k v : Val} : ∀ {es fs : List (Val × Val)}, insertEntry k v es = some fs →
    k ∈ fs.map Prod.fst
  | [], fs, h => by simp only [insertEntry, Option.some.injEq] at h; subst h; simp
  | (k', v') :: es, fs, h => by
      simp only [insertEntry] at h
      split at h
      · cases h; simp
      · cases h; simp
      · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨gs, hg, rfl⟩ := h
        simp only [List.map_cons, List.mem_cons]
        exact .inr (insertEntry_key hg)
      · cases h

theorem insertEntry_keep {k v x : Val} (hx : keyApart k x = true) :
    ∀ {es fs : List (Val × Val)}, insertEntry k v es = some fs → x ∈ es.map Prod.fst → x ∈ fs.map Prod.fst
  | [], fs, h, hm => by simp at hm
  | (k', v') :: es, fs, h, hm => by
      simp only [insertEntry] at h
      split at h
      · cases h
        simp only [List.map_cons, List.mem_cons] at hm ⊢
        exact .inr hm
      · rename_i heq
        cases h
        simp only [List.map_cons, List.mem_cons] at hm ⊢
        rcases hm with rfl | hm
        · simp [keyApart, heq] at hx
        · exact .inr hm
      · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨gs, hg, rfl⟩ := h
        simp only [List.map_cons, List.mem_cons] at hm ⊢
        rcases hm with rfl | hm
        · exact .inl rfl
        · exact .inr (insertEntry_keep hx hg hm)
      · cases h

theorem insKeys_mem {lit : Option Val} {hs : List Val} {k v : Val} {es fs : List (Val × Val)}
    (hlit : ∀ k', lit = some k' → k = k') (hh : ∀ x ∈ hs, x ∈ es.map Prod.fst)
    (h : insertEntry k v es = some fs) : ∀ x ∈ insKeys lit hs, x ∈ fs.map Prod.fst := by
  intro x hx
  cases lit with
  | none => simp [insKeys] at hx
  | some k' =>
      obtain rfl := hlit k' rfl
      simp only [insKeys, List.mem_cons, List.mem_filter] at hx
      rcases hx with rfl | ⟨hx, ha⟩
      · exact insertEntry_key h
      · exact insertEntry_keep ha h (hh x hx)

theorem keyedAt_some {op : Prim} {avs : List AVal} {lit : Option Val} {r : AVal}
    (h : keyedAt op avs lit = some r) :
    ∃ l ka hs k a2, op = .mapAt ∧ avs = [.dict l ka r hs, a2] ∧ lit = some k ∧ k ∈ hs := by
  unfold keyedAt at h
  split at h
  · split at h
    · cases h; exact ⟨_, _, _, _, _, rfl, rfl, rfl, by rename_i hc; simpa using hc⟩
    · cases h
  · cases h

/-- The literal key is the second value. -/
theorem lit_snd {lit : Option Val} {vs : List Val} (hlit : ∀ k, lit = some k → vs[1]? = some k)
    {w1 w2 : Val} {rest : List Val} (hv : vs = w1 :: w2 :: rest) : ∀ k, lit = some k → w2 = k := by
  intro k hk
  have := hlit k hk
  subst hv
  simpa using this

theorem literalRangeList_conc {nm : String} {lo hi : Int} {sup : List String}
    {ex : List (Int × Int)} {xs : List Val}
    (h : literalRangeList lo hi ex xs = true) {u : Val} (hu : u ∈ xs) :
    Conc (.ofTy (.range nm lo hi sup ex)) u := by
  have hd := List.all_eq_true.mp h u hu
  cases u with
  | int i =>
      have ht := of_decide_eq_true hd
      exact .ofTy (.range ht.1 ht.2.1 ht.2.2)
  | _ => cases hd

theorem literalResult_ok {op : Prim} {avs : List AVal} {vs : List Val} {lit leading : Option Val} {r0 : AVal} {v : Val}
    {s s' : St} (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs)
    (hlit : ∀ k, lit = some k → vs[1]? = some k)
    (hlead : ∀ k, leading = some k → vs[0]? = some k) (hr0 : Conc r0 v)
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) : Conc (literalResult op avs lit leading r0) v := by
  unfold literalResult
  split
  · -- an `insert` holds the keys `insKeys` gives
    rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
    have hk := lit_snd hlit rfl
    cases c1 with
    | dict _ _ _ hh =>
        cases hr0 with
        | dict hl hk2 hv2 _ =>
            simp only [evalPrim] at h
            split at h
            · rename_i fs' hes
              obtain ⟨_, he⟩ := fits_maxLength_of_grown h
              cases he
              exact .dict hl hk2 hv2 (insKeys_mem hk hh hes)
            · cases h
  · -- a `get` at a key the map holds is present
    split
    · rename_i hmem
      rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨_, _ | _⟩⟩
      have hk := lit_snd hlit rfl _ rfl
      subst hk
      cases c1 with
      | dict _ _ hv hh =>
          obtain ⟨w, hw⟩ := lookup_of_mem_keys (hh _ (by simpa using hmem))
          simp only [evalPrim, hw, run_pure] at h
          cases h
          obtain ⟨kv, hm, rfl⟩ := lookup_mem_snd hw
          exact .present (hv kv hm)
    · exact hr0
  · -- The suffix really is the literal whose elements were checked.
    split
    · rename_i hfits
      rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨_, _ | _⟩⟩
      have hk := lit_snd hlit rfl _ rfl
      subst hk
      cases c1 with
      | list _ left =>
          simp only [evalPrim] at h
          obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
          cases hr0 with
          | list hlen _ =>
              refine .list hlen fun u hu => ?_
              rcases List.mem_append.mp hu with hu | hu
              · exact left u hu
              · exact literalRangeList_conc hfits hu
      | set _ _ | iter _ => cases h
    · exact hr0
  · -- The prefix is the first value.
    split
    · rename_i hfits
      rcases hcs with _ | ⟨_, _ | ⟨⟨c2, _⟩, _ | _⟩⟩
      have hk := hlead _ rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases c2 with
      | list _ right =>
          simp only [evalPrim] at h
          obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
          cases hr0 with
          | list hlen _ =>
              refine .list hlen fun u hu => ?_
              rcases List.mem_append.mp hu with hu | hu
              · exact literalRangeList_conc hfits hu
              · exact right u hu
      | set _ _ | iter _ => cases h
    · exact hr0
  · exact hr0

/-- An accepted primitive returns an admitted value, including refinements from its literal operand. -/
theorem aprimK_ok {op : Prim} {avs : List AVal} {vs : List Val} {pos : Bool} {lit leading : Option Val} {r : AVal}
    {v : Val} {s s' : St}
    (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs) (hpa : PosArgOk op vs)
    (hlit : ∀ k, lit = some k → vs[1]? = some k)
    (hlead : ∀ k, leading = some k → vs[0]? = some k)
    (hr : aprimK op avs pos lit leading = .ok r) (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) : Conc r v := by
  unfold aprimK at hr
  split at hr
  · rename_i r1 hk
    cases hr
    obtain ⟨l, ka, hs, k, a2, rfl, rfl, rfl, hmem⟩ := keyedAt_some hk
    rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨_, _ | _⟩⟩
    have hk' := lit_snd hlit rfl _ rfl
    subst hk'
    cases c1 with
    | dict _ _ hv hh =>
        obtain ⟨w, hw⟩ := lookup_of_mem_keys (hh _ hmem)
        simp only [evalPrim, hw, run_pure] at h
        cases h
        obtain ⟨kv, hm, rfl⟩ := lookup_mem_snd hw
        exact hv kv hm
  · obtain ⟨r0, hr0, hr⟩ := except_bind_ok hr
    cases hr
    exact literalResult_ok hcs hlit hlead (aprim_ok hcs hpa hr0 h) h

/-- **Obligations 2 and 3**, with the keys a map holds: a subscript at a key the map holds
raises no `IndexOutOfRange`. -/
theorem aprimK_nologic {op : Prim} {avs : List AVal} {vs : List Val} {pos : Bool} {lit leading : Option Val}
    {r : AVal} {e : Signal} {s s' : St}
    (hcs : All2 (fun a w => Conc a w ∧ Fits w) avs vs) (hpos : pos = true → PosValid op vs)
    (hlit : ∀ k, lit = some k → vs[1]? = some k)
    (hr : aprimK op avs pos lit leading = .ok r) (h : (ExceptT.run (evalPrim op vs)).run s = (.error e, s')) :
    NoLogic e := by
  unfold aprimK at hr
  split at hr
  · rename_i r1 hk
    obtain ⟨l, ka, hs, k, a2, rfl, rfl, rfl, hmem⟩ := keyedAt_some hk
    rcases hcs with _ | ⟨⟨c1, _⟩, _ | ⟨_, _ | _⟩⟩
    have hk' := lit_snd hlit rfl _ rfl
    subst hk'
    cases c1 with
    | dict _ _ _ hh =>
        obtain ⟨w, hw⟩ := lookup_of_mem_keys (hh _ hmem)
        simp only [evalPrim, hw, run_pure] at h
        cases h
  · obtain ⟨r0, hr0, -⟩ := except_bind_ok hr
    exact aprim_nologic hcs hpos hr0 h

end Core
