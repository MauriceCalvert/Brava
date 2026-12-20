/-
Featherweight Brava — the relational domain against the real semantics (finding #701).

`RelDom` proves its facts and bounds over a reference semantics of the linear
fragment, `ival`, which reads atoms from a valuation `ρ`. This file connects
`ival` to `evalExpr`: when a linear expression evaluates to an integer, the
evaluation leaves the state unchanged and `ival` computes the same integer
under any valuation that agrees with the frame on the atoms (`PathAgree`:
each variable or field path whose value in the frame is an integer is given
that integer by `ρ`). With this, a fact that `RelDom` derives from a
condition evaluated to `true` (`factsOf_sound`) and a bound `relItv` gives
(`relItv_sound`) hold of the values `evalExpr` computes.
-/
import Std.Data.String.ToInt
import Featherweight.RelDom
import Featherweight.ExprSound
import Featherweight.PureCall

namespace Core.Proof.RelDom

open Core Core.Proof

/-- One step of an atom's path: a field of a record, or (`countF`) the length of a list,
set, map or string, as `count` computes it. -/
def stepV (o : Option Val) (f : String) : Option Val :=
  match o with
  | some (.record _ fvs) => fvs.lookup f
  -- `powF`: 2 raised to a natural number (finding #996)
  | some (.int n) => if f = powF ∧ 0 ≤ n then some (.int (2 ^ n.toNat))
      else if f = powFm ∧ 1 ≤ n then some (.int (2 ^ (n - 1).toNat)) else none
  | some (.list vs) | some (.set vs) => if f = countF then some (.int vs.length) else none
  | some (.map es) => if f = countF then some (.int es.length) else none
  | _ => none

/-- The value of an atom's path in a frame: a live variable, a field of one, or the length of
a variable's collection. -/
def pathVal (env : List (String × Binding)) : Expr → Option Val
  | .var x => (env.lookup x).bind (·.val)
  | .field e f => stepV (pathVal env e) f
  | .prim .count [e] => stepV (pathVal env e) countF
  | .prim .ipow [.val (.int 2), .prim .sub [e, .val (.int 1)]] => stepV (pathVal env e) powFm
  | .prim .ipow [.val (.int 2), e] => stepV (pathVal env e) powF
  | _ => none

/-- The number a value stands for in the linear fragment: an integer, a decimal's units
(`u` of `u·10^-p`; arithmetic and comparison of decimals are on the units of one scale), or an
enumeration literal's ordinal (finding #995: `==` and `<` of one enumeration's literals are
those of their ordinals, `cmpVal`). -/
def numOf : Val → Option Int
  | .int m => some m
  | .dec u _ => some u
  | .lit _ o => some o
  | _ => none

/-- The number a call atom reads for a returned value: a number's, 1 for `TRUE` and 0 for
`FALSE` (a Boolean call atom, finding #819). -/
def atomNum : Val → Option Int
  | .bool b => some (if b then 1 else 0)
  | v => numOf v

theorem atomNum_of_num {v : Val} {m : Int} (h : numOf v = some m) : atomNum v = some m := by
  cases v <;> simp_all [numOf, atomNum]

/-- A valuation agrees with a frame on the paths: every atom whose path holds a number reads it. -/
def VarAgree (ρ : Atom → Int) (env : List (String × Binding)) : Prop :=
  ∀ p a w m, atomOf p = some a → pathVal env p = some w → numOf w = some m → ρ a = m

/-- A call of `g` on `vs` can return the value `v` (in some frame, under some oracle, with
some fuel and headroom). -/
def RetVal (pg : Program) (g : String) (vs : List Val) (v : Val) : Prop :=
  ∃ (cx : Ctx) (fn : Fn) (n : Nat) (s : St) (r : List Val) (t : St), cx.prog = pg ∧
    pg.fns.find? (·.name == g) = some fn ∧
    (ExceptT.run (callFn cx n fn vs)).run s = (.ok (some v, r), t)

/-- A pure call returns one value (`PureCall.call_det`). -/
theorem retVal_det {pg : Program} {g : String} {vs : List Val} {v1 v2 : Val}
    (hc : (PureCall.pureSet pg).contains g = true) (h1 : RetVal pg g vs v1) (h2 : RetVal pg g vs v2) :
    v1 = v2 := by
  obtain ⟨cx1, fn1, n1, s1, r1, t1, hp1, hf1, hr1⟩ := h1
  obtain ⟨cx2, fn2, n2, s2, r2, t2, hp2, hf2, hr2⟩ := h2
  rw [hf1] at hf2; cases hf2
  have hfn := PureCall.pureSet_closed pg g fn1 hc hf1
  obtain ⟨p1, o1⟩ := cx1
  obtain ⟨p2, o2⟩ := cx2
  simp only at hp1 hp2; subst hp1; subst hp2
  have := PureCall.call_det (PureCall.pureSet_closed _) hfn (congrArg Prod.fst hr1) (congrArg Prod.fst hr2)
  simp only [Prod.mk.injEq, Option.some.injEq] at this
  exact this.1

open Classical in
/-- The value a pure call of `g` on `vs` returns, if it returns one (the `Val` twin of `callV`,
unique by `retVal_det`). -/
noncomputable def callRet (pg : Program) (g : String) (vs : List Val) : Option Val :=
  if h : (PureCall.pureSet pg).contains g = true ∧ ∃ v, RetVal pg g vs v then some h.2.choose else none

theorem callRet_spec {pg : Program} {g : String} {vs : List Val} {v : Val}
    (hc : (PureCall.pureSet pg).contains g = true) (hv : RetVal pg g vs v) : callRet pg g vs = some v := by
  have h : (PureCall.pureSet pg).contains g = true ∧ ∃ v, RetVal pg g vs v := ⟨hc, v, hv⟩
  unfold callRet
  rw [dif_pos h]
  exact congrArg some (retVal_det hc h.2.choose_spec hv)

/-- The value of an argument key that is no variable (`isKey`): `#c:g` the value the pure
nullary call `g()` returns, `#i:n` the integer `n`. -/
noncomputable def keyVal (pg : Program) (y : String) : Option Val :=
  match y.toList with
  | '#' :: 'c' :: ':' :: g => callRet pg (String.ofList g) []
  | '#' :: 'i' :: ':' :: ds => (String.ofList ds).toInt?.map .int
  | _ => none

/-- The value of a call atom's argument key in a frame: a key's (`keyVal`), a live variable's. -/
noncomputable def argDec (pg : Program) (env : List (String × Binding)) (y : String) : Option Val :=
  if let some (x, fs) := argPathDec y then
    fs.foldl argFieldVal ((env.lookup x).bind (·.val))
  else if isKey y then keyVal pg y else (env.lookup y).bind (·.val)

@[simp] theorem foldl_argFieldVal_none (fs : List String) : fs.foldl argFieldVal none = none := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact ih

/-- The values of the argument keys `ys` in a frame, when all have one. -/
noncomputable def argVals (pg : Program) (env : List (String × Binding)) (ys : List String) : Option (List Val) :=
  ys.mapM (argDec pg env)

theorem keyC_toList (g : String) : ("#c:" ++ g).toList = '#' :: 'c' :: ':' :: g.toList := by
  rw [String.toList_append]; rfl

theorem keyI_toList (n : Int) : ("#i:" ++ n.repr).toList = '#' :: 'i' :: ':' :: n.repr.toList := by
  rw [String.toList_append]; rfl

theorem argDec_keyC (pg : Program) (env : List (String × Binding)) (g : String) :
    argDec pg env ("#c:" ++ g) = callRet pg g [] := by
  simp [argDec, isKey, keyVal, argPathDec, keyC_toList, String.ofList_toList]

theorem argDec_keyI (pg : Program) (env : List (String × Binding)) (n : Int) :
    argDec pg env ("#i:" ++ n.repr) = some (.int n) := by
  simp [argDec, isKey, keyVal, argPathDec, keyI_toList, String.ofList_toList, Int.toInt?_repr]

theorem argDec_var (pg : Program) (env : List (String × Binding)) {y : String} (h : isKey y = false) :
    argDec pg env y = (env.lookup y).bind (·.val) := by
  simp [argDec, h, argPathDec_noKey h]

/-- A call of `f` on `vs` can return a value that reads the number `m` (`atomNum`: in some
frame, under some oracle, with some fuel and headroom). -/
def CallVal (pg : Program) (f : String) (vs : List Val) (m : Int) : Prop :=
  ∃ (cx : Ctx) (fn : Fn) (n : Nat) (s : St) (r : List Val) (t : St) (v : Val), cx.prog = pg ∧
    pg.fns.find? (·.name == f) = some fn ∧
    (ExceptT.run (callFn cx n fn vs)).run s = (.ok (some v, r), t) ∧ atomNum v = some m

/-- A valuation agrees with a frame on the call atoms (findings #814, #819): a call of a pure
function on the frame's values of its argument variables reads the number it returns. -/
def CallAgree (pg : Program) (ρ : Atom → Int) (env : List (String × Binding)) : Prop :=
  ∀ f ys vs m, (PureCall.pureSet pg).contains f = true → argVals pg env ys = some vs →
    CallVal pg f vs m → ρ (f, callF :: ys) = m

/-- A valuation reads each product atom as the product of its factors (finding #875). -/
def MulAgree (ρ : Atom → Int) : Prop :=
  ∀ a a1 a2, mulDec a = some (a1, a2) → ρ a = ρ a1 * ρ a2

/-- A valuation agrees with a frame: on its paths, on its pure calls and on its products. -/
def PathAgree (pg : Program) (ρ : Atom → Int) (env : List (String × Binding)) : Prop :=
  VarAgree ρ env ∧ CallAgree pg ρ env ∧ MulAgree ρ

/-- A pure call returns one number (`PureCall.call_det`). -/
theorem callVal_det {pg : Program} {f : String} {vs : List Val} {m1 m2 : Int}
    (hc : (PureCall.pureSet pg).contains f = true) (h1 : CallVal pg f vs m1) (h2 : CallVal pg f vs m2) :
    m1 = m2 := by
  obtain ⟨cx1, fn1, n1, s1, r1, t1, v1, hp1, hf1, hr1, hm1⟩ := h1
  obtain ⟨cx2, fn2, n2, s2, r2, t2, v2, hp2, hf2, hr2, hm2⟩ := h2
  rw [hf1] at hf2; cases hf2
  have hfn := PureCall.pureSet_closed pg f fn1 hc hf1
  obtain ⟨p1, o1⟩ := cx1
  obtain ⟨p2, o2⟩ := cx2
  simp only at hp1 hp2; subst hp1; subst hp2
  have := PureCall.call_det (PureCall.pureSet_closed _) hfn (congrArg Prod.fst hr1) (congrArg Prod.fst hr2)
  simp only [Prod.mk.injEq, Option.some.injEq] at this
  rw [this.1] at hm1; rw [hm1] at hm2; exact Option.some.inj hm2

open Classical in
/-- The number a pure call on the values `ovs` returns, if it returns one. -/
noncomputable def callV (pg : Program) (f : String) (ovs : Option (List Val)) : Option Int :=
  match ovs with
  | some vs => if h : (PureCall.pureSet pg).contains f = true ∧ ∃ m, CallVal pg f vs m then some h.2.choose else none
  | none => none

theorem callV_spec {pg : Program} {f : String} {vs : List Val} {m : Int}
    (hc : (PureCall.pureSet pg).contains f = true) (hv : CallVal pg f vs m) : callV pg f (some vs) = some m := by
  have h : (PureCall.pureSet pg).contains f = true ∧ ∃ m, CallVal pg f vs m := ⟨hc, m, hv⟩
  unfold callV
  dsimp only
  rw [dif_pos h]
  exact congrArg some (callVal_det hc h.2.choose_spec hv)

theorem callV_some {pg : Program} {f : String} {ovs : Option (List Val)} {m : Int} (h : callV pg f ovs = some m) :
    ∃ vs, ovs = some vs ∧ (PureCall.pureSet pg).contains f = true ∧ CallVal pg f vs m := by
  unfold callV at h
  split at h
  · rename_i vs
    split at h
    · rename_i hh; cases h; exact ⟨vs, rfl, hh.1, hh.2.choose_spec⟩
    · cases h
  · cases h

/-- A valuation with its call atoms read off the frame (where the call returns a number) and its
product atoms read as the products of their factors. -/
noncomputable def withCalls (pg : Program) (env : List (String × Binding)) (ρ : Atom → Int) : Atom → Int :=
  fun a => if isCallA a then (callV pg a.1 (argVals pg env a.2.tail)).getD (ρ a) else
    match mulDec a with
    | some (a1, a2) => ρ a1 * ρ a2
    | none => ρ a

/-! ### Product atoms (finding #875) -/

theorem splitMul_none : ∀ l : List String, mulF ∉ l → splitMul l = none
  | [], _ => rfl
  | f :: fs, h => by
      have hf : f ≠ mulF := fun e => h (e ▸ List.mem_cons_self ..)
      simp [splitMul, hf, splitMul_none fs (fun hm => h (List.mem_cons_of_mem _ hm))]

theorem splitMul_some : ∀ (l pre post : List String), splitMul l = some (pre, post) →
    l = pre ++ mulF :: post ∧ mulF ∉ pre
  | [], _, _, h => by simp [splitMul] at h
  | f :: fs, pre, post, h => by
      unfold splitMul at h
      split at h
      · rename_i hf; cases h; subst hf; simp
      · rename_i hf
        obtain ⟨⟨p1, p2⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2
        obtain ⟨e, hn⟩ := splitMul_some fs p1 p2 h1
        subst e
        exact ⟨by simp, by simp [Ne.symm hf, hn]⟩

theorem splitMul_app : ∀ (pre post : List String), mulF ∉ pre → splitMul (pre ++ mulF :: post) = some (pre, post)
  | [], post, _ => by simp [splitMul]
  | f :: fs, post, h => by
      have hf : f ≠ mulF := fun e => h (e ▸ List.mem_cons_self ..)
      simp [splitMul, hf, splitMul_app fs post (fun hm => h (List.mem_cons_of_mem _ hm))]

theorem mulDec_key {a a1 a2 : Atom} (h : mulDec a = some (a1, a2)) : isKey a1.1 = false ∧ isKey a2.1 = false := by
  unfold mulDec at h
  split at h
  · split at h
    · rename_i hc; cases h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact ⟨hc.1.2, hc.2⟩
    · cases h
  · cases h

/-- What a product atom's factors are. -/
theorem mulDec_some {a a1 a2 : Atom} (h : mulDec a = some (a1, a2)) :
    isCallA a = false ∧ isCallA a1 = false ∧ isCallA a2 = false ∧ mulDec a1 = none ∧ mulDec a2 = none ∧
      a1.1 = a.1 ∧ a2.1 ∈ a.2 := by
  unfold mulDec at h
  split at h
  · rename_i pre y post hs
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨hca, hcy⟩, hcp⟩, -⟩, -⟩ := hc
      obtain ⟨e, hnp⟩ := splitMul_some _ _ _ hs
      have hpost : mulF ∉ post := by simpa using hcp
      refine ⟨hca, ?_, hcy, ?_, ?_, rfl, by rw [e]; simp⟩
      · unfold isCallA at hca ⊢
        obtain ⟨x, l⟩ := a
        simp only at e hca ⊢
        subst e
        cases pre with
        | nil => simp [callF]
        | cons g gs => simpa using hca
      · unfold mulDec; rw [splitMul_none _ hnp]
      · unfold mulDec; rw [splitMul_none _ hpost]
    · cases h
  · cases h

/-- A call atom is no product atom. -/
theorem mulDec_call {a : Atom} (h : isCallA a = true) : mulDec a = none := by
  cases hm : mulDec a with
  | none => rfl
  | some p => rw [(mulDec_some hm).1] at h; cases h

theorem isMulA_false {a : Atom} (h : isMulA a = false) : mulDec a = none := by
  simpa [isMulA] using h

theorem mulDec_of_mulPath {a : Atom} (h : mulF ∉ a.2) : mulDec a = none := by
  unfold mulDec; rw [splitMul_none _ h]

/-- An atom's path never steps through `mulF`. -/
theorem atomOf_noMul : ∀ (p : Expr) (a : Atom), atomOf p = some a → mulF ∉ a.2
  | .var x, a, h => by simp [atomOf] at h; subst h; simp
  | .field e f, a, h => by
      unfold atomOf at h
      split at h
      · cases h
      · rename_i hf
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        have := atomOf_noMul e b hb
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨this, fun h' => hf (.inr (.inl h'.symm))⟩
  | .prim op args, a, h => by
      unfold atomOf at h
      split at h
      all_goals first | contradiction | skip
      all_goals (try (rename_i hne _; clear hne))
      all_goals
        rename_i e heq; cases heq
        cases hb : atomOf e with
        | none => simp [hb] at h
        | some b =>
        simp [hb] at h
        first | subst h | obtain ⟨-, rfl⟩ := h
        have := atomOf_noMul e b hb
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨this, by simp [countF, mulF, powF, powFm]⟩
  | .val _, _, h | .record _ _, _, h | .inject _ _, _, h | .call _ _, _, h
  | .callValue _ _ _ _, _, h | .gateway _ _, _, h => by simp [atomOf] at h

/-- An atom read from a key never steps through `powF` (finding #996). -/
theorem atomOf_pow_root : ∀ (p : Expr) (a : Atom), atomOf p = some a → isKey a.1 = true → powF ∉ a.2
  | .var x, a, h, _ => by simp [atomOf] at h; subst h; simp
  | .field e f, a, h, hk => by
      unfold atomOf at h
      split at h
      · cases h
      · rename_i hf
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        have := atomOf_pow_root e b hb hk
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨this, fun h' => hf (.inr (.inr (.inl h'.symm)))⟩
  | .prim op args, a, h, hk => by
      unfold atomOf at h
      split at h
      all_goals first | contradiction | skip
      all_goals (try (rename_i hne _; clear hne))
      · rename_i e heq; cases heq
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        have := atomOf_pow_root e b hb hk
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨this, by simp [countF, powF]⟩
      all_goals
        rename_i e heq; cases heq
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
        · rename_i hkb
          cases h
          exact absurd hk (by simpa using hkb)
  | .val _, _, h, _ | .record _ _, _, h, _ | .inject _ _, _, h, _ | .call _ _, _, h, _
  | .callValue _ _ _ _, _, h, _ | .gateway _ _, _, h, _ => by simp [atomOf] at h

/-- An atom read from a key never steps through `powFm` (finding #996). -/
theorem atomOf_powm_root : ∀ (p : Expr) (a : Atom), atomOf p = some a → isKey a.1 = true → powFm ∉ a.2
  | .var x, a, h, _ => by simp [atomOf] at h; subst h; simp
  | .field e f, a, h, hk => by
      unfold atomOf at h
      split at h
      · cases h
      · rename_i hf
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        have := atomOf_powm_root e b hb hk
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨this, fun h' => hf (.inr (.inr (.inr h'.symm)))⟩
  | .prim op args, a, h, hk => by
      unfold atomOf at h
      split at h
      all_goals first | contradiction | skip
      all_goals (try (rename_i hne _; clear hne))
      · rename_i e heq; cases heq
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        have := atomOf_powm_root e b hb hk
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨this, by simp [countF, powFm]⟩
      all_goals
        rename_i e heq; cases heq
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
        · rename_i hkb
          cases h
          exact absurd hk (by simpa using hkb)
  | .val _, _, h, _ | .record _ _, _, h, _ | .inject _ _, _, h, _ | .call _ _, _, h, _
  | .callValue _ _ _ _, _, h, _ | .gateway _ _, _, h, _ => by simp [atomOf] at h

theorem mulDec_atomOf {p : Expr} {a : Atom} (h : atomOf p = some a) : mulDec a = none :=
  mulDec_of_mulPath (atomOf_noMul p a h)

/-- A valuation with its product atoms read as the products of their factors. -/
def withMuls (ρ : Atom → Int) : Atom → Int := fun a =>
  match mulDec a with
  | some (a1, a2) => ρ a1 * ρ a2
  | none => ρ a

theorem withMuls_none {ρ : Atom → Int} {a : Atom} (h : mulDec a = none) : withMuls ρ a = ρ a := by
  simp [withMuls, h]

theorem withMuls_mul (ρ : Atom → Int) : MulAgree (withMuls ρ) := by
  intro a a1 a2 h
  obtain ⟨-, -, -, h1, h2, -⟩ := mulDec_some h
  rw [withMuls_none h1, withMuls_none h2]; simp [withMuls, h]

/-! ### Facts multiplied by an atom at least 0 (`mulScale`, finding #991) -/

theorem nonNeg_val {box : Box} {ρ : Atom → Int} {w : Atom} (hb : BoxOK box ρ) (h : nonNeg box w = true) :
    0 ≤ ρ w := by
  unfold nonNeg at h
  cases hl : (box w).lo with
  | none => rw [hl] at h; cases h
  | some l => rw [hl] at h; exact Int.le_trans (of_decide_eq_true h) ((hb w).1 l hl)

theorem scaleTerm_eval {ρ : Atom → Int} (hm : MulAgree ρ) {left : Bool} {w : Atom} :
    ∀ (ts ts' : Terms), ts.mapM (scaleTerm left w) = some ts' → sumT ρ ts' = ρ w * sumT ρ ts
  | [], ts', h => by simp at h; subst h; simp [sumT]
  | (x, k) :: ts, ts', h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨t1, h1, ts'', h2, rfl⟩ := h
      cases left with
      | false =>
        simp only [scaleTerm, Bool.false_eq_true, ite_false] at h1
        split at h1
        · rename_i hok
          cases h1
          simp only [sumT, scaleTerm_eval hm ts ts'' h2, hm _ _ _ (beq_iff_eq.mp hok), Int.mul_add]
          congr 1
          rw [Int.mul_comm (ρ x), Int.mul_left_comm]
        · cases h1
      | true =>
        simp only [scaleTerm, ite_true] at h1
        split at h1
        · rename_i hok
          cases h1
          simp only [sumT, scaleTerm_eval hm ts ts'' h2, hm _ _ _ (beq_iff_eq.mp hok), Int.mul_add]
          congr 1
          rw [Int.mul_left_comm]
        · cases h1

theorem scaleBy_sound {box : Box} {ρ : Atom → Int} (hb : BoxOK box ρ) (hm : MulAgree ρ) {left : Bool}
    {a w : Atom} {f g : Lin} (hf : f.eval ρ ≤ 0) (h : scaleBy box left a w f = some g) : g.eval ρ ≤ 0 := by
  unfold scaleBy at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨ts', hts, rfl⟩ := Option.map_eq_some_iff.mp h
    have hw := nonNeg_val hb hc.1
    have hs : sumT ρ (ts' ++ [(w, f.c)]) = ρ w * f.eval ρ := by
      rw [sumT_append, scaleTerm_eval hm f.ts ts' hts]
      simp only [sumT, Lin.eval, Int.add_zero, Int.mul_add]
      rw [Int.add_comm, Int.mul_comm f.c]
    show 0 + sumT ρ (ts' ++ [(w, f.c)]) ≤ 0
    rw [hs, Int.zero_add]
    exact Int.mul_nonpos_of_nonneg_of_nonpos hw hf
  · cases h

/-- **`mulScale` is sound**: each fact it gives holds where `fs` holds, in the box, with
products read as products. -/
theorem mulScale_holds {fs gs : Facts} {box : Box} {ρ : Atom → Int} (hb : BoxOK box ρ) (hm : MulAgree ρ)
    (hf : Holds ρ fs) : Holds ρ (mulScale fs gs box) := by
  intro g hg
  unfold mulScale at hg
  obtain ⟨uv, -, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨f, hfm, hg⟩ := List.mem_flatMap.mp hg
  rcases List.mem_append.mp hg with hg | hg
  · exact scaleBy_sound hb hm (hf f hfm) (Option.mem_toList.mp hg)
  · exact scaleBy_sound hb hm (hf f hfm) (Option.mem_toList.mp hg)

theorem atomOf_not_call : ∀ (p : Expr) (a : Atom), atomOf p = some a → isCallA a = false
  | .var x, a, h => by simp [atomOf] at h; subst h; rfl
  | .field e f, a, h => by
      unfold atomOf at h
      split at h
      · cases h
      · rename_i hf
        cases he : atomOf e with
        | none => simp [he] at h
        | some a' =>
          simp [he] at h
          first | subst h | obtain ⟨-, rfl⟩ := h
          have ih := atomOf_not_call e a' he
          unfold isCallA at ih ⊢
          cases h2 : a'.2 with
          | nil => have hf' : ¬ f = callF := fun e => hf (.inl e); simp [hf']
          | cons g gs => rw [h2] at ih; simpa using ih
  | .prim op args, a, h => by
      unfold atomOf at h
      split at h
      all_goals first | contradiction | skip
      all_goals (try (rename_i hne _; clear hne))
      all_goals
        rename_i e heq; cases heq
        cases he : atomOf e with
        | none => simp [he] at h
        | some a' =>
          simp [he] at h
          first | subst h | obtain ⟨-, rfl⟩ := h
          have ih := atomOf_not_call e a' he
          unfold isCallA at ih ⊢
          cases h2 : a'.2 with
          | nil => simp [countF, callF, powF, powFm]
          | cons g gs => rw [h2] at ih; simpa using ih
  | .val _, _, h | .record _ _, _, h | .inject _ _, _, h | .call _ _, _, h
  | .callValue _ _ _ _, _, h | .gateway _ _, _, h => by simp [atomOf] at h

theorem isCallA_eq {a : Atom} (h : isCallA a = true) : a = (a.1, callF :: a.2.tail) := by
  obtain ⟨f, l⟩ := a
  cases l with
  | nil => simp [isCallA] at h
  | cons g gs => simp [isCallA] at h; subst h; rfl

theorem withCalls_var {pg : Program} {env : List (String × Binding)} {ρ : Atom → Int} (h : VarAgree ρ env) :
    VarAgree (withCalls pg env ρ) env := by
  intro p a w m hp hw hm
  simp only [withCalls, atomOf_not_call p a hp, Bool.false_eq_true, if_false, mulDec_atomOf hp]
  exact h p a w m hp hw hm

theorem withCalls_agree {pg : Program} {env : List (String × Binding)} {ρ : Atom → Int} (h : VarAgree ρ env) :
    PathAgree pg (withCalls pg env ρ) env := by
  refine ⟨withCalls_var h, fun f ys vs m hc ha hv => ?_, fun a a1 a2 hd => ?_⟩
  · simp only [withCalls, isCallA, List.head?_cons, beq_self_eq_true, if_true, List.tail_cons, ha,
      callV_spec hc hv, Option.getD_some]
  · obtain ⟨hca, hc1, hc2, hm1, hm2, -⟩ := mulDec_some hd
    simp [withCalls, hca, hc1, hc2, hm1, hm2, hd]

/-- A valuation that agrees on paths and calls, with its products read as products, agrees. -/
theorem withMuls_agree {pg : Program} {env : List (String × Binding)} {ρ : Atom → Int}
    (hv : VarAgree ρ env) (hc : CallAgree pg ρ env) : PathAgree pg (withMuls ρ) env := by
  refine ⟨fun p a w m hp hw hm => ?_, fun f ys vs m hf ha hcv => ?_, withMuls_mul ρ⟩
  · rw [withMuls_none (mulDec_atomOf hp)]; exact hv p a w m hp hw hm
  · rw [withMuls_none (mulDec_call (by simp [isCallA]))]; exact hc f ys vs m hf ha hcv

/-- A call atom of `withCalls` reads what an agreeing valuation of another frame reads, when the
two frames give its arguments the same values and the base valuation already does. -/
theorem withCalls_call {pg : Program} {env env' : List (String × Binding)} {ρ ρ' : Atom → Int}
    (hρ' : CallAgree pg ρ' env') {a : Atom} (hca : isCallA a = true)
    (hargs : argVals pg env a.2.tail = argVals pg env' a.2.tail)
    (hin : ρ a = ρ' a) : withCalls pg env ρ a = ρ' a := by
  unfold withCalls
  split
  · rename_i hc
    rw [hargs]
    cases hv : callV pg a.1 (argVals pg env' a.2.tail) with
    | none => simpa using hin
    | some m =>
      obtain ⟨vs, hvs, hcon, hcv⟩ := callV_some hv
      simp only [Option.getD_some]
      have := hρ' a.1 a.2.tail vs m hcon hvs hcv
      rw [← isCallA_eq hc] at this
      exact this.symm
  · rename_i hc; exact absurd hca hc

theorem argDec_congr {pg : Program} {env env' : List (String × Binding)} {y : String}
    (h : env'.lookup (argBase y) = env.lookup (argBase y)) : argDec pg env y = argDec pg env' y := by
  cases hp : argPathDec y with
  | none => simp [argDec, hp, show env'.lookup y = env.lookup y by simpa [argBase, hp] using h]
  | some path => simp [argDec, hp, show env'.lookup path.1 = env.lookup path.1 by simpa [argBase, hp] using h]

theorem argVals_congr {pg : Program} {env env' : List (String × Binding)} :
    ∀ {ys : List String}, (∀ y ∈ ys, env'.lookup (argBase y) = env.lookup (argBase y)) →
      argVals pg env ys = argVals pg env' ys
  | [], _ => rfl
  | y :: ys, h => by
      simp only [argVals, List.mapM_cons] at *
      rw [argDec_congr (h y (List.mem_cons_self ..))]
      have ih := argVals_congr (pg := pg) (ys := ys) (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp only [argVals] at ih
      rw [ih]

theorem mentionsA_fst {x : String} {a : Atom} (h : mentionsA x a = false) : a.1 ≠ x := by
  intro he; simp [mentionsA, he] at h

theorem mentionsA_args {x y : String} {a : Atom} (h : mentionsA x a = false) (hc : isCallA a = true)
    (hy : y ∈ a.2.tail) : argBase y ≠ x := by
  intro he
  have hm : y ∈ a.2 := List.mem_of_mem_tail hy
  have ha : a.2.any (argDepends x) = true := List.any_eq_true.mpr ⟨y, hm, by simp [argDepends, he]⟩
  simp [mentionsA, hc, ha] at h

/-- The value of an atom's path, by its structured name. -/
def pathValA (env : List (String × Binding)) (a : Atom) : Option Val :=
  a.2.foldl stepV ((env.lookup a.1).bind (·.val))

/-- `pathVal` of `2 ** e` for an `e` that is no `p - 1`: the power step of `e`'s path. -/
theorem pathVal_ipow2 (env : List (String × Binding)) {e : Expr}
    (hne : ∀ e', e = .prim .sub [e', .val (.int 1)] → False) :
    pathVal env (.prim .ipow [.val (.int 2), e]) = stepV (pathVal env e) powF := by
  conv => lhs; unfold pathVal
  split
  all_goals (try (rename_i heq; cases heq; done))
  · rename_i heq; cases heq; exact absurd rfl (hne _)
  · rename_i heq; cases heq; rfl
  · rename_i hg; exact absurd rfl (hg e)

theorem pathVal_atom (env : List (String × Binding)) :
    ∀ (p : Expr) (a : Atom), atomOf p = some a → pathVal env p = pathValA env a
  | .var x, a, h => by simp [atomOf] at h; subst h; simp [pathVal, pathValA]
  | .field e f, a, h => by
      cases he : atomOf e with
      | none => simp [atomOf, he] at h
      | some a' =>
        simp [atomOf, he] at h; obtain ⟨_, h⟩ := h; subst h
        have ih := pathVal_atom env e a' he
        simp only [pathVal, pathValA, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
        rw [ih]
  | .prim op args, a, h => by
      unfold atomOf at h
      split at h
      all_goals first | contradiction | skip
      · rename_i e heq; cases heq
        cases he : atomOf e with
        | none => simp [he] at h
        | some a' =>
          simp [he] at h
          first | subst h | obtain ⟨-, rfl⟩ := h
          have ih := pathVal_atom env e a' he
          simp only [pathVal, pathValA, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
          rw [ih]
      · rename_i e heq; cases heq
        cases he : atomOf e with
        | none => simp [he] at h
        | some a' =>
          simp [he] at h
          first | subst h | obtain ⟨-, rfl⟩ := h
          have ih := pathVal_atom env e a' he
          simp only [pathVal, pathValA, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
          rw [ih]
      · rename_i e hne heq; cases heq
        cases he : atomOf e with
        | none => simp [he] at h
        | some a' =>
          simp [he] at h
          first | subst h | obtain ⟨-, rfl⟩ := h
          have ih := pathVal_atom env e a' he
          rw [pathVal_ipow2 env hne]
          simp only [pathValA, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
          rw [ih]
  | .val _, _, h | .record _ _, _, h | .inject _ _, _, h | .call _ _, _, h
  | .callValue _ _ _ _, _, h | .gateway _ _, _, h => by simp [atomOf] at h


theorem stpres_ok {α : Type} {x : M α} (hp : StPres x) {s s' : St} {v : α}
    (h : (ExceptT.run x).run s = (.ok v, s')) : s' = s := by
  have := hp s; rw [h] at this; exact this

theorem run_pure {α : Type} (a : α) (s : St) : (ExceptT.run (pure a : M α)).run s = (.ok a, s) := rfl

theorem evalArgs_cons_ok {cx : Ctx} {n : Nat} {a : Expr} {as : List Expr} {s s' : St} {vs : List Val}
    (h : (ExceptT.run (evalArgs cx n (a :: as))).run s = (.ok vs, s')) :
    ∃ k, n = k + 1 ∧ ∃ va vs' s1, (ExceptT.run (evalExpr cx k a)).run s = (.ok va, s1) ∧
      (ExceptT.run (evalArgs cx k as)).run s1 = (.ok vs', s') ∧ vs = va :: vs' := by
  cases n with
  | zero => simp [evalArgs] at h; cases h
  | succ k =>
      rw [evalArgs] at h
      obtain ⟨va, s1, h1, h2⟩ := bind_ok h
      obtain ⟨vs', s2, h3, h4⟩ := bind_ok h2
      cases h4
      exact ⟨k, rfl, va, vs', s1, h1, h3, rfl⟩

theorem evalArgs_nil_ok {cx : Ctx} {n : Nat} {s s' : St} {vs : List Val}
    (h : (ExceptT.run (evalArgs cx n [])).run s = (.ok vs, s')) : s' = s ∧ vs = [] := by
  cases n with
  | zero => simp [evalArgs] at h; cases h
  | succ k => rw [evalArgs] at h; cases h; exact ⟨rfl, rfl⟩; omega

/-- Evaluating a path reads it from the frame, and changes nothing. -/
theorem path_eval {cx : Ctx} : ∀ (n : Nat) (p : Expr) (a : Atom) (s s' : St) (v : Val),
    atomOf p = some a → (ExceptT.run (evalExpr cx n p)).run s = (.ok v, s') →
    s' = s ∧ pathVal s.env p = some v
  | 0, _, _, _, _, _, _, h => by simp [evalExpr] at h; cases h
  | n + 1, .var x, _, s, s', v, _, h => by
      rw [evalExpr] at h
      have hs := readVar_st x s
      rw [h] at hs
      obtain ⟨b, hb, hv⟩ := readVar_ok h
      exact ⟨by simpa using hs, by simp [pathVal, hb, hv]⟩
  | n + 1, .field r f, a, s, s', v, ha, h => by
      rw [evalExpr] at h
      obtain ⟨w, s1, h1, h2⟩ := bind_ok h
      cases hr : atomOf r with
      | none => simp [atomOf, hr] at ha
      | some ar =>
        obtain ⟨rfl, hp⟩ := path_eval n r ar s s1 w hr h1
        cases w with
        | record nm fvs =>
            simp only at h2
            split at h2
            · rename_i u hu
              cases h2
              exact ⟨rfl, by simp [pathVal, stepV, hp, hu]⟩
            · cases h2
        | _ => cases h2
  | n + 1, .prim op args, a, s, s', v, ha, h => by
      unfold atomOf at ha
      split at ha
      all_goals first | contradiction | skip
      · rename_i x heq
        cases heq
        cases hx : atomOf x with
        | none => simp [hx] at ha
        | some ax =>
        rw [evalExpr_prim (by decide) (by decide)] at h
        obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
        obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
        obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR
        obtain ⟨rfl, hp⟩ := path_eval k x ax s _ va hx hA
        simp only [pathVal] at hp ⊢
        rw [hp]
        cases va <;> simp [evalPrim, stuck] at h2 <;> (try cases h2) <;>
          first | exact ⟨rfl, by simp [stepV]⟩ | skip
      · -- `2 ** (p - 1)` (finding #996): the power of a natural exponent less one
        rename_i x heq
        cases heq
        cases hx : atomOf x with
        | none => simp [hx] at ha
        | some ax =>
        rw [evalExpr_prim (by decide) (by decide)] at h
        obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
        obtain ⟨k, rfl, v2, vs1, s2, hA2, hR, rfl⟩ := evalArgs_cons_ok h1
        obtain ⟨j, rfl, vd, vs2, s3, hD, hR2, rfl⟩ := evalArgs_cons_ok hR
        obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
        obtain ⟨rfl, rfl, _⟩ := evalExpr_val hA2
        cases j with
        | zero => simp [evalExpr] at hD; cases hD
        | succ j =>
        rw [evalExpr_prim (by decide) (by decide)] at hD
        obtain ⟨ws, s4, h3, h4⟩ := bind_ok hD
        obtain ⟨i, rfl, va, ws1, s5, hA, hR3, rfl⟩ := evalArgs_cons_ok h3
        obtain ⟨i2, rfl, w1, ws2, s6, hA1, hR4, rfl⟩ := evalArgs_cons_ok hR3
        obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR4
        cases i2 with
        | zero => simp [evalExpr] at hA1; cases hA1
        | succ i2 =>
        obtain ⟨rfl, rfl, _⟩ := evalExpr_val hA1
        obtain ⟨rfl, hp⟩ := path_eval _ x ax _ _ va hx hA
        simp only [pathVal] at hp ⊢
        rw [hp]
        cases va <;> simp [evalPrim, stuck] at h4 <;> (try cases h4)
        all_goals first | (cases vd <;> simp [evalPrim, stuck] at h4) | skip
        rename_i m
        simp only [evalPrim] at h2
        split at h2
        · rename_i hm
          cases h2
          refine ⟨rfl, ?_⟩
          simp only [stepV, powF, powFm]
          simp
          omega
        · cases h2
      · -- `2 ** p` (finding #996): the power of a natural exponent
        rename_i x hne heq
        cases heq
        cases hx : atomOf x with
        | none => simp [hx] at ha
        | some ax =>
        rw [evalExpr_prim (by decide) (by decide)] at h
        obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
        obtain ⟨k, rfl, v2, vs1, s2, hA2, hR, rfl⟩ := evalArgs_cons_ok h1
        obtain ⟨j, rfl, va, vs2, s3, hA, hR2, rfl⟩ := evalArgs_cons_ok hR
        obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
        obtain ⟨rfl, rfl, _⟩ := evalExpr_val hA2
        obtain ⟨rfl, hp⟩ := path_eval j x ax _ _ va hx hA
        rw [pathVal_ipow2 _ hne]
        rw [hp]
        cases va <;> simp [evalPrim, stuck] at h2 <;> (try cases h2) <;> (try split at h2) <;>
          (try cases h2) <;> first | exact ⟨rfl, by simp_all [stepV, powF]⟩ | skip
  | n + 1, .val _, _, _, _, _, ha, _
  | n + 1, .record _ _, _, _, _, _, ha, _ | n + 1, .inject _ _, _, _, _, _, ha, _
  | n + 1, .call _ _, _, _, _, _, ha, _ | n + 1, .callValue _ _ _ _, _, _, _, _, ha, _
  | n + 1, .gateway _ _, _, _, _, _, ha, _ => by simp [atomOf] at ha

theorem evalPrim_add_num {a b v : Val} {s s' : St} {m : Int}
    (h : (ExceptT.run (evalPrim .add [a, b])).run s = (.ok v, s')) (hm : numOf v = some m) :
    ∃ x y, numOf a = some x ∧ numOf b = some y ∧ m = x + y := by
  cases a <;> cases b <;> simp [evalPrim] at h <;> (try split at h) <;> (try cases h) <;>
    simp_all [numOf]

theorem evalPrim_sub_num {a b v : Val} {s s' : St} {m : Int}
    (h : (ExceptT.run (evalPrim .sub [a, b])).run s = (.ok v, s')) (hm : numOf v = some m) :
    ∃ x y, numOf a = some x ∧ numOf b = some y ∧ m = x - y := by
  cases a <;> cases b <;> simp [evalPrim] at h <;> (try split at h) <;> (try cases h) <;>
    simp_all [numOf]

theorem evalPrim_mul_lit {c : Int} {b v : Val} {s s' : St} {m : Int}
    (h : (ExceptT.run (evalPrim .mul [.int c, b])).run s = (.ok v, s')) (hm : numOf v = some m) :
    ∃ y, numOf b = some y ∧ m = c * y := by
  cases b <;> simp [evalPrim] at h <;> (try split at h) <;> (try cases h) <;>
    simp_all [numOf]

theorem evalPrim_mul_litR {c : Int} {b v : Val} {s s' : St} {m : Int}
    (h : (ExceptT.run (evalPrim .mul [b, .int c])).run s = (.ok v, s')) (hm : numOf v = some m) :
    ∃ y, numOf b = some y ∧ m = y * c := by
  cases b <;> simp [evalPrim] at h <;> (try split at h) <;> (try cases h) <;>
    simp_all [numOf]

theorem evalPrim_neg_num {a v : Val} {s s' : St} {m : Int}
    (h : (ExceptT.run (evalPrim .neg [a])).run s = (.ok v, s')) (hm : numOf v = some m) :
    ∃ x, numOf a = some x ∧ m = -x := by
  cases a <;> simp [evalPrim] at h <;> (try split at h) <;> (try cases h) <;>
    simp_all [numOf]

theorem evalPrim_num_add {a b v : Val} {s s' : St} {x y : Int} (hx : numOf a = some x) (hy : numOf b = some y)
    (h : (ExceptT.run (evalPrim .add [a, b])).run s = (.ok v, s')) : ∃ m, numOf v = some m := by
  cases a <;> cases b <;> simp [numOf] at hx hy <;> simp [evalPrim] at h <;> (try split at h) <;>
    (try cases h) <;> simp [numOf]

theorem evalPrim_num_sub {a b v : Val} {s s' : St} {x y : Int} (hx : numOf a = some x) (hy : numOf b = some y)
    (h : (ExceptT.run (evalPrim .sub [a, b])).run s = (.ok v, s')) : ∃ m, numOf v = some m := by
  cases a <;> cases b <;> simp [numOf] at hx hy <;> simp [evalPrim] at h <;> (try split at h) <;>
    (try cases h) <;> simp [numOf]

theorem evalPrim_num_neg {a v : Val} {s s' : St} {x : Int} (hx : numOf a = some x)
    (h : (ExceptT.run (evalPrim .neg [a])).run s = (.ok v, s')) : ∃ m, numOf v = some m := by
  cases a <;> simp [numOf] at hx <;> simp [evalPrim] at h <;> (try split at h) <;>
    (try cases h) <;> simp [numOf]

theorem evalPrim_num_mul {c : Int} {b v : Val} {s s' : St} {y : Int} (hy : numOf b = some y)
    (h : (ExceptT.run (evalPrim .mul [.int c, b])).run s = (.ok v, s')) : ∃ m, numOf v = some m := by
  cases b <;> simp [numOf] at hy <;> simp [evalPrim] at h <;> (try split at h) <;>
    (try cases h) <;> simp [numOf]

theorem evalPrim_num_mulR {c : Int} {b v : Val} {s s' : St} {y : Int} (hy : numOf b = some y)
    (h : (ExceptT.run (evalPrim .mul [b, .int c])).run s = (.ok v, s')) : ∃ m, numOf v = some m := by
  cases b <;> simp [numOf] at hy <;> simp [evalPrim] at h <;> (try split at h) <;>
    (try cases h) <;> simp [numOf]

/-- The atom's path holds a number in the frame, where it holds a value at all. -/
def NumPath (env : List (String × Binding)) (a : Atom) : Prop :=
  ∀ w, pathValA env a = some w → ∃ m, numOf w = some m

/-- The atom holds a number: its path, or for a product atom both factors' paths (finding #875). -/
def NumAtom (env : List (String × Binding)) (a : Atom) : Prop :=
  match mulDec a with
  | some (a1, a2) => NumPath env a1 ∧ NumPath env a2
  | none => NumPath env a

theorem numAtom_plain {env : List (String × Binding)} {a : Atom} (h : mulDec a = none)
    (hn : NumAtom env a) : NumPath env a := by
  unfold NumAtom at hn; rw [h] at hn; exact hn

/-- Every atom of a form holds a number in the frame, where it holds a value at all. -/
def NumAtoms (env : List (String × Binding)) (l : Lin) : Prop :=
  ∀ p ∈ l.ts, isCallA p.1 = false → NumAtom env p.1

/-- A product of two numbers that evaluates is the product of their numbers. -/
theorem evalPrim_mul2 {a b v : Val} {s s' : St} {m : Int}
    (h : (ExceptT.run (evalPrim .mul [a, b])).run s = (.ok v, s')) (hm : numOf v = some m) :
    ∃ x y, numOf a = some x ∧ numOf b = some y ∧ m = x * y := by
  cases a <;> cases b <;> simp [evalPrim] at h <;> (try split at h) <;> (try cases h) <;>
    simp_all [numOf]

theorem evalPrim_num_mul2 {a b v : Val} {s s' : St} {x y : Int} (hx : numOf a = some x) (hy : numOf b = some y)
    (h : (ExceptT.run (evalPrim .mul [a, b])).run s = (.ok v, s')) : ∃ m, numOf v = some m := by
  cases a <;> cases b <;> simp [numOf] at hx hy <;> simp [evalPrim] at h <;> (try split at h) <;>
    (try cases h) <;> simp [numOf]

/-- The product atom of two atoms of expressions has them as its factors. -/
theorem mulDec_mulA {a b : Expr} {x y : Atom} (ha : atomOf a = some x) (hb : atomOf b = some y)
    (hkx : isKey x.1 = false) (hky : isKey y.1 = false) : mulDec (mulA x y) = some (x, y) := by
  have hcx := atomOf_not_call _ _ ha
  have hcy := atomOf_not_call _ _ hb
  have hnx := atomOf_noMul _ _ ha
  have hny := atomOf_noMul _ _ hb
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hnx hny
  have hc : isCallA (x1, x2 ++ mulF :: y1 :: y2) = false := by
    cases x2 with
    | nil => simp [isCallA, mulF, callF]
    | cons g gs => simpa [isCallA] using hcx
  simp only at hkx hky
  simp only [mulDec, mulA, splitMul_app x2 _ hnx, hc, hcy, hkx, hky, Bool.not_false, Bool.true_and,
    Bool.and_true]
  simp [hny]

theorem NumAtoms.left {env : List (String × Binding)} {a b : Lin} (h : NumAtoms env (a.add b)) :
    NumAtoms env a := fun p hp => h p (List.mem_append_left _ hp)

theorem NumAtoms.right {env : List (String × Binding)} {a b : Lin} (h : NumAtoms env (a.add b)) :
    NumAtoms env b := fun p hp => h p (List.mem_append_right _ hp)

theorem NumAtoms.unscale {env : List (String × Binding)} {k : Int} {a : Lin} (h : NumAtoms env (a.scale k)) :
    NumAtoms env a := fun p hp => h (p.1, k * p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- A nullary call that evaluates leaves the frame's variables unchanged and returns a value a
call of its function returns (`RetVal`). -/
theorem eval_call0 {cx : Ctx} {n : Nat} {g : String} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx n (.call g []))).run s = (.ok v, s')) :
    s'.env = s.env ∧ RetVal cx.prog g [] v := by
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  rw [evalExpr] at h
  obtain ⟨fn, s2, hf, hq1⟩ := bind_ok h
  unfold findFn at hf
  cases hfind : cx.prog.fns.find? (·.name == g) with
  | none => rw [hfind] at hf; cases hf
  | some fn' =>
  rw [hfind] at hf
  cases hf
  split at hq1
  · obtain ⟨_, _, h0, _⟩ := bind_ok hq1; cases h0
  obtain ⟨vs, s3, hargs, hq2⟩ := bind_ok hq1
  obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hargs
  obtain ⟨rp, s4, hcall, hq3⟩ := bind_ok hq2
  obtain ⟨r, fin⟩ := rp
  have he4 := (congrArg (fun q => q.2.env) hcall).symm.trans (callFn_env cx n _ [] _)
  simp only at hq3
  split at hq3
  · cases hq3
    exact ⟨he4, cx, _, n, _, fin, _, rfl, hfind, hcall⟩
  · cases hq3

/-- The argument-key field path follows exactly the evaluator's record reads. -/
theorem evalExpr_argPath {cx : Ctx} : ∀ (e : Expr) {n s s' v x fs},
    exprArgPath e = some (x, fs) → (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s') →
    s' = s ∧ fs.foldl argFieldVal ((s.env.lookup x).bind (·.val)) = some v
  | .var y, n, s, s', v, x, fs, hp, he => by
    simp only [exprArgPath, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨hs, hv⟩ := path_eval n (.var y) (y, []) s s' v rfl he
    exact ⟨hs, by simpa [pathVal] using hv⟩
  | .field e f, n, s, s', v, x, fs, hp, he => by
    cases n with
    | zero => simp [evalExpr] at he; cases he
    | succ n =>
      cases hk : exprArgPath e with
      | none => simp [exprArgPath, hk] at hp
      | some pair =>
        obtain ⟨base, path⟩ := pair
        simp only [exprArgPath, hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        rw [evalExpr] at he
        obtain ⟨w, s1, h1, h2⟩ := bind_ok he
        obtain ⟨rfl, hv⟩ := evalExpr_argPath e hk h1
        cases w with
        | record nm fvs =>
          simp only at h2
          split at h2
          · rename_i u hu
            cases h2
            exact ⟨rfl, by simp [List.foldl_append, hv, argFieldVal, hu]⟩
          · cases h2
        | _ => cases h2
  | .val _, _, _, _, _, _, _, h, _ | .prim .., _, _, _, _, _, _, h, _
  | .call .., _, _, _, _, _, _, h, _ | .record .., _, _, _, _, _, _, h, _
  | .inject .., _, _, _, _, _, _, h, _ | .callValue .., _, _, _, _, _, _, h, _
  | .gateway .., _, _, _, _, _, _, h, _ | .opaque .., _, _, _, _, _, _, h, _ => by cases h

/-- Evaluating arguments that have keys (`argV`) of pure functions (`argPure`) reads their
keys' values (`argVals`), and leaves the frame's variables unchanged. -/
theorem evalArgs_argV {cx : Ctx} : ∀ (n : Nat) (args : List Expr) (ys : List String) (s s' : St) (vs : List Val),
    args.all (argPure cx.prog) = true → args.mapM argV = some ys →
    (ExceptT.run (evalArgs cx n args)).run s = (.ok vs, s') →
    s'.env = s.env ∧ argVals cx.prog s.env ys = some vs
  | n, [], ys, s, s', vs, _, hy, h => by
      simp at hy; subst hy
      obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok h
      exact ⟨rfl, rfl⟩
  | n, a :: as, ys, s, s', vs, hp, hy, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hp
      cases hys : as.mapM argV with
      | none => simp [List.mapM_cons, hys] at hy
      | some ys' =>
      cases hka : argV a with
      | none => simp [List.mapM_cons, hys, hka] at hy
      | some y =>
      simp [List.mapM_cons, hys, hka] at hy; subst hy
      obtain ⟨k, rfl, va, vs', s1, h1, h2, rfl⟩ := evalArgs_cons_ok h
      have hd : s1.env = s.env ∧ argDec cx.prog s.env y = some va := by
        cases a with
        | var x =>
          simp only [argV] at hka
          split at hka
          · cases hka
          · rename_i hk
            cases hka
            obtain ⟨rfl, hp⟩ := path_eval k (.var y) (y, []) s s1 va rfl h1
            simp only [pathVal] at hp
            exact ⟨rfl, by rw [argDec_var _ _ (by simpa using hk)]; exact hp⟩
        | field r f =>
          cases hp' : exprArgPath (.field r f) with
          | none => simp [argV, hp'] at hka
          | some path =>
            obtain ⟨x, fs⟩ := path
            have hkey : argPath x fs = some y := by simpa [argV, hp'] using hka
            obtain ⟨rfl, hv⟩ := evalExpr_argPath (.field r f) hp' h1
            exact ⟨rfl, by simpa [argDec, argPath_spec hkey] using hv⟩
        | call g gs =>
          cases gs with
          | cons _ _ => simp [argV] at hka
          | nil =>
            simp only [argV, Option.some.injEq] at hka; subst hka
            obtain ⟨he, hr⟩ := eval_call0 h1
            simp only [argPure] at hp
            exact ⟨he, by rw [argDec_keyC]; exact callRet_spec hp.1 hr⟩
        | val w =>
          cases w with
          | int m =>
            simp only [argV, Option.some.injEq] at hka; subst hka
            cases k with
            | zero => simp [evalExpr] at h1; cases h1
            | succ j =>
              obtain ⟨rfl, rfl, _⟩ := evalExpr_val h1
              exact ⟨rfl, argDec_keyI _ _ m⟩
          | _ => simp [argV] at hka
        | _ => simp [argV] at hka
      obtain ⟨he1, hd⟩ := hd
      obtain ⟨he2, ih⟩ := evalArgs_argV k as ys' _ _ vs' hp.2 hys h2
      rw [he1] at ih
      refine ⟨he2.trans he1, ?_⟩
      simp only [argVals, List.mapM_cons] at ih ⊢
      simp [hd, ih]

/-- Binding a value to a numeric type gives a number. -/
theorem conform_num_rel {t : Ty} {u w : Val} {s1 s2 : St} (ht : t.numRen = true)
    (h : (ExceptT.run (conform t u)).run s1 = (.ok w, s2)) : ∃ m, numOf w = some m := by
  have hw : w = u := by
    cases t <;> simp [Ty.numRen] at ht <;> cases u <;> unfold conform at h <;>
      (try split at h) <;> (try split at h) <;>
      simp_all [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run, raise, stuck,
        throw, throwThe, MonadExceptOf.throw]
    all_goals (first | (cases h; rfl) | (cases h))
  subst hw
  cases w with
  | int n => exact ⟨n, rfl⟩
  | dec u p => exact ⟨u, rfl⟩
  | _ =>
    exfalso
    cases t <;> simp [Ty.numRen] at ht <;>
      simp [conform, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
        StateT.pure] at h <;> exact absurd (congrArg Prod.fst h) (by simp)

/-- A call of a function with a numeric result type that returns a value returns a number. -/
theorem callFn_num {cx : Ctx} {n : Nat} {fn : Fn} {vs : List Val} {s t : St} {v : Val} {r : List Val} {ty : Ty}
    (hres : fn.result = some ty) (ht : ty.numRen = true)
    (h : (ExceptT.run (callFn cx n fn vs)).run s = (.ok (some v, r), t)) : ∃ m, numOf v = some m := by
  cases n with
  | zero => unfold callFn at h; cases h
  | succ j =>
  replace h := callFn_inner_ok h
  rw [frameCall_run] at h
  split at h
  · cases h
  have hA := congrArg Prod.fst h
  simp only at hA
  obtain ⟨s5, hq⟩ := PureCall.fst_ok_run hA
  unfold callInner at hq
  obtain ⟨_, s6, _, h1⟩ := bind_ok hq
  obtain ⟨_, s7, _, h2⟩ := bind_ok h1
  obtain ⟨ex, s8, _, h3⟩ := bind_ok h2
  cases ex with
  | ok u =>
      simp only [hres] at h3
      first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0)
  | error sg =>
    cases sg with
    | ret u =>
        simp only [hres] at h3
        obtain ⟨w, s10, hcf, hm2⟩ := bind_ok h3
        obtain ⟨_, s11, _, hm3⟩ := bind_ok hm2
        try simp only [pure_bind] at hm3
        obtain ⟨_, s12, _, h5⟩ := bind_ok hm3
        obtain ⟨_, s13, _, h6⟩ := bind_ok h5
        obtain ⟨fins, s14, _, h7⟩ := bind_ok h6
        cases h7
        exact conform_num_rel ht hcf
    | _ => first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0) | (simp only [hres] at h3; cases h3)

/-- `ival` computes what `evalExpr` computes on the linear fragment, in a frame `env`: a linear
expression that evaluates leaves the frame's bindings as they were, a number it computes (an
integer, or a decimal's units) is the one `ival` gives under a valuation that agrees with the
frame, and where every path atom holds a number, so does the result. A call atom is a pure call
of a function with a numeric result (`callAtom`): its value is the number the call returns
(`CallAgree`). -/
theorem lin_eval' {cx : Ctx} (ρ : Atom → Int) (env : List (String × Binding)) (hρ : PathAgree cx.prog ρ env) :
    ∀ (n : Nat) (e : Expr) (l : Lin) (s s' : St) (v : Val),
    linOf cx.prog e = some l → (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s') → s.env = env →
    s'.env = env ∧ (∀ m, numOf v = some m → ival ρ e = some m) ∧
      (NumAtoms env l → ∃ m, numOf v = some m) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro e l s s' v hl h hse
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  have hlt : n < n + 1 := Nat.lt_succ_self n
  unfold linOf at hl
  split at hl
  · -- literal
    obtain ⟨rfl, rfl, _⟩ := evalExpr_val h
    exact ⟨hse, fun m hm => by simp [numOf] at hm; simp [ival, hm], fun _ => ⟨_, rfl⟩⟩
  · -- a + b
    rename_i a b
    cases ha : linOf cx.prog a <;> cases hb : linOf cx.prog b <;> simp [ha, hb, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
    obtain ⟨e2, iha, na⟩ := ih (j + 1) (by omega) a _ s s2 va ha hA hse
    obtain ⟨e3, ihb, nb⟩ := ih j (by omega) b _ _ _ vb hb hB e2
    refine ⟨stpres_ok (evalPrim_st .add [va, vb]) h2 ▸ e3, fun m hm => ?_, fun hn => ?_⟩
    · obtain ⟨x, y, hx, hy, rfl⟩ := evalPrim_add_num h2 hm
      simp [ival, iha x hx, ihb y hy, bind, Option.bind, pure]
    · obtain ⟨x, hx⟩ := na hn.left
      obtain ⟨y, hy⟩ := nb hn.right
      exact evalPrim_num_add hx hy h2
  · -- a - b
    rename_i a b
    cases ha : linOf cx.prog a <;> cases hb : linOf cx.prog b <;> simp [ha, hb, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
    obtain ⟨e2, iha, na⟩ := ih (j + 1) (by omega) a _ s s2 va ha hA hse
    obtain ⟨e3, ihb, nb⟩ := ih j (by omega) b _ _ _ vb hb hB e2
    refine ⟨stpres_ok (evalPrim_st .sub [va, vb]) h2 ▸ e3, fun m hm => ?_, fun hn => ?_⟩
    · obtain ⟨x, y, hx, hy, rfl⟩ := evalPrim_sub_num h2 hm
      simp [ival, iha x hx, ihb y hy, bind, Option.bind, pure]
    · obtain ⟨x, hx⟩ := na (NumAtoms.left (b := _) hn)
      obtain ⟨y, hy⟩ := nb (NumAtoms.unscale (NumAtoms.right hn))
      exact evalPrim_num_sub hx hy h2
  · -- -a
    rename_i a
    cases ha : linOf cx.prog a <;> simp [ha, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR
    obtain ⟨e2, iha, na⟩ := ih k (by omega) a _ _ _ va ha hA hse
    refine ⟨stpres_ok (evalPrim_st .neg [va]) h2 ▸ e2, fun m hm => ?_, fun hn => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := evalPrim_neg_num h2 hm
      simp [ival, iha x hx, bind, Option.bind, pure]
    · obtain ⟨x, hx⟩ := na hn.unscale
      exact evalPrim_num_neg hx h2
  · -- k * a
    rename_i c a
    cases ha : linOf cx.prog a <;> simp [ha, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
    obtain ⟨rfl, rfl, _⟩ := evalExpr_val hA
    obtain ⟨e3, ihb, nb⟩ := ih j (by omega) a _ _ _ vb ha hB hse
    refine ⟨stpres_ok (evalPrim_st .mul [.int c, vb]) h2 ▸ e3, fun m hm => ?_, fun hn => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := evalPrim_mul_lit h2 hm
      simp [ival, ihb y hy, bind, Option.bind, pure]
    · obtain ⟨y, hy⟩ := nb hn.unscale
      exact evalPrim_num_mul hy h2
  · -- a * k
    rename_i a c hne
    cases ha : linOf cx.prog a <;> simp [ha, bind, Option.bind] at hl
    subst hl
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := by
      cases j with
      | zero => simp [evalExpr] at hB; cases hB
      | succ j' => exact ⟨j', rfl⟩
    obtain ⟨e2, iha, na⟩ := ih (j + 1 + 1) (by omega) a _ _ _ va ha hA hse
    obtain ⟨rfl, rfl, _⟩ := evalExpr_val hB
    refine ⟨stpres_ok (evalPrim_st .mul [va, .int c]) h2 ▸ e2, fun m hm => ?_, fun hn => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := evalPrim_mul_litR h2 hm
      rw [ival.eq_6 ρ a c hne]
      simp [iha y hy, bind, Option.bind, pure]
    · obtain ⟨y, hy⟩ := na hn.unscale
      exact evalPrim_num_mulR hy h2
  · -- a variable
    rename_i x
    simp only [Option.some.injEq] at hl
    subst hl
    obtain ⟨rfl, hp⟩ := path_eval (n + 1) (.var x) (x, []) s s' v rfl h
    rw [hse] at hp
    refine ⟨hse, fun m hm => by simp [ival, hρ.1 (.var x) _ v m rfl hp hm], fun hn => ?_⟩
    rw [pathVal_atom _ (.var x) (x, []) rfl] at hp
    exact numAtom_plain (mulDec_atomOf (p := .var x) rfl) (hn ((x, []), 1) (List.mem_singleton_self _) rfl) v hp
  · -- a field path
    rename_i r f
    cases hx : atomOf (.field r f) with
    | none => simp [hx] at hl
    | some a =>
      simp [hx] at hl
      subst hl
      obtain ⟨rfl, hp⟩ := path_eval (n + 1) (.field r f) a s s' v hx h
      rw [hse] at hp
      refine ⟨hse, fun m hm => by simp [ival, hx, hρ.1 (.field r f) a v m hx hp hm], fun hn => ?_⟩
      rw [pathVal_atom _ (.field r f) a hx] at hp
      exact numAtom_plain (mulDec_atomOf hx) (hn (a, 1) (List.mem_singleton_self _) (atomOf_not_call _ a hx)) v hp
  · -- a length `count(p)`
    rename_i r
    cases hx : atomOf (.prim .count [r]) with
    | none => simp [hx] at hl
    | some a =>
      simp [hx] at hl
      subst hl
      obtain ⟨rfl, hp⟩ := path_eval (n + 1) (.prim .count [r]) a s s' v hx h
      rw [hse] at hp
      refine ⟨hse, fun m hm => by simp [ival, hx, hρ.1 (.prim .count [r]) a v m hx hp hm], fun hn => ?_⟩
      rw [pathVal_atom _ (.prim .count [r]) a hx] at hp
      exact numAtom_plain (mulDec_atomOf hx) (hn (a, 1) (List.mem_singleton_self _) (atomOf_not_call _ a hx)) v hp
  · -- a power `2 ** p` (finding #996)
    rename_i r
    cases hx : atomOf (.prim .ipow [.val (.int 2), r]) with
    | none => simp [hx] at hl
    | some a =>
      simp [hx] at hl
      subst hl
      obtain ⟨rfl, hp⟩ := path_eval (n + 1) (.prim .ipow [.val (.int 2), r]) a s s' v hx h
      rw [hse] at hp
      refine ⟨hse, fun m hm => by simp [ival, hx, hρ.1 (.prim .ipow [.val (.int 2), r]) a v m hx hp hm], fun hn => ?_⟩
      rw [pathVal_atom _ (.prim .ipow [.val (.int 2), r]) a hx] at hp
      exact numAtom_plain (mulDec_atomOf hx) (hn (a, 1) (List.mem_singleton_self _) (atomOf_not_call _ a hx)) v hp
  · -- a call atom
    rename_i f args
    cases hca : callAtom cx.prog f args with
    | none => simp [hca] at hl
    | some a =>
    simp only [hca, Option.map_some, Option.some.injEq] at hl
    subst hl
    unfold callAtom at hca
    split at hca
    · rename_i hpn
      simp only [Bool.and_eq_true] at hpn
      obtain ⟨⟨hpure, hnum⟩, hall⟩ := hpn
      cases hys : args.mapM argV with
      | none => simp [hys] at hca
      | some ys =>
      simp only [hys, Option.map_some, Option.some.injEq] at hca
      subst hca
      rw [evalExpr] at h
      obtain ⟨fn, s2, hf, hq1⟩ := bind_ok h
      unfold findFn at hf
      unfold resNum at hnum
      cases hfind : cx.prog.fns.find? (·.name == f) with
      | none => rw [hfind] at hf; cases hf
      | some fn' =>
      rw [hfind] at hf hnum
      simp only at hnum
      cases hf
      split at hq1
      · obtain ⟨_, _, h0, _⟩ := bind_ok hq1; cases h0
      obtain ⟨vs, s3, hargs, hq2⟩ := bind_ok hq1
      obtain ⟨he3, hav⟩ := evalArgs_argV n args ys _ s3 vs hall hys hargs
      rw [hse] at hav
      obtain ⟨rp, s4, hcall, hq3⟩ := bind_ok hq2
      obtain ⟨r, fin⟩ := rp
      have he4 : s4.env = env :=
        ((congrArg (fun q => q.2.env) hcall).symm.trans (callFn_env cx n fn vs _)).trans (he3.trans hse)
      simp only at hq3
      split at hq3
      · rename_i v'
        cases hq3
        refine ⟨he4, fun m hm => ?_, fun _ => ?_⟩
        · have := hρ.2.1 f ys _ m hpure hav ⟨cx, fn, n, _, fin, _, _, rfl, hfind, hcall, atomNum_of_num hm⟩
          simp [ival, hys, this]
        · cases hr : fn.result with
          | none => rw [hr] at hnum; cases hnum
          | some ty => rw [hr] at hnum; exact callFn_num hr hnum hcall
      · cases hq3
    · simp at hca
  · -- a product of two atoms (finding #875)
    rename_i a b _ _
    cases ha : atomOf a with
    | none => simp [ha] at hl
    | some x =>
    cases hb : atomOf b with
    | none => simp [ha, hb] at hl
    | some y =>
    simp only [ha, hb] at hl
    split at hl
    · cases hl
    rename_i hk
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hk
    obtain ⟨hkx, hky⟩ := hk
    simp only [Option.some.injEq] at hl
    subst hl
    have hmd := mulDec_mulA ha hb hkx hky
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
    obtain ⟨hs2, hpa⟩ := path_eval (j + 1) a x s s2 va ha hA
    obtain ⟨hs3, hpb⟩ := path_eval j b y s2 _ vb hb hB
    rw [hs2] at hpb
    rw [hse] at hpa hpb
    refine ⟨?_, fun m hm => ?_, fun hn => ?_⟩
    · have := stpres_ok (evalPrim_st .mul [va, vb]) h2
      subst this; subst hs3; subst hs2; exact hse
    · obtain ⟨p, q, hp, hq, rfl⟩ := evalPrim_mul2 h2 hm
      have e1 := hρ.1 a x va p ha hpa hp
      have e2 := hρ.1 b y vb q hb hpb hq
      have e3 := hρ.2.2 (mulA x y) x y hmd
      rw [ival_mul ρ ha hb, e3, e1, e2]
    · have hnm := hn (mulA x y, 1) (List.mem_singleton_self _) (mulDec_some hmd).1
      unfold NumAtom at hnm
      rw [hmd] at hnm
      rw [pathVal_atom _ a x ha] at hpa
      rw [pathVal_atom _ b y hb] at hpb
      obtain ⟨p, hp⟩ := hnm.1 va hpa
      obtain ⟨q, hq⟩ := hnm.2 vb hpb
      exact evalPrim_num_mul2 hp hq h2
  · -- a proof-mode opaque term (finding #910) never evaluates
    exact (evalExpr_opaque_ok h).elim
  · simp at hl

theorem lin_eval {cx : Ctx} (ρ : Atom → Int) (n : Nat) (e : Expr) (l : Lin) (s s' : St) (v : Val)
    (hl : linOf cx.prog e = some l) (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s'))
    (hρ : PathAgree cx.prog ρ s.env) :
    s'.env = s.env ∧ (∀ m, numOf v = some m → ival ρ e = some m) ∧
      (NumAtoms s.env l → ∃ m, numOf v = some m) :=
  lin_eval' ρ s.env hρ n e l s s' v hl h rfl

/-- A condition that evaluates to `true` in a frame yields facts that hold of the frame.
The condition's comparisons are over linear integer expressions (what `factsOf` reads). -/
theorem relItv_eval {cx : Ctx} {ρ : Atom → Int} {fs : Facts} {box : Box}
    (hf : Holds ρ fs) (hb : BoxOK box ρ) {n : Nat} {e : Expr} {l : Lin} {s s' : St} {m : Int}
    (hl : linOf cx.prog e = some l) {v : Val} (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s'))
    (hv : numOf v = some m) (hρ : PathAgree cx.prog ρ s.env) : (relItv cx.prog fs box e).mem m :=
  relItv_sound hf hb ((lin_eval ρ n e l s s' _ hl h hρ).2.1 m hv)

/-- The facts of an analysis state hold of a frame: under every valuation that agrees with
the frame's integer paths. The conjunct the statement proofs carry beside `SInv` (finding #701). -/
def FHolds (pg : Program) (fs : Facts) (env : List (String × Binding)) : Prop :=
  ∀ ρ, PathAgree pg ρ env → Holds ρ fs

theorem fholds_nil {pg : Program} {env : List (String × Binding)} : FHolds pg [] env :=
  fun _ _ f hf => nomatch hf


/-! ## The facts in the analysis (finding #701)

An atom's path read off the frame by its structured name (`pathValA`) is the path's value
(`pathVal_atom`); the state's view of the path (`pathAV`) admits it (`conc_pathAV`). A frame
always has an agreeing valuation inside the state's box (`exists_agree`), which is what lets a
bound from `relItv` be used (`relMeet_conc`), and a condition evaluated to `b` gives the
guarded facts of `condF c b` (`condFacts_sound`). -/

/-- A number admitted by an abstract value lies in its interval. -/
theorem itv_mem_of_conc {v : AVal} {w : Val} {m : Int} (hc : Conc v w) (hm : numOf w = some m) :
    v.itv.mem m := by
  cases hc with
  | int h => simp [numOf] at hm; subst hm; exact h
  | dec _ h => simp [numOf] at hm; subst hm; exact h
  | ofTy ht =>
    rename_i t
    cases t <;> simp only [AVal.itv] <;> try exact Itv.mem_top m
    cases ht with
    | range h1 h2 _ => simp [numOf] at hm; subst hm; exact Itv.mem_range h1 h2
  | _ => first | exact Itv.mem_top m | simp [numOf] at hm

theorem one_le_two_pow : ∀ k : Nat, (1 : Int) ≤ 2 ^ k
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ]; have := one_le_two_pow k; omega

/-- What `powAV` admits: `2 ** n` for a natural `n` that `v`'s interval holds (finding #996). -/
theorem conc_powAV {v : AVal} {n : Int} (hm : v.itv.mem n) (hn : 0 ≤ n) :
    Conc (powAV v) (.int (2 ^ n.toNat)) := by
  have h1 := one_le_two_pow n.toNat
  have h2 : (Itv.range 2 2).mem 2 := Itv.mem_range (by omega) (by omega)
  have key : ∀ (m : Int) (M : Option Int), 0 ≤ m → m ≤ n → (∀ M', M = some M' → n ≤ M') →
      Conc (.num ⟨some (max 1 (((Itv.range 2 2).ipow m M).lo.getD 1)), ((Itv.range 2 2).ipow m M).hi⟩)
        (.int (2 ^ n.toNat)) := by
    intro m M hm0 hmn hM
    have hr := ipow_mem (k := n) h2 hm0 hmn hM
    refine .int ⟨fun l hl => ?_, fun h hh => hr.2 h hh⟩
    simp only [Option.some.injEq] at hl
    subst hl
    cases hlo : ((Itv.range 2 2).ipow m M).lo with
    | none => simp only [Option.getD_none]; omega
    | some l0 => have := hr.1 l0 hlo; simp only [Option.getD_some]; omega
  unfold powAV
  split
  · rename_i a b hlo hhi
    have ha := hm.1 a hlo
    have hb := hm.2 b hhi
    split
    · rename_i hab
      obtain ⟨rfl, _⟩ := hab
      have : n = a := by omega
      subst this
      exact .int (Itv.mem_pt _)
    · exact key _ _ (Int.le_max_left _ _) (by omega) (fun M' hM' => by cases hM'; exact hb)
  · rename_i lo hi _
    refine key _ _ (Int.le_max_left _ _) ?_ (fun M' hM' => hm.2 M' hM')
    cases hl : v.itv.lo with
    | none => simp only [Option.getD_none]; omega
    | some l => have := hm.1 l hl; simp only [Option.getD_some]; omega

/-- What `powAVm` admits: `2 ** (n - 1)` for an `n` at least 1 that `v`'s interval holds. -/
theorem conc_powAVm {v : AVal} {n : Int} (hm : v.itv.mem n) (hn : 1 ≤ n) :
    Conc (powAVm v) (.int (2 ^ (n - 1).toNat)) := by
  unfold powAVm
  have h1 : (v.itv.add (.pt (-1))).mem (n + -1) := Itv.add_mem hm (Itv.mem_pt _)
  have h2 : n + -1 = n - 1 := by omega
  rw [h2] at h1
  exact conc_powAV (v := .num _) h1 (by omega)

/-- `fieldAV` off the power steps is the field step it always was. -/
theorem fieldAV_ne {v : AVal} {f : String} (h : f ≠ powF) (h' : f ≠ powFm) : fieldAV v f =
    match v with
    | .record fs => (fs.lookup f).getD .top
    | .coll l _ | .dict l _ _ _ => if f = countF then .num l else .top
    | _ => .top := by
  unfold fieldAV
  split <;> simp_all

theorem conc_fieldAV {v : AVal} {o : Option Val} (hc : ∀ w, o = some w → Conc v w) (f : String) :
    ∀ w', stepV o f = some w' → Conc (fieldAV v f) w' := by
  intro w' h
  rcases o with _ | w
  · simp [stepV] at h
  have hcv := hc _ rfl
  by_cases hp : f = powF
  · subst hp
    cases w with
    | int n =>
      simp only [stepV] at h
      split at h
      · rename_i hn
        cases h
        have hm : v.itv.mem n := itv_mem_of_conc hcv rfl
        cases hcv with
        | int _ => exact conc_powAV hm hn.2
        | ofTy ht =>
          rename_i t
          cases ht <;> simp only [fieldAV] <;> first | exact conc_powAV hm hn.2 | exact .top _
        | _ => simp only [fieldAV]; exact .top _
      · cases h
    | record nm fvs =>
      simp only [stepV] at h
      cases hcv with
      | top => exact .top _
      | record _ hf =>
        obtain ⟨a, ha, hca⟩ := hf.lookup _ w' h
        simp [fieldAV, ha]; exact hca
      | ofTy ht => rename_i t; cases t <;> simp only [fieldAV] <;> first | exact .top _ | cases ht
    | _ => simp [stepV, powF, countF] at h
  by_cases hq : f = powFm
  · subst hq
    cases w with
    | int n =>
      simp only [stepV, powF, powFm] at h
      split at h
      · rename_i hn; simp at hn
      · split at h
        · rename_i hn
          cases h
          have hm : v.itv.mem n := itv_mem_of_conc hcv rfl
          cases hcv with
          | int _ => exact conc_powAVm hm hn.2
          | ofTy ht =>
            rename_i t
            cases ht <;> simp only [fieldAV, powF, powFm] <;> first | exact conc_powAVm hm hn.2 | exact .top _
          | _ => simp only [fieldAV]; exact .top _
        · cases h
    | record nm fvs =>
      simp only [stepV] at h
      cases hcv with
      | top => exact .top _
      | record _ hf =>
        obtain ⟨a, ha, hca⟩ := hf.lookup _ w' h
        simp [fieldAV, ha]; exact hca
      | ofTy ht => rename_i t; cases t <;> simp only [fieldAV] <;> first | exact .top _ | cases ht
    | _ => simp [stepV, powFm, countF] at h
  · rw [fieldAV_ne hp hq]
    cases w <;> simp only [stepV] at h <;> (try simp only [hp, hq, false_and, if_false, ite_false] at h) <;>
      (try (cases h; done)) <;> cases v <;>
      (try exact .top _) <;> (try (cases hcv; done))
    all_goals first
      | (cases hcv with
         | record _ hf =>
           obtain ⟨a, ha, hca⟩ := hf.lookup f w' h
           simp [ha]; exact hca)
      | (split at h
         · rename_i hf; cases h; simp only [hf, if_true]; cases hcv <;> exact .int ‹_›
         · cases h)

theorem conc_foldl : ∀ (fs : List String) (v : AVal) (o : Option Val), (∀ w, o = some w → Conc v w) →
    ∀ w, fs.foldl stepV o = some w → Conc (fs.foldl fieldAV v) w
  | [], _, _, h => h
  | f :: fs, v, o, h => conc_foldl fs _ _ (conc_fieldAV h f)

/-- The state's view of an atom admits the atom's value in a frame it covers. -/
theorem conc_pathAV {st : AState} {env : List (String × Binding)} (hcov : Covers st env) (a : Atom)
    {w : Val} (hw : pathValA env a = some w) : Conc (pathAV st a) w := by
  refine conc_foldl a.2 _ _ (fun w h => ?_) w hw
  cases hl : env.lookup a.1 with
  | none => simp [hl] at h
  | some b =>
    simp [hl] at h
    exact hcov a.1 b w hl h

/-- An abstract value `numAV` accepts admits numbers only. -/
theorem num_of_numAV {v : AVal} {w : Val} (hn : numAV v = true) (hc : Conc v w) : ∃ m, numOf w = some m := by
  cases hc with
  | int _ => exact ⟨_, rfl⟩
  | dec _ _ => exact ⟨_, rfl⟩
  | flt _ _ h1 h2 => simp [numAV, h1, h2] at hn
  | ofTy ht =>
    rename_i t
    cases t <;> simp [numAV] at hn
    · cases ht with
      | range _ _ _ => exact ⟨_, rfl⟩
    · cases ht with
      | integral _ => exact ⟨_, rfl⟩
    · cases ht with
      | enum _ => exact ⟨_, rfl⟩
  | lit _ _ => exact ⟨_, rfl⟩
  | _ => simp [numAV] at hn

def itvPick (i : Itv) : Int :=
  match i.lo, i.hi with
  | some l, _ => l
  | none, some h => h
  | none, none => 0

theorem itvPick_mem {i : Itv} (h : i.isEmpty = false) : i.mem (itvPick i) := by
  rcases i with ⟨_ | l, _ | u⟩ <;> simp [itvPick, Itv.mem, Itv.isEmpty] at h ⊢ <;> omega

theorem boxOf_nonempty (st : AState) (a : Atom) : (boxOf st a).isEmpty = false := by
  unfold boxOf
  dsimp only
  split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    exact h.2

/-- A frame the state covers has a valuation that agrees with it and lies in the state's box
(a call atom's box is `top`). -/
theorem exists_agree {pg : Program} {st : AState} {env : List (String × Binding)} (hcov : Covers st env) :
    ∃ ρ, PathAgree pg ρ env ∧ BoxOK (boxOf st) ρ := by
  let ρ0 : Atom → Int := fun a => match (pathValA env a).bind numOf with
    | some m => m
    | none => itvPick (boxOf st a)
  have hv : VarAgree ρ0 env := by
    intro p a w m hp hw hm
    rw [pathVal_atom env p a hp] at hw
    simp [ρ0, hw, hm]
  refine ⟨withCalls pg env ρ0, withCalls_agree hv, fun a => ?_⟩
  by_cases hc : isCallA a = true
  · have : boxOf st a = .top := by unfold boxOf; simp [hc]
    rw [this]; exact Itv.mem_top _
  by_cases hmu : isMulA a = true
  · have : boxOf st a = .top := by unfold boxOf; simp [hmu]
    rw [this]; exact Itv.mem_top _
  · have hmn : mulDec a = none := isMulA_false (by simpa using hmu)
    have hw : withCalls pg env ρ0 a = ρ0 a := by simp [withCalls, hc, hmn]
    rw [hw]
    show (boxOf st a).mem (match (pathValA env a).bind numOf with
      | some m => m
      | none => itvPick (boxOf st a))
    cases h : pathValA env a with
    | none => simpa using itvPick_mem (boxOf_nonempty st a)
    | some w =>
      cases hm : numOf w with
      | none => simpa [hm] using itvPick_mem (boxOf_nonempty st a)
      | some m =>
        simp only [Option.bind, hm]
        unfold boxOf
        dsimp only
        split
        · exact Itv.mem_top m
        · exact itv_mem_of_conc (conc_pathAV hcov a h) hm

/-- Meeting with the relational interval keeps the evaluated value admitted. -/
theorem relMeet_conc {cx : Ctx} {fs : Facts} {st : AState} {n : Nat} {e : Expr} {s s' : St} {w : Val} {r : AVal}
    (hf : FHolds cx.prog fs s.env) (hcov : Covers st s.env)
    (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok w, s')) (hc : Conc r w) :
    Conc (relMeet cx.prog fs st e r) w := by
  cases r <;> simp only [relMeet] <;> try exact hc
  rename_i i
  split
  · rename_i hb
    have hrel : ∀ m, numOf w = some m → (relItv cx.prog fs (boxOf st) e).mem m := by
      intro m hm
      cases hl : linOf cx.prog e with
      | none => simp [relItv, hl]; exact Itv.mem_top m
      | some l =>
        obtain ⟨ρ, hρ, hbx⟩ := exists_agree (pg := cx.prog) hcov
        exact relItv_eval (hf ρ hρ) hbx hl h hm hρ
    cases hc with
    | int hm => exact .int (Itv.meet_mem hm (hrel _ rfl))
    | dec p hm => exact .dec p (Itv.meet_mem hm (hrel _ rfl))
    | flt _ _ h1 h2 => simp [h1, h2] at hb
  · exact hc

theorem fholds_append {pg : Program} {fs gs : Facts} {env : List (String × Binding)} (h1 : FHolds pg fs env)
    (h2 : FHolds pg gs env) : FHolds pg (fs ++ gs) env :=
  fun ρ hρ => holds_append (h1 ρ hρ) (h2 ρ hρ)

/-- A fact that holds of a frame if every atom is known to hold a number. -/
def FactOK (pg : Program) (st : AState) (env : List (String × Binding)) (f : Lin) : Prop :=
  guarded st f = true → ∀ ρ, PathAgree pg ρ env → f.eval ρ ≤ 0

theorem fholds_of_factOK {pg : Program} {st : AState} {env : List (String × Binding)} {fs : Facts}
    (h : ∀ f ∈ fs, FactOK pg st env f) : FHolds pg (fs.filter (guarded st)) env := by
  intro ρ hρ f hf
  obtain ⟨hm, hg⟩ := List.mem_filter.mp hf
  exact h f hm hg ρ hρ

theorem numAtoms_of_guarded {st : AState} {env : List (String × Binding)} (hcov : Covers st env) {l : Lin}
    (h : ∀ p ∈ l.ts, (isCallA p.1 || numA st p.1) = true) : NumAtoms env l := by
  intro p hp hc
  have hn : numA st p.1 = true := by simpa [hc] using h p hp
  unfold numA at hn
  unfold NumAtom
  split
  · rename_i a1 a2 hd
    rw [hd] at hn
    simp only [Bool.and_eq_true] at hn
    exact ⟨fun w hw => num_of_numAV hn.1 (conc_pathAV hcov a1 hw),
      fun w hw => num_of_numAV hn.2 (conc_pathAV hcov a2 hw)⟩
  · rename_i hd
    rw [hd] at hn
    exact fun w hw => num_of_numAV hn (conc_pathAV hcov p.1 hw)

/-- A linear expression over atoms known to hold numbers evaluates to a number, the value of
its form under every valuation agreeing with the frame. -/
theorem lin_val {cx : Ctx} {st : AState} {k : Nat} {e : Expr} {l : Lin} {s s' : St} {v : Val}
    (hcov : Covers st s.env) (hl : linOf cx.prog e = some l) (h : (ExceptT.run (evalExpr cx k e)).run s = (.ok v, s'))
    (hg : ∀ p ∈ l.ts, (isCallA p.1 || numA st p.1) = true) :
    s'.env = s.env ∧ ∃ x, numOf v = some x ∧ ∀ ρ, PathAgree cx.prog ρ s.env → l.eval ρ = x := by
  obtain ⟨ρ0, hρ0, _⟩ := exists_agree (pg := cx.prog) hcov
  obtain ⟨e1, _, na⟩ := lin_eval ρ0 k e l s s' v hl h hρ0
  obtain ⟨x, hx⟩ := na (numAtoms_of_guarded hcov hg)
  refine ⟨e1, x, hx, fun ρ hρ => ?_⟩
  have e2 := linOf_sound cx.prog ρ e l hl
  rw [(lin_eval ρ k e l s s' v hl h hρ).2.1 x hx] at e2
  simpa using e2.symm

theorem guarded_parts {st : AState} {la lb : Lin} {k : Int} (hg : guarded st ((la.sub lb).add (.const k)) = true) :
    (∀ p ∈ la.ts, (isCallA p.1 || numA st p.1) = true) ∧
      (∀ p ∈ lb.ts, (isCallA p.1 || numA st p.1) = true) := by
  simp only [guarded, List.all_eq_true] at hg
  exact ⟨fun p hp => hg p (List.mem_append_left _ (List.mem_append_left _ hp)),
    fun p hp => hg (p.1, -1 * p.2) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))⟩

/-- `l` then `r` evaluated: the facts `diffFact l r k` are sound when the numbers satisfy
`x - y ≤ k`. -/
theorem diffFact_fwd {cx : Ctx} {st : AState} {s s1 s2 : St} {k1 k2 : Nat} {l r : Expr} {va vb : Val} {k : Int}
    (hcov : Covers st s.env)
    (hl : (ExceptT.run (evalExpr cx k1 l)).run s = (.ok va, s1))
    (hr : (ExceptT.run (evalExpr cx k2 r)).run s1 = (.ok vb, s2))
    (hrel : ∀ x y, numOf va = some x → numOf vb = some y → x - y ≤ k) :
    ∀ f ∈ diffFact cx.prog l r k, FactOK cx.prog st s.env f := by
  intro f hf hg ρ hρ
  unfold diffFact at hf
  cases ha : linOf cx.prog l <;> cases hb : linOf cx.prog r <;> simp [ha, hb] at hf
  rename_i la lb
  subst hf
  obtain ⟨g1, g2⟩ := guarded_parts hg
  obtain ⟨e1, x, hx, ex⟩ := lin_val hcov ha hl g1
  obtain ⟨_, y, hy, ey⟩ := lin_val (by rw [e1]; exact hcov) hb hr g2
  have := hrel _ _ hx hy
  simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const, ex ρ hρ, ey ρ (by rw [e1]; exact hρ)]; omega

/-- `l` then `r` evaluated: the facts `diffFact r l k` are sound when the numbers satisfy
`y - x ≤ k`. -/
theorem diffFact_swap {cx : Ctx} {st : AState} {s s1 s2 : St} {k1 k2 : Nat} {l r : Expr} {va vb : Val} {k : Int}
    (hcov : Covers st s.env)
    (hl : (ExceptT.run (evalExpr cx k1 l)).run s = (.ok va, s1))
    (hr : (ExceptT.run (evalExpr cx k2 r)).run s1 = (.ok vb, s2))
    (hrel : ∀ x y, numOf va = some x → numOf vb = some y → y - x ≤ k) :
    ∀ f ∈ diffFact cx.prog r l k, FactOK cx.prog st s.env f := by
  intro f hf hg ρ hρ
  unfold diffFact at hf
  cases ha : linOf cx.prog l <;> cases hb : linOf cx.prog r <;> simp [ha, hb] at hf
  rename_i la lb
  subst hf
  obtain ⟨g2, g1⟩ := guarded_parts hg
  obtain ⟨e1, x, hx, ex⟩ := lin_val hcov ha hl g1
  obtain ⟨_, y, hy, ey⟩ := lin_val (by rw [e1]; exact hcov) hb hr g2
  have := hrel _ _ hx hy
  simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const, ex ρ hρ, ey ρ (by rw [e1]; exact hρ)]; omega

theorem evalPrim_order {op : Prim} (hop : op = .le ∨ op = .lt) {va vb : Val} {s s' : St} {b : Bool}
    (h : (ExceptT.run (evalPrim op [va, vb])).run s = (.ok (.bool b), s')) :
    ∃ o, cmpVal va vb = some o ∧ (op = .le → b = (o != .gt)) ∧ (op = .lt → b = (o == .lt)) := by
  rcases hop with rfl | rfl <;> simp only [evalPrim, orderResult] at h <;> split at h <;> cases h
  · exact ⟨_, by assumption, fun _ => rfl, fun e => absurd e (by decide)⟩
  · exact ⟨_, by assumption, ⟨fun e => absurd e (by decide), fun _ => rfl⟩⟩
theorem evalPrim_not {va : Val} {s s' : St} {b : Bool}
    (h : (ExceptT.run (evalPrim .not [va])).run s = (.ok (.bool b), s')) : va = .bool !b := by
  cases va <;> simp only [evalPrim] at h <;> cases h
  simp

/-- The order of two naturals is that of their integers. -/
theorem compare_natCast (a c : Nat) : compare (a : Int) (c : Int) = compare a c := by
  by_cases h1 : a < c
  · have : (a : Int) < c := by omega
    simp [compare, compareOfLessAndEq, h1, this]
  · by_cases h2 : a = c
    · subst h2; simp [compare, compareOfLessAndEq]
    · have : ¬ (a : Int) < c := by omega
      have h3 : ¬ (a : Int) = c := by omega
      simp [compare, compareOfLessAndEq, h1, h2, this, h3]

theorem cmp_num {va vb : Val} {x y : Int} {o : Ordering} (hx : numOf va = some x) (hy : numOf vb = some y)
    (h : cmpVal va vb = some o) : o = compare x y := by
  cases va <;> cases vb <;> simp [numOf] at hx hy <;> simp [cmpVal] at h <;> subst hx hy <;>
    simp_all [compare_natCast]

theorem eval_cmp {cx : Ctx} {op : Prim} (hop : op = .le ∨ op = .lt) {n : Nat} {l r : Expr} {s s' : St} {b : Bool}
    (h : (ExceptT.run (evalExpr cx n (.prim op [l, r]))).run s = (.ok (.bool b), s')) :
    ∃ k1 k2 va vb s1 s2 o, (ExceptT.run (evalExpr cx k1 l)).run s = (.ok va, s1) ∧
      (ExceptT.run (evalExpr cx k2 r)).run s1 = (.ok vb, s2) ∧ cmpVal va vb = some o ∧
      (op = .le → b = (o != .gt)) ∧ (op = .lt → b = (o == .lt)) := by
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  rw [evalExpr_prim (by rcases hop with rfl | rfl <;> decide) (by rcases hop with rfl | rfl <;> decide)] at h
  obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
  obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
  obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
  obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
  obtain ⟨o, ho, h3, h4⟩ := evalPrim_order hop h2
  exact ⟨_, _, va, vb, _, _, o, hA, hB, ho, h3, h4⟩

/-- `l == r` evaluated to `b`: both operands evaluated, of one kind, and `b` is their equality. -/
theorem eval_eq {cx : Ctx} {n : Nat} {l r : Expr} {s s' : St} {b : Bool}
    (h : (ExceptT.run (evalExpr cx n (.prim .eq [l, r]))).run s = (.ok (.bool b), s')) :
    ∃ k1 k2 va vb s1 s2, (ExceptT.run (evalExpr cx k1 l)).run s = (.ok va, s1) ∧
      (ExceptT.run (evalExpr cx k2 r)).run s1 = (.ok vb, s2) ∧ b = (va == vb) ∧
      numKindsDiffer va vb = false := by
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  rw [evalExpr_prim (by decide) (by decide)] at h
  obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
  obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
  obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
  obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
  simp only [evalPrim] at h2
  split at h2
  · cases h2
  · rename_i hk
    cases h2
    exact ⟨_, _, va, vb, _, _, hA, hB, rfl, by simpa using hk⟩

/-- `l == r` evaluated to `TRUE`: both operands evaluated, to the same value. -/
theorem eval_eqT {cx : Ctx} {n : Nat} {l r : Expr} {s s' : St}
    (h : (ExceptT.run (evalExpr cx n (.prim .eq [l, r]))).run s = (.ok (.bool true), s')) :
    ∃ k1 k2 va s1 s2, (ExceptT.run (evalExpr cx k1 l)).run s = (.ok va, s1) ∧
      (ExceptT.run (evalExpr cx k2 r)).run s1 = (.ok va, s2) := by
  obtain ⟨k1, k2, va, vb, s1, s2, hA, hB, hb, _⟩ := eval_eq h
  have e : va = vb := beq_iff_eq.mp hb.symm
  subst e
  exact ⟨k1, k2, va, s1, s2, hA, hB⟩

/-- `l == r` evaluated to `FALSE`: both operands evaluated, of one kind, to different values. -/
theorem eval_eqF {cx : Ctx} {n : Nat} {l r : Expr} {s s' : St}
    (h : (ExceptT.run (evalExpr cx n (.prim .eq [l, r]))).run s = (.ok (.bool false), s')) :
    ∃ k1 k2 va vb s1 s2, (ExceptT.run (evalExpr cx k1 l)).run s = (.ok va, s1) ∧
      (ExceptT.run (evalExpr cx k2 r)).run s1 = (.ok vb, s2) ∧ va ≠ vb ∧ numKindsDiffer va vb = false := by
  obtain ⟨k1, k2, va, vb, s1, s2, hA, hB, hb, hk⟩ := eval_eq h
  exact ⟨k1, k2, va, vb, s1, s2, hA, hB, fun e => by subst e; simp at hb, hk⟩

/-- Different numbers of one kind (integers, or decimals of one scale) read different numbers. -/
theorem num_ne {va vb : Val} {x y : Int} (hx : numOf va = some x) (hy : numOf vb = some y)
    (hne : va ≠ vb) (hk : numKindsDiffer va vb = false) : x ≠ y := by
  intro e
  subst e
  cases va <;> cases vb <;> simp [numOf] at hx hy <;> simp [numKindsDiffer] at hk <;> subst_vars <;> simp_all <;>
    omega

theorem env_of_eval {cx : Ctx} {n : Nat} {e : Expr} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s')) : s'.env = s.env := by
  have := (eval_env cx n).1 e s; rw [h] at this; exact this

theorem eval_not {cx : Ctx} {n : Nat} {p : Expr} {s s' : St} {b : Bool}
    (h : (ExceptT.run (evalExpr cx n (.prim .not [p]))).run s = (.ok (.bool b), s')) :
    ∃ k s1, (ExceptT.run (evalExpr cx k p)).run s = (.ok (.bool !b), s1) := by
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  rw [evalExpr_prim (by decide) (by decide)] at h
  obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
  obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
  obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR
  rw [evalPrim_not h2] at hA
  exact ⟨_, _, hA⟩

theorem eval_andor {cx : Ctx} {op : Prim} {n : Nat} {p q : Expr} {s s' : St} {b : Bool}
    (hop : (op = .and ∧ b = true) ∨ (op = .or ∧ b = false))
    (h : (ExceptT.run (evalExpr cx n (.prim op [p, q]))).run s = (.ok (.bool b), s')) :
    ∃ k s1, (ExceptT.run (evalExpr cx k p)).run s = (.ok (.bool b), s1) ∧
      ∃ s2, (ExceptT.run (evalExpr cx k q)).run s1 = (.ok (.bool b), s2) := by
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : evalExpr cx (n + 1) (.prim .and [p, q]) = (do
        match ← evalExpr cx n p with
        | .bool false => pure (.bool false)
        | .bool true => evalExpr cx n q
        | _ => stuck "`and` on a non-Boolean") := by rw [evalExpr]; rfl
    rw [e] at h
    obtain ⟨vp, s1, h1, h2⟩ := bind_ok h
    refine ⟨n, s1, ?_⟩
    cases vp
    all_goals try (cases h2; done)
    rename_i bv
    cases bv
    · cases h2
    · exact ⟨h1, _, h2⟩
  · have e : evalExpr cx (n + 1) (.prim .or [p, q]) = (do
        match ← evalExpr cx n p with
        | .bool true => pure (.bool true)
        | .bool false => evalExpr cx n q
        | _ => stuck "`or` on a non-Boolean") := by rw [evalExpr]; rfl
    rw [e] at h
    obtain ⟨vp, s1, h1, h2⟩ := bind_ok h
    refine ⟨n, s1, ?_⟩
    cases vp
    all_goals try (cases h2; done)
    rename_i bv
    cases bv
    · exact ⟨h1, _, h2⟩
    · cases h2

/-- A call on keyed arguments (`argV`, `argPure`) that evaluates returns its value from `callFn` on the
frame's values of the arguments. -/
theorem eval_call_argV {cx : Ctx} {n : Nat} {f : String} {args : List Expr} {ys : List String}
    {s s' : St} {v : Val} (hall : args.all (argPure cx.prog) = true) (hys : args.mapM argV = some ys)
    (h : (ExceptT.run (evalExpr cx n (.call f args))).run s = (.ok v, s')) :
    ∃ fn k vs t fin, cx.prog.fns.find? (·.name == f) = some fn ∧ argVals cx.prog s.env ys = some vs ∧
      (ExceptT.run (callFn cx k fn vs)).run t = (.ok (some v, fin), s') := by
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  rw [evalExpr] at h
  obtain ⟨fn, s2, hf, hq1⟩ := bind_ok h
  unfold findFn at hf
  cases hfind : cx.prog.fns.find? (·.name == f) with
  | none => rw [hfind] at hf; cases hf
  | some fn' =>
  rw [hfind] at hf
  cases hf
  split at hq1
  · obtain ⟨_, _, h0, _⟩ := bind_ok hq1; cases h0
  obtain ⟨vs, s3, hargs, hq2⟩ := bind_ok hq1
  obtain ⟨_, hav⟩ := evalArgs_argV n args ys _ s3 vs hall hys hargs
  obtain ⟨rp, s4, hcall, hq3⟩ := bind_ok hq2
  obtain ⟨r, fin⟩ := rp
  simp only at hq3
  split at hq3
  · cases hq3
    exact ⟨_, n, vs, _, fin, rfl, hav, hcall⟩
  · cases hq3

/-- A condition evaluated to `b` gives facts that hold, where their atoms are known numbers. -/
theorem condF_ok {cx : Ctx} {st : AState} (c : Expr) (b : Bool) :
    ∀ (n : Nat) (s s' : St), Covers st s.env →
      (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool b), s') →
        ∀ f ∈ condF cx.prog c b, FactOK cx.prog st s.env f := by
  fun_induction condF cx.prog c b with
  | case1 l r =>
      intro n s s' hcov h
      obtain ⟨_, _, va, vb, s1, s2, o, hA, hB, ho, h3, _⟩ := eval_cmp (.inl rfl) h
      refine diffFact_fwd hcov hA hB (fun x y hx hy => ?_)
      have e := cmp_num hx hy ho; subst e
      have := h3 rfl
      revert this
      cases hc : compare x y
      · have := Int.compare_eq_lt.mp hc; intro h; first | omega | simp at h
      · have := Int.compare_eq_eq.mp hc; intro h; first | omega | simp at h
      · have := Int.compare_eq_gt.mp hc; intro h; first | omega | simp at h
  | case2 l r =>
      intro n s s' hcov h
      obtain ⟨_, _, va, vb, s1, s2, o, hA, hB, ho, h3, _⟩ := eval_cmp (.inl rfl) h
      refine diffFact_swap hcov hA hB (fun x y hx hy => ?_)
      have e := cmp_num hx hy ho; subst e
      have := h3 rfl
      revert this
      cases hc : compare x y
      · have := Int.compare_eq_lt.mp hc; intro h; first | omega | simp at h
      · have := Int.compare_eq_eq.mp hc; intro h; first | omega | simp at h
      · have := Int.compare_eq_gt.mp hc; intro h; first | omega | simp at h
  | case3 l r =>
      intro n s s' hcov h
      obtain ⟨_, _, va, vb, s1, s2, o, hA, hB, ho, _, h4⟩ := eval_cmp (.inr rfl) h
      refine diffFact_fwd hcov hA hB (fun x y hx hy => ?_)
      have e := cmp_num hx hy ho; subst e
      have := h4 rfl
      revert this
      cases hc : compare x y
      · have := Int.compare_eq_lt.mp hc; intro h; first | omega | simp at h
      · have := Int.compare_eq_eq.mp hc; intro h; first | omega | simp at h
      · have := Int.compare_eq_gt.mp hc; intro h; first | omega | simp at h
  | case4 l r =>
      intro n s s' hcov h
      obtain ⟨_, _, va, vb, s1, s2, o, hA, hB, ho, _, h4⟩ := eval_cmp (.inr rfl) h
      refine diffFact_swap hcov hA hB (fun x y hx hy => ?_)
      have e := cmp_num hx hy ho; subst e
      have := h4 rfl
      revert this
      cases hc : compare x y
      · have := Int.compare_eq_lt.mp hc; intro h; first | omega | simp at h
      · have := Int.compare_eq_eq.mp hc; intro h; first | omega | simp at h
      · have := Int.compare_eq_gt.mp hc; intro h; first | omega | simp at h
  | case5 p q ihp ihq =>
      intro n s s' hcov h f hf
      obtain ⟨k, s1, h1, s2, h2⟩ := eval_andor (.inl ⟨rfl, rfl⟩) h
      rcases List.mem_append.mp hf with hf | hf
      · exact ihp k s s1 hcov h1 f hf
      · have e := env_of_eval h1
        have := ihq k s1 s2 (e ▸ hcov) h2 f hf
        rwa [e] at this
  | case6 p q ihp ihq =>
      intro n s s' hcov h f hf
      obtain ⟨k, s1, h1, s2, h2⟩ := eval_andor (.inr ⟨rfl, rfl⟩) h
      rcases List.mem_append.mp hf with hf | hf
      · exact ihp k s s1 hcov h1 f hf
      · have e := env_of_eval h1
        have := ihq k s1 s2 (e ▸ hcov) h2 f hf
        rwa [e] at this
  | case7 p b ih =>
      intro n s s' hcov h f hf
      obtain ⟨k, s1, h1⟩ := eval_not h
      exact ih k s s1 hcov h1 f hf
  | case8 l r =>
      intro n s s' hcov h f hf
      obtain ⟨_, _, va, s1, s2, hA, hB⟩ := eval_eqT h
      rcases List.mem_append.mp hf with hf | hf
      · exact diffFact_fwd hcov hA hB (fun x y hx hy => by rw [hx] at hy; cases hy; omega) f hf
      · exact diffFact_swap hcov hA hB (fun x y hx hy => by rw [hx] at hy; cases hy; omega) f hf
  | case9 g args b a hca =>
      intro n s s' _ h f hf _ ρ hρ
      unfold callAtomB at hca
      split at hca
      · rename_i hpb
        simp only [Bool.and_eq_true] at hpb
        cases hys : args.mapM argV with
        | none => simp [hys] at hca
        | some ys =>
        simp only [hys, Option.map_some, Option.some.injEq] at hca
        subst hca
        obtain ⟨fn, k, vs, t, fin, hfind, hav, hcall⟩ := eval_call_argV hpb.2 hys h
        have hv := hρ.2.1 g ys vs (if b then 1 else 0) hpb.1.1 hav
          ⟨cx, fn, k, t, fin, s', .bool b, rfl, hfind, hcall, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;>
          (simp [Lin.eval, Lin.sub, Lin.add, Lin.scale, Lin.atom, Lin.const, sumT, hv]; cases b <;> simp)
      · cases hca
  | case10 => intro _ _ _ _ _ f hf; simp at hf
  | case11 => intro _ _ _ _ _ f hf; simp at hf

/-- The guarded facts of a condition evaluated to `b` hold of the frame. -/
theorem condFacts_sound {cx : Ctx} {st : AState} {c : Expr} {b : Bool} {n : Nat} {s s' : St}
    (hcov : Covers st s.env) (h : (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool b), s')) :
    FHolds cx.prog (condFacts cx.prog st c b) s.env :=
  fholds_of_factOK (condF_ok c b n s s' hcov h)

/-! ### The power relations (finding #996)

Where `2 ** (e - 1)` evaluated, `e` (an atom read from no key) holds an integer `m ≥ 1`, so the
power atoms of `e` read `2 ^ m` and `2 ^ (m - 1)`: the first is twice the second (`powRels`). -/

/-- `atomOf` of `2 ** e` for an `e` that is no `p - 1`: the power step of `e`'s atom. -/
theorem atomOf_ipow2 {e : Expr} (hne : ∀ e', e = .prim .sub [e', .val (.int 1)] → False) :
    atomOf (.prim .ipow [.val (.int 2), e]) =
      (atomOf e).bind fun a => if isKey a.1 then none else some (a.1, a.2 ++ [powF]) := by
  conv => lhs; unfold atomOf
  split
  all_goals (try (rename_i heq; cases heq; done))
  · rename_i heq; cases heq; exact absurd rfl (hne _)
  · rename_i heq; cases heq; rfl
  · rename_i hg; exact absurd rfl (hg e)

/-- An evaluated integer expression evaluated each power `2 ** (e - 1)` of `powHalfL`: an atom
`e` read from no key holds an integer of at least 1. -/
theorem powHalfL_eval {cx : Ctx} : ∀ (n : Nat) (t : Expr) (s s' : St) (v : Val),
    (ExceptT.run (evalExpr cx n t)).run s = (.ok v, s') →
    ∀ e ∈ powHalfL t, ∀ a, atomOf e = some a → isKey a.1 = false →
      ∃ m : Int, 1 ≤ m ∧ pathVal s.env e = some (.int m) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro t s s' v h e he a ha hk
  cases n with
  | zero => simp [evalExpr] at h; cases h
  | succ n =>
  unfold powHalfL at he
  split at he
  · -- `2 ** (e - 1)` itself: its path reads `2 ^ (m - 1)`
    simp only [List.mem_singleton] at he
    subst he
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, rfl, v2, vs1, s2, hA2, hR, rfl⟩ := evalArgs_cons_ok h1
    obtain ⟨j, rfl, vd, vs2, s3, hD, hR2, rfl⟩ := evalArgs_cons_ok hR
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
    obtain ⟨rfl, rfl, _⟩ := evalExpr_val hA2
    cases j with
    | zero => simp [evalExpr] at hD; cases hD
    | succ j =>
    rw [evalExpr_prim (by decide) (by decide)] at hD
    obtain ⟨ws, s4, h3, h4⟩ := bind_ok hD
    obtain ⟨i, rfl, va, ws1, s5, hA, hR3, rfl⟩ := evalArgs_cons_ok h3
    obtain ⟨i2, rfl, w1, ws2, s6, hA1, hR4, rfl⟩ := evalArgs_cons_ok hR3
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR4
    cases i2 with
    | zero => simp [evalExpr] at hA1; cases hA1
    | succ i2 =>
    obtain ⟨rfl, rfl, _⟩ := evalExpr_val hA1
    obtain ⟨hs, hp⟩ := path_eval _ e a _ _ va ha hA
    cases va <;> simp [evalPrim, stuck] at h4 <;> (try cases h4)
    all_goals first | (cases vd <;> simp [evalPrim, stuck] at h4) | skip
    rename_i m
    simp only [evalPrim] at h2
    split at h2
    · rename_i hm
      refine ⟨m, by omega, ?_⟩
      first | exact hp | (rw [hs] at hp; exact hp) | (rw [← hs] at hp; exact hp) | (subst hs; exact hp)
    · cases h2
  all_goals first
    | (simp at he; done)
    | skip
  all_goals
    rw [evalExpr_prim (by decide) (by decide)] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
  all_goals first
    | (rename_i x y
       obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
       obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
       rcases List.mem_append.mp he with he | he
       · exact ih _ (by omega) x s s2 va hA e he a ha hk
       · have := ih _ (by omega) y s2 s3 vb hB e he a ha hk
         rwa [env_of_eval hA] at this)
    | (rename_i x
       obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
       exact ih _ (by omega) x s s2 va hA e he a ha hk)

/-- A condition evaluated to `b` evaluated each power `2 ** (e - 1)` of `powHalfC c b`. -/
theorem powHalfC_eval {cx : Ctx} (c : Expr) (b : Bool) {n : Nat} {s s' : St}
    (h : (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool b), s')) :
    ∀ e ∈ powHalfC c b, ∀ a, atomOf e = some a → isKey a.1 = false →
      ∃ m : Int, 1 ≤ m ∧ pathVal s.env e = some (.int m) := by
  intro e he a ha hk
  unfold powHalfC at he
  split at he
  all_goals first
    | (simp at he; done)
    | skip
  -- a comparison: both operands evaluated
  all_goals first
    | (rename_i l r
       cases n with
       | zero => simp [evalExpr] at h; cases h
       | succ n =>
       rw [evalExpr_prim (by decide) (by decide)] at h
       obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
       obtain ⟨k, rfl, va, vs1, s2, hA, hR, rfl⟩ := evalArgs_cons_ok h1
       obtain ⟨j, rfl, vb, vs2, s3, hB, hR2, rfl⟩ := evalArgs_cons_ok hR
       rcases List.mem_append.mp he with he | he
       · exact powHalfL_eval _ l s s2 va hA e he a ha hk
       · have := powHalfL_eval _ r s2 s3 vb hB e he a ha hk
         rwa [env_of_eval hA] at this)
    | skip
  · -- `and` taken true
    rename_i p q
    obtain ⟨k, s1, hp, s2, hq⟩ := eval_andor (.inl ⟨rfl, rfl⟩) h
    rcases List.mem_append.mp he with he | he
    · exact powHalfC_eval p true hp e he a ha hk
    · have := powHalfC_eval q true hq e he a ha hk
      rwa [env_of_eval hp] at this
  · -- `or` taken false
    rename_i p q
    obtain ⟨k, s1, hp, s2, hq⟩ := eval_andor (.inr ⟨rfl, rfl⟩) h
    rcases List.mem_append.mp he with he | he
    · exact powHalfC_eval p false hp e he a ha hk
    · have := powHalfC_eval q false hq e he a ha hk
      rwa [env_of_eval hp] at this
  · rename_i p
    obtain ⟨k, s1, hp⟩ := eval_not h
    exact powHalfC_eval p _ hp e he a ha hk
termination_by sizeOf c

/-- The power relations of a condition evaluated to `b` hold of the frame (finding #996). -/
theorem powRels_holds {cx : Ctx} {c : Expr} {b : Bool} {n : Nat} {s s' : St}
    (h : (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool b), s')) :
    FHolds cx.prog (powRels c b) s.env := by
  intro ρ hρ f hf
  obtain ⟨e, he, hf⟩ := List.mem_flatMap.mp hf
  unfold powRel at hf
  cases ha : atomOf e with
  | none => simp [ha] at hf
  | some a =>
  by_cases hk : isKey a.1 = true
  · simp [ha, hk] at hf
  have hk' : isKey a.1 = false := by simpa using hk
  simp only [ha, hk', Bool.false_eq_true, if_false] at hf
  obtain ⟨m, hm, hpe⟩ := powHalfC_eval c b h e he a ha hk'
  have hne : ∀ e', e = .prim .sub [e', .val (.int 1)] → False := fun e' h' => by
    subst h'; simp [atomOf] at ha
  have hP : ρ (a.1, a.2 ++ [powF]) = 2 ^ m.toNat := by
    refine hρ.1 (.prim .ipow [.val (.int 2), e]) _ (.int (2 ^ m.toNat)) _ ?_ ?_ rfl
    · rw [atomOf_ipow2 hne]; simp [ha, hk']
    · rw [pathVal_ipow2 _ hne, hpe]; simp [stepV, powF]; omega
  have hQ : ρ (a.1, a.2 ++ [powFm]) = 2 ^ (m - 1).toNat := by
    refine hρ.1 (.prim .ipow [.val (.int 2), .prim .sub [e, .val (.int 1)]]) _ (.int (2 ^ (m - 1).toNat)) _
      (by simp [atomOf, ha, hk']) ?_ rfl
    simp only [pathVal, hpe, stepV, powF, powFm]; simp; omega
  have h2 : (2 : Int) ^ m.toNat = 2 * 2 ^ (m - 1).toNat := by
    have : m.toNat = (m - 1).toNat + 1 := by omega
    rw [this, Int.pow_succ, Int.mul_comm]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;>
    simp only [Lin.eval_scale, Lin.eval_sub, Lin.eval_atom, hP, hQ, h2] <;> omega

/-- A valuation built for an earlier frame, with its call atoms read off it, reads every atom
that does not mention `x` as one agreeing with a later frame that differs only at `x`. -/
theorem withCalls_unm {pg : Program} {env env' : List (String × Binding)} {ρin ρ' : Atom → Int} {x : String}
    (hρ' : CallAgree pg ρ' env') (hm' : MulAgree ρ') (hl : ∀ y, y ≠ x → env'.lookup y = env.lookup y)
    (hin : ∀ a : Atom, a.1 ≠ x → ρin a = ρ' a) :
    ∀ a, mentionsA x a = false → ρ' a = withCalls pg env ρin a := by
  intro a ha
  have h1 := mentionsA_fst ha
  by_cases hc : isCallA a = true
  · exact (withCalls_call hρ' hc (argVals_congr (fun y hy => hl (argBase y) (mentionsA_args ha hc hy)))
      (hin a h1)).symm
  · cases hd : mulDec a with
    | none =>
      rw [show withCalls pg env ρin a = ρin a by simp [withCalls, hc, hd]]
      exact (hin a h1).symm
    | some pr =>
      obtain ⟨a1, a2⟩ := pr
      obtain ⟨-, -, -, -, -, e1, e2⟩ := mulDec_some hd
      have hx : a2.1 ≠ x := by
        intro e
        have hmu : isMulA a = true := by simp [isMulA, hd]
        simp [mentionsA, hmu, ← e, e2] at ha
      rw [show withCalls pg env ρin a = ρin a1 * ρin a2 by simp [withCalls, hc, hd],
        hin a1 (e1 ▸ h1), hin a2 hx]
      exact hm' a a1 a2 hd

/-- The facts that do not mention `x` hold after a change to `x` alone (a declaration of a
fresh `x`, an assignment to `x`): a frame whose other bindings are those of one where the
facts held. -/
theorem fholds_kill {pg : Program} {st : AState} {fs : Facts} {x : String} {env env' : List (String × Binding)}
    (hcov : Covers st env) (hl : ∀ y, y ≠ x → env'.lookup y = env.lookup y) (hf : FHolds pg fs env) :
    FHolds pg (kill x fs) env' := by
  obtain ⟨ρ0, h0, _⟩ := exists_agree (pg := pg) hcov
  intro ρ' hρ' f hfm
  simp only [kill, List.mem_filter, Bool.not_eq_true'] at hfm
  let ρin : Atom → Int := fun a => if a.1 = x then ρ0 a else ρ' a
  have hv : VarAgree ρin env := by
    intro p a w m hp hw hm
    by_cases hx : a.1 = x
    · simp only [ρin, hx, if_true]; exact h0.1 p a w m hp hw hm
    · simp only [ρin, hx, if_false]
      rw [pathVal_atom env p a hp] at hw
      have he : pathValA env' a = pathValA env a := by simp [pathValA, hl a.1 hx]
      exact hρ'.1 p a w m hp (by rw [pathVal_atom env' p a hp, he]; exact hw) hm
  have h1 := hf _ (withCalls_agree (pg := pg) hv) f hfm.1
  have he := eval_unmentioned (ρ := withCalls pg env ρin) (ρ' := ρ') (x := x)
    (withCalls_unm hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρin]; exact if_neg ha)) hfm.2
  rw [he]; exact h1

theorem lookup_cons_ne {x y : String} {b : Binding} {env : List (String × Binding)} (h : y ≠ x) :
    ((x, b) :: env).lookup y = env.lookup y := by
  have hb : (y == x) = false := beq_false_of_ne h
  simp only [List.lookup_cons, hb]

/-- A kept atom of `x` is read off the frame like a plain path: `withCalls` leaves it alone. -/
theorem withCalls_keepPathA {pg : Program} {env : List (String × Binding)} {ρ : Atom → Int} {x : String}
    {U : List String} {a : Atom} (h : keepPathA x U a = true) : withCalls pg env ρ a = ρ a := by
  simp only [keepPathA, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨_, h2⟩, h3⟩ := h
  have hc : isCallA a = false := by
    cases ha : a.2 with
    | nil => rw [ha] at h2; simp at h2
    | cons g gs =>
        rw [ha] at h2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
        simp [isCallA, ha, h2.2]
  have hd : mulDec a = none := by
    unfold mulDec
    rw [splitMul_none _ (by simpa using h3)]
  simp [withCalls, hc, hd]

/-- Call arguments through retained projections read the same values in both frames. -/
theorem argVals_keepCallArgs {pg : Program} {x : String} {U ys : List String}
    {env env' : List (String × Binding)} (hl : ∀ y, y ≠ x → env'.lookup y = env.lookup y)
    (hU : ∀ g ∈ U, argFieldVal ((env'.lookup x).bind (·.val)) g =
      argFieldVal ((env.lookup x).bind (·.val)) g)
    (h : ∀ y ∈ ys, keepCallArg x U y = true) : argVals pg env ys = argVals pg env' ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hd : argDec pg env y = argDec pg env' y := by
      by_cases hx : argBase y = x
      · have hy := h y (List.mem_cons_self ..)
        simp only [keepCallArg, argDepends, hx, beq_self_eq_true, if_true] at hy
        cases hp : argPathDec y with
        | none => simp [hp] at hy
        | some path =>
          obtain ⟨z, fs⟩ := path
          have hz : z = x := by simpa [argBase, hp] using hx
          subst z
          cases fs with
          | nil => simp [hp] at hy
          | cons g gs =>
            have hg : g ∈ U := by simpa [hp, List.contains_iff_mem] using hy
            simp only [argDec, hp, List.foldl_cons]
            rw [hU g hg]
      · exact argDec_congr (hl _ hx)
    simp only [argVals, List.mapM_cons] at ih ⊢
    rw [hd, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- The facts that read `x` only through the fields `U` hold after a change to `x` that keeps those
fields (finding #1343): `x = T(from x, …)`. -/
theorem fholds_partKeep {pg : Program} {st : AState} {fs : Facts} {x : String} {U : List String}
    {env env' : List (String × Binding)} (hcov : Covers st env)
    (hl : ∀ y, y ≠ x → env'.lookup y = env.lookup y)
    (hU : ∀ g ∈ U, ∀ gs, pathValA env' (x, g :: gs) = pathValA env (x, g :: gs))
    (hUarg : ∀ g ∈ U, argFieldVal ((env'.lookup x).bind (·.val)) g =
      argFieldVal ((env.lookup x).bind (·.val)) g)
    (hf : FHolds pg fs env) : FHolds pg (partKeep x U fs) env' := by
  obtain ⟨ρ0, h0, _⟩ := exists_agree (pg := pg) hcov
  intro ρ' hρ' f hfm
  simp only [partKeep, List.mem_filter, Bool.and_eq_true] at hfm
  obtain ⟨hfm, -, hst⟩ := hfm
  let ρin : Atom → Int := fun a => if a.1 = x ∧ keepA x U a = false then ρ0 a else ρ' a
  have hv : VarAgree ρin env := by
    intro p a w m hp hw hm
    by_cases hc : a.1 = x ∧ keepA x U a = false
    · simp only [ρin, if_pos hc]; exact h0.1 p a w m hp hw hm
    · simp only [ρin, if_neg hc]
      rw [pathVal_atom env p a hp] at hw
      have he : pathValA env' a = pathValA env a := by
        by_cases hx : a.1 = x
        · have hk : keepA x U a = true := by
            cases hh : keepA x U a
            · exact absurd ⟨hx, hh⟩ hc
            · rfl
          have hk' := hk
          simp only [keepA, atomOf_not_call p a hp, Bool.false_eq_true, if_false, keepPathA, Bool.and_eq_true] at hk'
          obtain ⟨⟨_, h2⟩, _⟩ := hk'
          cases ha : a.2 with
          | nil => rw [ha] at h2; simp at h2
          | cons g gs =>
              rw [ha] at h2
              simp only [Bool.and_eq_true] at h2
              have := hU g (List.contains_iff_mem.mp h2.1) gs
              have hax : a = (x, g :: gs) := Prod.ext hx ha
              rw [hax]; exact this
        · simp [pathValA, hl a.1 hx]
      exact hρ'.1 p a w m hp (by rw [pathVal_atom env' p a hp, he]; exact hw) hm
  have h1 := hf _ (withCalls_agree (pg := pg) hv) f hfm
  have hsame : ∀ a, stableA x U a = true → ρ' a = withCalls pg env ρin a := by
    intro a ha
    by_cases hk : keepA x U a = true
    · have hin : ρin a = ρ' a := by simp [ρin, hk]
      by_cases hcall : isCallA a = true
      · have hargs := argVals_keepCallArgs (pg := pg) hl hUarg (ys := a.2.tail)
          (List.all_eq_true.mp (by simpa [keepA, hcall] using hk))
        exact (withCalls_call hρ'.2.1 hcall hargs hin).symm
      · have hpath : keepPathA x U a = true := by simpa [keepA, hcall] using hk
        rw [withCalls_keepPathA hpath, hin]
    · have hk' : keepA x U a = false := by simpa using hk
      have hm : mentionsA x a = false := by
        simp only [stableA, hk', Bool.or_false, Bool.not_eq_true'] at ha
        exact ha
      exact withCalls_unm hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρin]; exact if_neg (by simp [ha])) a hm
  have he : f.eval ρ' = f.eval (withCalls pg env ρin) := by
    simp only [Lin.eval]
    rw [sumT_congr f.ts (fun p hp => hsame p.1 (by simpa using List.all_eq_true.mp hst p hp))]
  rw [he]; exact h1

theorem relMeetC_conc {cx : Ctx} {fc : PCx} {fs : Facts} {st : AState} {n : Nat} {e : Expr} {s s' : St}
    {w : Val} {r : AVal} (hf : FHolds cx.prog fs s.env) (hcov : Covers st s.env)
    (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok w, s')) (hc : Conc r w) (hP : fc.prog = cx.prog) :
    Conc (relMeetC fc fs st e r) w := by
  unfold relMeetC
  split
  · rw [hP]; exact relMeet_conc hf hcov h hc
  · exact hc

/-- Binding a number to a type returns it unchanged (a range or decimal check). -/
theorem conform_num_in {t : Ty} {v0 v : Val} {s s' : St} {m : Int}
    (h : (ExceptT.run (conform t v0)).run s = (.ok v, s')) (hm : numOf v0 = some m) : v = v0 := by
  cases v0 <;> simp [numOf] at hm <;> cases t <;> unfold conform at h <;>
    (try split at h) <;> (try split at h) <;>
    simp_all [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run, raise, stuck,
      throw, throwThe, MonadExceptOf.throw]
  all_goals (first | (cases h; rfl) | (cases h))

theorem evalPrim_quot_lit {c : Int} {a v : Val} {s s' : St}
    (h : (ExceptT.run (evalPrim .quot [a, .int c])).run s = (.ok v, s')) :
    ∃ y, a = .int y ∧ v = .int (y / c) := by
  cases a <;> simp [evalPrim] at h <;> (try split at h) <;> (try cases h) <;> (try simp_all) <;> rfl


/-- After `x = quotient(y, c)` the quotient's bounds hold (finding #909). -/
theorem fholds_quot {cx : Ctx} {st : AState} {x : String} {e : Expr} {n : Nat}
    {s s1 : St} {v0 v : Val} {env' : List (String × Binding)} (hcov : Covers st s.env)
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hvv : ∀ m, numOf v0 = some m → v = v0) : FHolds cx.prog (quotFacts cx.prog x e) env' := by
  unfold quotFacts
  split
  · rename_i y c
    cases hly : linOf cx.prog y with
    | none => exact fholds_nil
    | some l =>
      simp only
      split
      · rename_i hg
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
        obtain ⟨hc, hmx⟩ := hg
        cases n with
        | zero => simp [evalExpr] at hrun; cases hrun
        | succ n =>
        rw [evalExpr_prim (by decide) (by decide)] at hrun
        obtain ⟨vs, s2, h1, h2⟩ := bind_ok hrun
        obtain ⟨k, rfl, vy, vs1, s3, hY, hR, rfl⟩ := evalArgs_cons_ok h1
        obtain ⟨j, rfl, vc, vs2, s4, hC, hR2, rfl⟩ := evalArgs_cons_ok hR
        obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hR2
        cases j with
        | zero => simp [evalExpr] at hC; cases hC
        | succ j =>
        obtain ⟨rfl, -, -⟩ := evalExpr_val hC
        obtain ⟨q, rfl, rfl⟩ := evalPrim_quot_lit h2
        obtain ⟨ρ0, h0, _⟩ := exists_agree (pg := cx.prog) hcov
        intro ρ' hρ'
        let ρin : Atom → Int := fun a => if a.1 = x then ρ0 a else ρ' a
        have hv : VarAgree ρin s.env := by
          intro p b w k hp hw hk
          by_cases hbx : b.1 = x
          · simp only [ρin, hbx, if_true]; exact h0.1 p b w k hp hw hk
          · simp only [ρin, hbx, if_false]
            rw [pathVal_atom s.env p b hp] at hw
            have he : pathValA env' b = pathValA s.env b := by simp [pathValA, hl b.1 hbx]
            exact hρ'.1 p b w k hp (by rw [pathVal_atom env' p b hp, he]; exact hw) hk
        have hρ : PathAgree cx.prog (withCalls cx.prog s.env ρin) s.env := withCalls_agree hv
        have hiv := (lin_eval _ _ y l s s3 (.int q) hly hY hρ).2.1 q rfl
        rw [linOf_sound _ _ y l hly] at hiv
        have hev : l.eval (withCalls cx.prog s.env ρin) = q := by simpa using hiv
        have hun : l.eval ρ' = l.eval (withCalls cx.prog s.env ρin) :=
          eval_unmentioned (x := x) (withCalls_unm hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρin]; exact if_neg ha)) hmx
        have hxv : ρ' (x, []) = q / c := hρ'.1 (.var x) (x, []) (.int (q / c)) (q / c) rfl
          (by rw [← hvv (q / c) rfl]; simpa [pathVal] using hx) rfl
        have hlo := Int.ediv_mul_le q (show c ≠ 0 by omega)
        have hhi := Int.lt_ediv_add_one_mul_self q hc
        rw [Int.add_mul, Int.one_mul] at hhi
        rw [Int.mul_comm] at hlo hhi
        intro f hfm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfm
        rcases hfm with rfl | rfl
        · rw [Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, hun, hev, hxv]
          generalize c * (q / c) = t at *
          omega
        · rw [Lin.eval_add, Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Lin.eval_const, hun, hev, hxv]
          generalize c * (q / c) = t at *
          omega
      · exact fholds_nil
  · exact fholds_nil

/-- After `x` is bound to the value of `e` (a declaration of a fresh `x`, an assignment to `x`),
the facts `eqFacts` adds and those `kill` keeps hold: the new frame's other bindings are the old
frame's, `x` holds the number `e` evaluated to. -/
theorem fholds_eq {cx : Ctx} {st : AState} {fs : Facts} {x : String} {e : Expr} {a : AVal} {n : Nat}
    {s s1 : St} {v0 v : Val} {env' : List (String × Binding)} (hcov : Covers st s.env)
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hca : Conc a v0) (hvv : ∀ m, numOf v0 = some m → v = v0)
    (hf : FHolds cx.prog fs s.env) : FHolds cx.prog (eqFacts cx.prog x e a ++ kill x fs) env' := by
  refine fholds_append ?_ (fholds_kill hcov hl hf)
  unfold eqFacts
  refine fholds_append (fholds_quot hcov hl hx hrun hvv) ?_
  unfold linEqFacts
  cases hle : linOf cx.prog e with
  | none => exact fholds_nil
  | some l =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      obtain ⟨hmx, hn⟩ := hg
      obtain ⟨m, hm⟩ := num_of_numAV hn hca
      obtain ⟨ρ0, h0, _⟩ := exists_agree (pg := cx.prog) hcov
      intro ρ' hρ'
      let ρin : Atom → Int := fun a => if a.1 = x then ρ0 a else ρ' a
      have hv : VarAgree ρin s.env := by
        intro p b w k hp hw hk
        by_cases hbx : b.1 = x
        · simp only [ρin, hbx, if_true]; exact h0.1 p b w k hp hw hk
        · simp only [ρin, hbx, if_false]
          rw [pathVal_atom s.env p b hp] at hw
          have he : pathValA env' b = pathValA s.env b := by simp [pathValA, hl b.1 hbx]
          exact hρ'.1 p b w k hp (by rw [pathVal_atom env' p b hp, he]; exact hw) hk
      have hρ : PathAgree cx.prog (withCalls cx.prog s.env ρin) s.env := withCalls_agree hv
      have hiv := (lin_eval _ n e l s s1 v0 hle hrun hρ).2.1 m hm
      rw [linOf_sound _ _ e l hle] at hiv
      have hev : l.eval (withCalls cx.prog s.env ρin) = m := by simpa using hiv
      have hun : l.eval ρ' = l.eval (withCalls cx.prog s.env ρin) :=
        eval_unmentioned (x := x) (withCalls_unm hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρin]; exact if_neg ha)) hmx
      have hxv : ρ' (x, []) = m := hρ'.1 (.var x) (x, []) v0 m rfl
        (by rw [← hvv m hm]; simpa [pathVal] using hx) hm
      have hd : ((Lin.atom (x, [])).sub l).eval ρ' = 0 := by
        rw [Lin.eval_sub, Lin.eval_atom, hun, hev, hxv]; omega
      intro f hfm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfm
      rcases hfm with rfl | rfl
      · omega
      · rw [Lin.eval_scale, hd]; decide
    · exact fholds_nil

/-- A sum with every `count(x)` atom read one lower: the sum less the coefficients of
`count(x)` (finding #756). -/
theorem sumT_grow {ρ ρ' : Atom → Int} {x : String} : ∀ ts : Terms,
    (∀ p ∈ ts, ρ p.1 = if p.1 = (x, [countF]) then ρ' p.1 - 1 else ρ' p.1) →
    sumT ρ ts = sumT ρ' ts - countCoef x ts
  | [], _ => by simp [sumT, countCoef]
  | (a, k) :: ts, h => by
      simp only [sumT, countCoef]
      rw [sumT_grow ts (fun p hp => h p (List.mem_cons_of_mem _ hp)), h (a, k) (List.mem_cons_self ..)]
      by_cases ha : a = (x, [countF])
      · simp only [ha, if_true]
        rw [Int.mul_sub, Int.mul_one]
        generalize k * ρ' (x, [countF]) = t
        omega
      · simp only [ha, if_false]
        generalize k * ρ' a = t
        omega

/-- After `x = append(x, w)` (the list `x` one element longer, every other binding as it was),
the facts `growFacts` keeps hold (finding #756). -/
theorem fholds_grow {pg : Program} {fs : Facts} {x : String} {env env' : List (String × Binding)} {vs vs' : List Val}
    (hl : ∀ y, y ≠ x → env'.lookup y = env.lookup y)
    (hv : (env.lookup x).bind (·.val) = some (.list vs))
    (hv' : (env'.lookup x).bind (·.val) = some (.list vs'))
    (hlen : vs'.length = vs.length + 1)
    (hf : FHolds pg fs env) : FHolds pg (growFacts x fs) env' := by
  intro ρ' hρ'
  let ρ : Atom → Int := fun a => if a.1 = x then (if a = (x, [countF]) then ρ' a - 1 else
      match (pathValA env a).bind numOf with
      | some m => m
      | none => 0) else ρ' a
  have hc' : ρ' (x, [countF]) = (vs'.length : Int) :=
    hρ'.1 (.prim .count [.var x]) (x, [countF]) (.int vs'.length) _ rfl
      (by simp only [pathVal]; rw [hv']; simp [stepV]) rfl
  have hρv : VarAgree ρ env := by
    intro p a w m hp hw hm
    rw [pathVal_atom env p a hp] at hw
    by_cases hx : a.1 = x
    · by_cases hc : a = (x, [countF])
      · subst hc
        simp only [pathValA, List.foldl_cons, List.foldl_nil] at hw
        rw [hv] at hw
        simp only [stepV, if_true, Option.some.injEq] at hw
        subst hw
        simp only [numOf, Option.some.injEq] at hm
        simp only [ρ, if_true]
        omega
      · simp only [ρ, hx, hc, if_true, if_false]; simp [hw, hm]
    · simp only [ρ, hx, if_false]
      have he : pathValA env' a = pathValA env a := by simp [pathValA, hl a.1 hx]
      exact hρ'.1 p a w m hp (by rw [pathVal_atom env' p a hp, he]; exact hw) hm
  intro f hfm
  simp only [growFacts, List.mem_filterMap] at hfm
  obtain ⟨g, hg, hgf⟩ := hfm
  split at hgf
  · rename_i hon
    cases hgf
    have h1 := hf _ (withCalls_agree (pg := pg) hρv) g hg
    have hs := sumT_grow (ρ := withCalls pg env ρ) (ρ' := ρ') (x := x) g.ts (fun p hp => by
      have hp' := List.all_eq_true.mp hon p hp
      by_cases hpc : p.1 = (x, [countF])
      · rw [if_pos hpc, hpc]
        simp [withCalls, isCallA, countF, callF, ρ, mulDec, splitMul, mulF]
      · have hm : mentionsA x p.1 = false := by simpa [hpc] using hp'
        rw [if_neg hpc]
        exact (withCalls_unm hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρ]; exact if_neg ha) p.1 hm).symm)
    simp only [Lin.eval] at h1 ⊢
    omega
  · cases hgf

/-- After `x = update(x, i, w)` (the list `x` of one length, every other binding as it was),
the facts `sameLenFacts` keeps hold. -/
theorem fholds_sameLen {pg : Program} {fs : Facts} {x : String} {env env' : List (String × Binding)} {vs vs' : List Val}
    (hl : ∀ y, y ≠ x → env'.lookup y = env.lookup y)
    (hv : (env.lookup x).bind (·.val) = some (.list vs))
    (hv' : (env'.lookup x).bind (·.val) = some (.list vs'))
    (hlen : vs'.length = vs.length)
    (hf : FHolds pg fs env) : FHolds pg (sameLenFacts x fs) env' := by
  intro ρ' hρ'
  let ρ : Atom → Int := fun a => if a.1 = x then (if a = (x, [countF]) then ρ' a else
      match (pathValA env a).bind numOf with
      | some m => m
      | none => 0) else ρ' a
  have hc' : ρ' (x, [countF]) = (vs'.length : Int) :=
    hρ'.1 (.prim .count [.var x]) (x, [countF]) (.int vs'.length) _ rfl
      (by simp only [pathVal]; rw [hv']; simp [stepV]) rfl
  have hρv : VarAgree ρ env := by
    intro p a w m hp hw hm
    rw [pathVal_atom env p a hp] at hw
    by_cases hx : a.1 = x
    · by_cases hc : a = (x, [countF])
      · subst hc
        simp only [pathValA, List.foldl_cons, List.foldl_nil] at hw
        rw [hv] at hw
        simp only [stepV, if_true, Option.some.injEq] at hw
        subst hw
        simp only [numOf, Option.some.injEq] at hm
        simp only [ρ, if_true]
        omega
      · simp only [ρ, hx, hc, if_true, if_false]; simp [hw, hm]
    · simp only [ρ, hx, if_false]
      have he : pathValA env' a = pathValA env a := by simp [pathValA, hl a.1 hx]
      exact hρ'.1 p a w m hp (by rw [pathVal_atom env' p a hp, he]; exact hw) hm
  intro g hgm
  obtain ⟨hg, hon⟩ := List.mem_filter.mp hgm
  have h1 := hf _ (withCalls_agree (pg := pg) hρv) g hg
  have hs := sumT_congr (ρ := withCalls pg env ρ) (ρ' := ρ') g.ts (fun p hp => by
    have hp' := List.all_eq_true.mp hon p hp
    by_cases hpc : p.1 = (x, [countF])
    · rw [hpc]
      simp [withCalls, isCallA, countF, callF, ρ, mulDec, splitMul, mulF]
    · have hm : mentionsA x p.1 = false := by simpa [hpc] using hp'
      exact withCalls_unm hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρ]; exact if_neg ha) p.1 hm)
  simp only [Lin.eval] at h1 ⊢
  omega

/-- A sum with every bare `x` atom read `c` lower: the sum less `c` times the coefficients of
`x` (finding #777). -/
theorem sumT_shift {ρ ρ' : Atom → Int} {x : String} {c : Int} : ∀ ts : Terms,
    (∀ p ∈ ts, ρ p.1 = if p.1 = (x, []) then ρ' p.1 - c else ρ' p.1) →
    sumT ρ ts = sumT ρ' ts - c * bareCoef x ts
  | [], _ => by simp [sumT, bareCoef]
  | (a, k) :: ts, h => by
      simp only [sumT, bareCoef]
      rw [sumT_shift ts (fun p hp => h p (List.mem_cons_of_mem _ hp)), h (a, k) (List.mem_cons_self ..)]
      by_cases ha : a = (x, [])
      · simp only [ha, if_true]
        rw [Int.mul_sub, Int.mul_add, Int.mul_comm k c]
        generalize k * ρ' (x, []) = t
        generalize c * k = u
        generalize c * bareCoef x ts = w
        omega
      · simp only [ha, if_false, Int.zero_add]
        generalize k * ρ' a = t
        generalize c * bareCoef x ts = w
        omega

/-- What `x = x ± c` computes: the old `x` plus the step, read through `ival`. -/
theorem shiftOf_ival {pg : Program} {x : String} {e : Expr} {c : Int} (h : shiftOf x e = some c) (ρ : Atom → Int) :
    ival ρ e = some (ρ (x, []) + c) ∧ ∃ l, linOf pg e = some l := by
  unfold shiftOf at h
  split at h
  · rename_i y k
    split at h
    · rename_i hy; subst hy; cases h
      exact ⟨by simp [ival, bind, Option.bind, pure], _, by simp [linOf, bind, Option.bind, pure]; rfl⟩
    · cases h
  · rename_i y k
    split at h
    · rename_i hy; subst hy; cases h
      refine ⟨by simp [ival, bind, Option.bind, pure]; omega, _, by simp [linOf, bind, Option.bind, pure]; rfl⟩
    · cases h
  · cases h

/-- After `x = x + c` of a number (every other binding as it was), the facts `shiftFacts`
keeps hold (finding #777). -/
theorem fholds_shift {cx : Ctx} {st : AState} {fs : Facts} {x : String} {e : Expr} {a : AVal} {n : Nat}
    {s s1 : St} {v0 v : Val} {env' : List (String × Binding)} {c : Int} (hcov : Covers st s.env)
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hca : Conc a v0) (hn : numAV a = true) (hvv : ∀ m, numOf v0 = some m → v = v0)
    (hsh : shiftOf x e = some c)
    (hf : FHolds cx.prog fs s.env) : FHolds cx.prog (shiftFacts x c fs) env' := by
  obtain ⟨m, hm⟩ := num_of_numAV hn hca
  obtain ⟨ρ0, h0, _⟩ := exists_agree (pg := cx.prog) hcov
  obtain ⟨hiv0, l, hle⟩ := shiftOf_ival (pg := cx.prog) hsh ρ0
  have hm0 : ρ0 (x, []) + c = m := by
    have := (lin_eval ρ0 n e l s s1 v0 hle hrun h0).2.1 m hm
    rw [hiv0] at this; exact Option.some.inj this
  intro ρ' hρ'
  have hxv : ρ' (x, []) = m := hρ'.1 (.var x) (x, []) v0 m rfl
    (by rw [← hvv m hm]; simpa [pathVal] using hx) hm
  let ρ : Atom → Int := fun b => if b.1 = x then (if b = (x, []) then ρ' b - c else
      match (pathValA s.env b).bind numOf with
      | some k => k
      | none => 0) else ρ' b
  have hρv : VarAgree ρ s.env := by
    intro p b w k hp hw hk
    have hw' := hw
    rw [pathVal_atom s.env p b hp] at hw
    by_cases hbx : b.1 = x
    · by_cases hc : b = (x, [])
      · subst hc
        have := h0.1 p (x, []) w k hp hw' hk
        simp only [ρ, if_true]
        omega
      · simp only [ρ, hbx, hc, if_true, if_false]; simp [hw, hk]
    · simp only [ρ, hbx, if_false]
      have he : pathValA env' b = pathValA s.env b := by simp [pathValA, hl b.1 hbx]
      exact hρ'.1 p b w k hp (by rw [pathVal_atom env' p b hp, he]; exact hw) hk
  intro f hfm
  simp only [shiftFacts, List.mem_filterMap] at hfm
  obtain ⟨g, hg, hgf⟩ := hfm
  split at hgf
  · rename_i hon
    cases hgf
    have h1 := hf _ (withCalls_agree (pg := cx.prog) hρv) g hg
    have hs := sumT_shift (ρ := withCalls cx.prog s.env ρ) (ρ' := ρ') (x := x) (c := c) g.ts (fun p hp => by
      have hp' := List.all_eq_true.mp hon p hp
      by_cases hpc : p.1 = (x, [])
      · rw [if_pos hpc, hpc]
        simp [withCalls, isCallA, ρ, mulDec, splitMul]
      · have hm : mentionsA x p.1 = false := by simpa [hpc] using hp'
        rw [if_neg hpc]
        exact (withCalls_unm hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρ]; exact if_neg ha) p.1 hm).symm)
    simp only [Lin.eval] at h1 ⊢
    generalize c * bareCoef x g.ts = w at hs ⊢
    omega
  · cases hgf

/-- The facts `shiftFactsI` keeps hold after `x` grew by `c` (finding #1332, stage B): `x` read `m`
in the new frame, the old `x` was `m - c` for an agreeing valuation `ρ0`, and `c` lies in `lo..hi`. -/
theorem fholds_shiftC {cx : Ctx} {fs : Facts} {x : String} {s : St} {v0 v : Val}
    {env' : List (String × Binding)} {c m : Int} {lo hi : Option Int} {ρ0 : Atom → Int}
    (h0 : PathAgree cx.prog ρ0 s.env)
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hm : numOf v0 = some m) (hvv : ∀ m, numOf v0 = some m → v = v0)
    (hm0 : ρ0 (x, []) + c = m) (hlo : ∀ l, lo = some l → l ≤ c) (hhi : ∀ u, hi = some u → c ≤ u)
    (hf : FHolds cx.prog fs s.env) : FHolds cx.prog (shiftFactsI x lo hi fs) env' := by
  intro ρ' hρ'
  have hxv : ρ' (x, []) = m := hρ'.1 (.var x) (x, []) v0 m rfl
    (by rw [← hvv m hm]; simpa [pathVal] using hx) hm
  let ρ : Atom → Int := fun b => if b.1 = x then (if b = (x, []) then ρ' b - c else
      match (pathValA s.env b).bind numOf with
      | some k => k
      | none => 0) else ρ' b
  have hρv : VarAgree ρ s.env := by
    intro p b w k hp hw hk
    have hw' := hw
    rw [pathVal_atom s.env p b hp] at hw
    by_cases hbx : b.1 = x
    · by_cases hc : b = (x, [])
      · subst hc
        have := h0.1 p (x, []) w k hp hw' hk
        simp only [ρ, if_true]
        omega
      · simp only [ρ, hbx, hc, if_true, if_false]; simp [hw, hk]
    · simp only [ρ, hbx, if_false]
      have he : pathValA env' b = pathValA s.env b := by simp [pathValA, hl b.1 hbx]
      exact hρ'.1 p b w k hp (by rw [pathVal_atom env' p b hp, he]; exact hw) hk
  intro f hfm
  simp only [shiftFactsI, List.mem_filterMap] at hfm
  obtain ⟨g, hg, hgf⟩ := hfm
  split at hgf
  · rename_i hon
    have h1 := hf _ (withCalls_agree (pg := cx.prog) hρv) g hg
    have hs := sumT_shift (ρ := withCalls cx.prog s.env ρ) (ρ' := ρ') (x := x) (c := c) g.ts (fun p hp => by
      have hp' := List.all_eq_true.mp hon p hp
      by_cases hpc : p.1 = (x, [])
      · rw [if_pos hpc, hpc]
        simp [withCalls, isCallA, ρ, mulDec, splitMul]
      · have hm : mentionsA x p.1 = false := by simpa [hpc] using hp'
        rw [if_neg hpc]
        exact (withCalls_unm hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρ]; exact if_neg ha) p.1 hm).symm)
    simp only [Lin.eval] at h1
    split at hgf
    · rename_i ha0
      cases hgf
      rw [ha0, Int.mul_zero] at hs
      simp only [Lin.eval]
      omega
    · rename_i ha0
      by_cases hp : 0 < bareCoef x g.ts
      · simp only [hp, if_true] at hgf
        cases hd : hi with
        | none => rw [hd] at hgf; simp at hgf
        | some d =>
            rw [hd] at hgf
            simp only at hgf
            cases hgf
            have hcd := hhi d hd
            have hac : c * bareCoef x g.ts ≤ d * bareCoef x g.ts :=
              Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt hp)
            simp only [Lin.eval]
            generalize c * bareCoef x g.ts = w at hs hac
            rw [Int.mul_comm (bareCoef x g.ts) d]
            generalize d * bareCoef x g.ts = u at hac ⊢
            omega
      · simp only [hp, if_false] at hgf
        cases hd : lo with
        | none => rw [hd] at hgf; simp at hgf
        | some d =>
            rw [hd] at hgf
            simp only at hgf
            cases hgf
            have hcd := hlo d hd
            have hac : c * bareCoef x g.ts ≤ d * bareCoef x g.ts :=
              Int.mul_le_mul_of_nonpos_right hcd (by omega)
            simp only [Lin.eval]
            generalize c * bareCoef x g.ts = w at hs hac
            rw [Int.mul_comm (bareCoef x g.ts) d]
            generalize d * bareCoef x g.ts = u at hac ⊢
            omega
  · cases hgf

/-- `x = x + e'` / `x = x - e'` is such an expression. -/
theorem incOf_inv {x : String} {e e' : Expr} {neg : Bool} (h : incOf x e = some (e', neg)) :
    (e = .prim .add [.var x, e'] ∧ neg = false) ∨ (e = .prim .sub [.var x, e'] ∧ neg = true) := by
  unfold incOf at h
  split at h
  · rename_i y k
    split at h
    · rename_i hy; subst hy; cases h; exact Or.inl ⟨rfl, rfl⟩
    · cases h
  · rename_i y k
    split at h
    · rename_i hy; subst hy; cases h; exact Or.inr ⟨rfl, rfl⟩
    · cases h
  · cases h

/-- After `x = x + e'` / `x = x - e'` of a number with `e'` linear (every other binding as it was),
the facts `shiftFactsI` keeps hold, the step bounded by the relational interval of `e'`
(finding #1332, stage B). -/
theorem fholds_shiftI {cx : Ctx} {pg : Program} {st : AState} {fs : Facts} {x : String} {e e' : Expr}
    {neg : Bool} {a : AVal} {n : Nat} {s s1 : St} {v0 v : Val} {env' : List (String × Binding)}
    (hpg : pg = cx.prog) (hcov : Covers st s.env)
    (hl : ∀ y, y ≠ x → env'.lookup y = s.env.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v0, s1))
    (hca : Conc a v0) (hn : numAV a = true) (hvv : ∀ m, numOf v0 = some m → v = v0)
    (hinc : incOf x e = some (e', neg)) (hle' : (linOf pg e').isSome = true)
    (hf : FHolds cx.prog fs s.env) :
    FHolds cx.prog (shiftFactsI x (incBounds pg fs st e' neg).1 (incBounds pg fs st e' neg).2 fs) env' := by
  subst hpg
  obtain ⟨m, hm⟩ := num_of_numAV hn hca
  obtain ⟨ρ0, h0, hbx⟩ := exists_agree (pg := cx.prog) hcov
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hle'
  have hiv' : ival ρ0 e' = some (l'.eval ρ0) := linOf_sound cx.prog ρ0 e' l' hl'
  have hmem := relItv_sound (p := cx.prog) (hf ρ0 h0) hbx hiv'
  have hle : ∃ l, linOf cx.prog e = some l := by
    rcases incOf_inv hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(Lin.atom (x, [])).add l', by simp [linOf, hl']⟩
    · exact ⟨(Lin.atom (x, [])).sub l', by simp [linOf, hl']⟩
  obtain ⟨l, hle⟩ := hle
  have hiv : ival ρ0 e = some m := (lin_eval ρ0 n e l s s1 v0 hle hrun h0).2.1 m hm
  obtain ⟨hml, hmh⟩ := hmem
  rcases incOf_inv hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hm0 : ρ0 (x, []) + l'.eval ρ0 = m := by
      simp only [ival, hiv', bind, Option.bind, pure] at hiv
      exact Option.some.inj hiv
    exact fholds_shiftC h0 hl hx hm hvv hm0
      (fun l hl => by simpa [incBounds, hl] using hml l (by simpa [incBounds] using hl))
      (fun u hu => by simpa [incBounds] using hmh u (by simpa [incBounds] using hu)) hf
  · have hm0 : ρ0 (x, []) + -(l'.eval ρ0) = m := by
      simp only [ival, hiv', bind, Option.bind, pure] at hiv
      have := Option.some.inj hiv
      omega
    exact fholds_shiftC h0 hl hx hm hvv hm0
      (fun l hl => by
        simp only [incBounds, if_true, Option.map_eq_some_iff] at hl
        obtain ⟨u, hu, rfl⟩ := hl
        have := hmh u hu
        omega)
      (fun u hu => by
        simp only [incBounds, if_true, Option.map_eq_some_iff] at hu
        obtain ⟨l, hl, rfl⟩ := hu
        have := hml l hl
        omega) hf

/-- The facts over the variables `names` hold of a frame that binds those names as one where
the facts held (a branch's frame once its scope is left). -/
theorem fholds_keepIn {pg : Program} {names : List String} {fs : Facts} {env env' : List (String × Binding)}
    (hl : ∀ y ∈ names, env'.lookup y = env.lookup y)
    (hf : FHolds pg fs env) : FHolds pg (keepIn names fs) env' := by
  intro ρ' hρ'
  let ρ : Atom → Int := fun a => if atomIn names a = true then ρ' a else
      match (pathValA env a).bind numOf with
      | some m => m
      | none => 0
  have hρv : VarAgree ρ env := by
    intro p a w m hp hw hm
    rw [pathVal_atom env p a hp] at hw
    have hai : atomIn names a = names.contains a.1 := by
      simp [atomIn, atomOf_not_call p a hp, mulDec_atomOf hp]
    by_cases hc : names.contains a.1 = true
    · simp only [ρ, hai, hc, if_true]
      have he : pathValA env' a = pathValA env a := by
        simp [pathValA, hl a.1 (by simpa using hc)]
      exact hρ'.1 p a w m hp (by rw [pathVal_atom env' p a hp, he]; exact hw) hm
    · simp only [ρ, hai, hc]; simp [hw, hm]
  intro f hfm
  simp only [keepIn, List.mem_filter, List.all_eq_true] at hfm
  have h1 := hf _ (withCalls_agree (pg := pg) hρv) f hfm.1
  have hs : sumT ρ' f.ts = sumT (withCalls pg env ρ) f.ts :=
    sumT_congr (ρ := withCalls pg env ρ) (ρ' := ρ') f.ts (fun p hp => by
      have hin := hfm.2 p hp
      have hρp : ρ p.1 = ρ' p.1 := by simp only [ρ, hin, if_true]
      by_cases hc : isCallA p.1 = true
      · refine (withCalls_call hρ'.2.1 hc (argVals_congr (fun y hy => hl (argBase y) ?_)) hρp).symm
        simp only [atomIn, hc, if_true, List.all_eq_true] at hin
        simpa using hin y hy
      · cases hd : mulDec p.1 with
        | none =>
          rw [show withCalls pg env ρ p.1 = ρ p.1 by simp [withCalls, hc, hd]]
          exact hρp.symm
        | some pr =>
          obtain ⟨a1, a2⟩ := pr
          obtain ⟨-, hc1, hc2, hm1, hm2, e1, -⟩ := mulDec_some hd
          have hc' : isCallA p.1 = false := by simpa using hc
          simp only [atomIn, hc', hd, Bool.false_eq_true, if_false, Bool.and_eq_true] at hin
          have h1 : ρ a1 = ρ' a1 := by
            have : atomIn names a1 = true := by
              simp only [atomIn, hc1, hm1, e1, Bool.false_eq_true, if_false]; exact hin.1
            simp only [ρ, this, if_true]
          have h2 : ρ a2 = ρ' a2 := by
            have : atomIn names a2 = true := by
              simp only [atomIn, hc2, hm2, Bool.false_eq_true, if_false]; exact hin.2
            simp only [ρ, this, if_true]
          rw [show withCalls pg env ρ p.1 = ρ a1 * ρ a2 by simp [withCalls, hc, hd], h1, h2]
          exact hρ'.2.2 p.1 a1 a2 hd)
  have he : f.eval ρ' = f.eval (withCalls pg env ρ) := by simp only [Lin.eval, hs]
  rw [he]; exact h1


/-! ## Facts through flows (finding #1332, stage A) -/

/-- The facts of a scope's pop hold of the frame once the scope is left: the frame binds `st`'s
variables as the one where the facts held. -/
theorem fholds_popFacts {pg : Program} {fs : Facts} {sb st : AState} {env env' : List (String × Binding)}
    (hl : ∀ y ∈ st.map (·.1), env'.lookup y = env.lookup y) (hf : FHolds pg fs env) :
    FHolds pg (popFacts fs sb st) env' := by
  unfold popFacts
  refine fholds_keepIn hl ?_
  intro ρ hρ
  exact foldl_elimVar_sound _ _ (hf ρ hρ)

/-- The joined facts of two branches hold where either branch's do. -/
theorem fholds_factsJoin_left {pg : Program} {a b : Facts} {env : List (String × Binding)}
    (h : FHolds pg a env) : FHolds pg (factsJoin a b) env :=
  fun ρ hρ => factsJoin_left (h ρ hρ)

theorem fholds_factsJoin_right {pg : Program} {a b : Facts} {env : List (String × Binding)}
    (h : FHolds pg b env) : FHolds pg (factsJoin a b) env :=
  fun ρ hρ => factsJoin_right (h ρ hρ)

/-- `withCalls_unm` for a list of changed variables. -/
theorem withCalls_unmL {pg : Program} {env env' : List (String × Binding)} {ρin ρ' : Atom → Int} {xs : List String}
    (hρ' : CallAgree pg ρ' env') (hm' : MulAgree ρ') (hl : ∀ y, y ∉ xs → env'.lookup y = env.lookup y)
    (hin : ∀ a : Atom, a.1 ∉ xs → ρin a = ρ' a) :
    ∀ a, (∀ x ∈ xs, mentionsA x a = false) → ρ' a = withCalls pg env ρin a := by
  intro a ha
  have h1 : a.1 ∉ xs := fun hx => mentionsA_fst (ha _ hx) rfl
  by_cases hc : isCallA a = true
  · exact (withCalls_call hρ' hc (argVals_congr (fun y hy => hl (argBase y) (fun hm => mentionsA_args (ha (argBase y) hm) hc hy rfl)))
      (hin a h1)).symm
  · cases hd : mulDec a with
    | none =>
      rw [show withCalls pg env ρin a = ρin a by simp [withCalls, hc, hd]]
      exact (hin a h1).symm
    | some pr =>
      obtain ⟨a1, a2⟩ := pr
      obtain ⟨-, -, -, -, -, e1, e2⟩ := mulDec_some hd
      have hx : a2.1 ∉ xs := by
        intro e
        have hmu : isMulA a = true := by simp [isMulA, hd]
        have := ha a2.1 e
        simp [mentionsA, hmu, e2] at this
      rw [show withCalls pg env ρin a = ρin a1 * ρin a2 by simp [withCalls, hc, hd],
        hin a1 (e1 ▸ h1), hin a2 hx]
      exact hm' a a1 a2 hd

open Classical in
/-- The facts that mention none of the variables `xs` hold after a change to those variables alone
(a call that lent them): a frame whose other bindings are those of one where the facts held. -/
theorem fholds_killAll {pg : Program} {st : AState} {fs : Facts} {xs : List String} {env env' : List (String × Binding)}
    (hcov : Covers st env) (hl : ∀ y, y ∉ xs → env'.lookup y = env.lookup y) (hf : FHolds pg fs env) :
    FHolds pg (killAll xs fs) env' := by
  obtain ⟨ρ0, h0, _⟩ := exists_agree (pg := pg) hcov
  intro ρ' hρ' f hfm
  let ρin : Atom → Int := fun a => if a.1 ∈ xs then ρ0 a else ρ' a
  have hv : VarAgree ρin env := by
    intro p a w m hp hw hm
    by_cases hx : a.1 ∈ xs
    · simp only [ρin, hx, if_true]; exact h0.1 p a w m hp hw hm
    · simp only [ρin, hx, if_false]
      rw [pathVal_atom env p a hp] at hw
      have he : pathValA env' a = pathValA env a := by simp [pathValA, hl a.1 hx]
      exact hρ'.1 p a w m hp (by rw [pathVal_atom env' p a hp, he]; exact hw) hm
  have h1 := hf _ (withCalls_agree (pg := pg) hv) f (killAll_sub hfm)
  have he := eval_unmentionedL (ρ := withCalls pg env ρin) (ρ' := ρ') (xs := xs)
    (withCalls_unmL hρ'.2.1 hρ'.2.2 hl (fun a ha => by simp only [ρin]; exact if_neg ha)) (killAll_unm hfm)
  rw [he]; exact h1

theorem argDec_push {pg : Program} {x : String} {b : Binding} {env : List (String × Binding)} {y : String}
    (hx : env.lookup x = none) {v : Val} (h : argDec pg env y = some v) :
    argDec pg ((x, b) :: env) y = some v := by
  cases hp : argPathDec y with
  | none =>
    by_cases hk : isKey y = true
    · simpa [argDec, hp, hk] using h
    · have hyx : y ≠ x := by rintro rfl; simp [argDec, hp, hk, hx] at h
      simpa [argDec, hp, hk, List.lookup_cons, beq_false_of_ne hyx] using h
  | some path =>
    obtain ⟨z, fs⟩ := path
    have hzx : z ≠ x := by
      intro he
      simp [argDec, hp, he, hx] at h
    simpa [argDec, hp, lookup_cons_ne hzx] using h

theorem argVals_push {pg : Program} {x : String} {b : Binding} {env : List (String × Binding)}
    (hx : env.lookup x = none) : ∀ {ys : List String} {vs : List Val}, argVals pg env ys = some vs →
    argVals pg ((x, b) :: env) ys = some vs
  | [], vs, h => h
  | y :: ys, vs, h => by
      simp only [argVals, List.mapM_cons] at h ⊢
      cases ha : argDec pg env y with
      | none => rw [ha] at h; simp at h
      | some a =>
          rw [ha] at h
          cases hb : List.mapM (argDec pg env) ys with
          | none => rw [hb] at h; simp at h
          | some bs =>
              rw [hb] at h
              simp at h
              subst h
              have hbs := argVals_push (b := b) hx (show argVals pg env ys = some bs from hb)
              simp only [argVals] at hbs
              rw [argDec_push hx ha, hbs]
              rfl

/-- Facts that held of a frame hold of it with one more binding, of a fresh name. -/
theorem fholds_push_fresh {pg : Program} {fs : Facts} {x : String} {b : Binding} {env : List (String × Binding)}
    (hx : env.lookup x = none) (hf : FHolds pg fs env) : FHolds pg fs ((x, b) :: env) := by
  intro ρ hρ
  refine hf ρ ⟨?_, ?_, hρ.2.2⟩
  · intro p a w m hp hw hm
    have hw' := hw
    rw [pathVal_atom env p a hp] at hw'
    have hax : a.1 ≠ x := by
      rintro h
      have hn : a.2.foldl stepV none = none := by
        generalize a.2 = l
        induction l with
        | nil => rfl
        | cons f l ih => simpa [List.foldl_cons, stepV] using ih
      simp [pathValA, h, hx, hn] at hw'
    refine hρ.1 p a w m hp ?_ hm
    rw [pathVal_atom _ p a hp]
    have : pathValA ((x, b) :: env) a = pathValA env a := by
      simp [pathValA, List.lookup_cons, beq_false_of_ne hax]
    rw [this]; exact hw'
  · intro f ys vs m hpure hav hcv
    exact hρ.2.1 f ys vs m hpure (argVals_push hx hav) hcv
/-- In a frame of distinct names, a name of a suffix is looked up there as in the whole frame. -/
theorem lookup_drop_nd {β : Type} : ∀ (k : Nat) (env : List (String × β)), (env.map Prod.fst).Nodup →
    ∀ y, y ∈ (env.drop k).map Prod.fst → (env.drop k).lookup y = env.lookup y
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | k + 1, (z, b) :: env, hnd, y, hy => by
      simp only [List.drop_succ_cons] at hy ⊢
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hyz : y ≠ z := by
        rintro rfl
        exact hnd.1 (List.map_subset _ (List.drop_subset k env) hy)
      rw [lookup_drop_nd k env hnd.2 y hy, List.lookup_cons]
      simp [beq_false_of_ne hyz]

/-- A branch `refineF` takes is one `refine` takes. -/
theorem refineF_some {fc : PCx} {fs : Facts} {st s' : AState} {c : Expr} {b : Bool}
    (h : refineF fc fs st c b = some s') : refine st (expandC fc.prog c) b = some s' := by
  unfold refineF at h
  split at h
  · rename_i s0 h0
    split at h
    · cases h
    · cases h; exact h0
  · cases h

/-- Where the refined state covers the frame and the branch's facts hold of it, `refineF`
takes the branch `refine` takes (finding #701). -/
theorem refineF_of {pg : Program} {fc : PCx} {fs : Facts} {st s' : AState} {c : Expr} {b : Bool}
    {env : List (String × Binding)} (h : refine st (expandC fc.prog c) b = some s') (hcov : Covers s' env)
    (hf : FHolds pg (fs ++ condFactsC fc st c b) env) : refineF fc fs st c b = some s' := by
  unfold refineF
  rw [h]
  obtain ⟨ρ, hρ, hbx⟩ := exists_agree (pg := pg) hcov
  simp [infeasible_sound (hf ρ hρ) hbx]

end Core.Proof.RelDom
