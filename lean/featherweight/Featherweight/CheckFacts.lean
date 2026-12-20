/-
Featherweight Brava — facts `Check` establishes about statements (towards
T7).

How `Check`'s environment evolves through a statement: every binding keeps
its name, type and role, new bindings appear only in front, and a live
position dies only for a reason the enclosing `while`, `try` or `ensure`
already accounts for. That reason is one of three: (a) its list's length may
change; (b) it is lent; (c) it is an owner released or moved.
-/
import Featherweight.StmtT7

namespace Core

open Core.Proof

/-! ## The relation -/

/-- What a block may kill: lists whose length changes, lent names, touched
owners. `lent` is what a completion that stays in the block (falling through,
`next`, `exit`, `return`) may leave dead: the names lent inside a `try` body;
`plent` is what a panic may leave dead: every lent name (finding #482). -/
structure Kills where
  lc : List String
  lent : List String
  owners : List String
  plent : List String

/-- The kills of a panic completion. -/
def Kills.pan (K : Kills) : Kills := ⟨K.lc, K.plent, K.owners, K.plent⟩

/-- Everything block `b` kills is in `K`. -/
def KSub (b : List Stmt) (K : Kills) : Prop :=
  (∀ x ∈ lengthChangedIn b, x ∈ K.lc) ∧ (∀ x ∈ tryLoanedIn b, x ∈ K.lent) ∧
    (∀ x ∈ ownersTouched b, x ∈ K.owners) ∧ (∀ x ∈ loanedIn b, x ∈ K.plent)

/-- A live binding dies only for a reason in `K`: a position of a list whose length changes, a
lent name, or a touched owner. -/
def DeadOK (K : Kills) (p q : String × VarInfo) : Prop :=
  q.2.dead = true → p.2.dead = false →
    (∃ xs, p.2.ty.positionList? = some xs ∧ xs ∈ K.lc) ∨ p.1 ∈ K.lent ∨
      (p.1 ∈ K.owners ∧ p.2.role = .withOwner)

/-- One binding, later. -/
def RV (K : Kills) (p q : String × VarInfo) : Prop :=
  q.1 = p.1 ∧ q.2.ty = p.2.ty ∧ q.2.role = p.2.role ∧ DeadOK K p q

/-- An environment, later: new bindings in front of the old ones, related. -/
def Ext (K : Kills) (Γ Γ' : Env) : Prop :=
  ∃ front mid, Γ' = front ++ mid ∧ All2 (RV K) Γ mid

/-- `Check`'s environment has distinct names. -/
def NDE (Γ : Env) : Prop := (Γ.map Prod.fst).Nodup

theorem RV.refl (K : Kills) (p : String × VarInfo) : RV K p p :=
  ⟨rfl, rfl, rfl, fun h1 h2 => by rw [h1] at h2; cases h2⟩

theorem RV.trans {K : Kills} {p q r : String × VarInfo} (h1 : RV K p q) (h2 : RV K q r) : RV K p r := by
  obtain ⟨n1, t1, r1, d1⟩ := h1
  obtain ⟨n2, t2, r2, d2⟩ := h2
  refine ⟨n2.trans n1, t2.trans t1, r2.trans r1, fun hd hp => ?_⟩
  by_cases hq : q.2.dead = true
  · exact d1 hq hp
  · have hq : q.2.dead = false := by simpa using hq
    rcases d2 hd hq with ⟨xs, h, hm⟩ | h | ⟨h, hr⟩
    · exact .inl ⟨xs, t1 ▸ h, hm⟩
    · exact .inr (.inl (n1 ▸ h))
    · exact .inr (.inr ⟨n1 ▸ h, r1 ▸ hr⟩)

theorem All2.refl'' {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, All2 R l l
  | [] => .nil
  | a :: l => .cons (h a) (All2.refl'' h l)

theorem All2.trans'' {R : α → α → Prop} (h : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l1 l2 l3 : List α}, All2 R l1 l2 → All2 R l2 l3 → All2 R l1 l3
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons r1 rs1, .cons r2 rs2 => .cons (h _ _ _ r1 r2) (All2.trans'' h rs1 rs2)

theorem Ext.refl (K : Kills) (Γ : Env) : Ext K Γ Γ := ⟨[], Γ, rfl, All2.refl'' (RV.refl K) Γ⟩

theorem Ext.trans {K : Kills} {Γ Γ1 Γ2 : Env} (h1 : Ext K Γ Γ1) (h2 : Ext K Γ1 Γ2) : Ext K Γ Γ2 := by
  obtain ⟨f1, m1, rfl, a1⟩ := h1
  obtain ⟨f2, m2, rfl, a2⟩ := h2
  obtain ⟨r1, r2, rfl, _, a22⟩ := All2.append_left a2
  exact ⟨f2 ++ r1, r2, by simp, All2.trans'' (R := RV K) (fun _ _ _ => RV.trans) a1 a22⟩

/-- A binding pushed in front. -/
theorem Ext.cons {K : Kills} {Γ Γ' : Env} (p : String × VarInfo) (h : Ext K Γ Γ') : Ext K Γ (p :: Γ') := by
  obtain ⟨f, m, rfl, a⟩ := h
  exact ⟨p :: f, m, rfl, a⟩

/-- An environment mapped binding by binding. -/
theorem all2_map {K : Kills} {f : String × VarInfo → String × VarInfo} :
    ∀ {Γ : Env}, (∀ p ∈ Γ, RV K p (f p)) → All2 (RV K) Γ (Γ.map f)
  | [], _ => .nil
  | p :: Γ, h => .cons (h p (.head _)) (all2_map fun q hq => h q (.tail _ hq))

theorem Ext.map {K : Kills} {Γ Γ' : Env} {f : String × VarInfo → String × VarInfo} (h : Ext K Γ Γ')
    (hf : ∀ p q, RV K p q → RV K p (f q)) : Ext K Γ (Γ'.map f) := by
  obtain ⟨fr, m, rfl, a⟩ := h
  refine ⟨fr.map f, m.map f, by simp, ?_⟩
  clear fr
  induction a with
  | nil => exact .nil
  | cons r _ ih => exact .cons (hf _ _ r) ih

theorem NDE.map {Γ : Env} {f : String × VarInfo → String × VarInfo} (hf : ∀ p, (f p).1 = p.1)
    (h : NDE Γ) : NDE (Γ.map f) := by
  unfold NDE at *
  rw [List.map_map]
  have : Prod.fst ∘ f = Prod.fst := funext hf
  rw [this]; exact h

theorem All2.map_mem {K : Kills} {f : String × VarInfo → String × VarInfo} :
    ∀ {Γ m : Env}, All2 (RV K) Γ m → (∀ p q, q ∈ m → RV K p q → RV K p (f q)) → All2 (RV K) Γ (m.map f)
  | _, _, .nil, _ => .nil
  | _, _, .cons r rs, hf =>
      .cons (hf _ _ (.head _) r) (All2.map_mem rs fun p q hq h => hf p q (.tail _ hq) h)

theorem Ext.map' {K : Kills} {Γ Γ' : Env} {f : String × VarInfo → String × VarInfo} (h : Ext K Γ Γ')
    (hf : ∀ p q, q ∈ Γ' → RV K p q → RV K p (f q)) : Ext K Γ (Γ'.map f) := by
  obtain ⟨fr, m, rfl, a⟩ := h
  exact ⟨fr.map f, m.map f, by simp,
    All2.map_mem a fun p q hq h => hf p q (List.mem_append_right _ hq) h⟩

/-- Two bindings of a nodup environment with the same name are the same. -/
theorem NDE.eq_of_mem {Γ : Env} (h : NDE Γ) {x : String} {a b : VarInfo} (ha : (x, a) ∈ Γ) (hb : (x, b) ∈ Γ) :
    a = b := by
  induction Γ with
  | nil => cases ha
  | cons p Γ ih =>
      unfold NDE at h
      simp only [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp ha with ha1 | ha1 <;> rcases List.mem_cons.mp hb with hb1 | hb1
      · rw [← ha1] at hb1; cases hb1; rfl
      · subst ha1; exact absurd (List.mem_map_of_mem (f := Prod.fst) hb1) h.1
      · subst hb1; exact absurd (List.mem_map_of_mem (f := Prod.fst) ha1) h.1
      · exact ih h.2 ha1 hb1

/-! ## The environment operations -/

/-- What `checkMapPut` establishes. -/
theorem checkMapPut_ok {fc : FnCx} {Γ : Env} {m : String} {k : Expr} {x : String} {r : Option Env}
    (h : checkMapPut fc Γ m k x = .ok r) : ∃ vi kt vt vx, Γ.lookup m = some vi ∧ vi.dead = false ∧
      vi.ty = .map kt vt ∧ Env.lentFrom Γ m = false ∧ vi.role = .withOwner ∧
      relTyOk fc.prog vi.ty = true ∧ kt.hasHandle = false ∧ kt.ordered = true ∧
      Γ.lookup x = some vx ∧ vx.dead = false ∧ x ≠ m ∧ Env.lentFrom Γ x = false ∧ vx.role = .withOwner ∧
      vx.ty = vt ∧ check fc Γ false k kt = .ok () ∧ r = some (Γ.modify x fun vi => { vi with dead := true }) := by
  unfold checkMapPut at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨vi, hlv, h⟩ := h
  obtain ⟨hl, hd⟩ := lookupVar_ok hlv
  split at h
  · rename_i kt vt hty
    split at h
    · rename_i hc'
      simp only [except_bind_eq_ok] at h
      obtain ⟨vx, hlvx, h⟩ := h
      obtain ⟨hlx, hdx⟩ := lookupVar_ok hlvx
      split at h
      · rename_i hc2
        simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨u2, hk, rfl⟩ := h
        cases u2
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq] at hc' hc2
        exact ⟨vi, kt, vt, vx, hl, hd, hty, hc'.1.1.1.1, hc'.1.1.1.2, hc'.1.1.2, hc'.1.2, hc'.2, hlx, hdx,
          hc2.1.1.1.1, hc2.1.1.1.2, hc2.1.1.2, hc2.1.2, hk, rfl⟩
      · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

/-- What `checkResolver` establishes. -/
theorem checkResolver_ok {fc : FnCx} {f : String} {kt vt : Ty} {u : Unit}
    (h : checkResolver fc f kt vt = .ok u) :
    ∃ fn, fc.prog.fns.find? (·.name == f) = some fn ∧ resolverOk fn kt vt = true := by
  unfold checkResolver at h
  split at h
  · rename_i fn hf
    refine ⟨fn, hf, ?_⟩
    cases hr : resolverOk fn kt vt
    · simp [hr, fail, throw, throwThe, MonadExceptOf.throw] at h
    · rfl
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

/-- What `resolverOk` says of the resolver's signature. -/
theorem resolverOk_spec {fn : Fn} {kt vt : Ty} (h : resolverOk fn kt vt = true) :
    fn.releases = none ∧ fn.params.map (·.ty) = [kt, vt, vt] ∧
      (∀ q ∈ fn.params, q.isMutable = false ∧ q.ty.positionList? = none) ∧ fn.result = some vt := by
  simp only [resolverOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- What `checkMapMerge` establishes. -/
theorem checkMapMerge_ok {fc : FnCx} {Γ : Env} {a b f : String} {r : Option Env}
    (h : checkMapMerge fc Γ a b f = .ok r) : ∃ vi kt vt vb fn, Γ.lookup a = some vi ∧ vi.dead = false ∧
      vi.ty = .map kt vt ∧ Env.lentFrom Γ a = false ∧ vi.role = .withOwner ∧
      relTyOk fc.prog vi.ty = true ∧ kt.hasHandle = false ∧ kt.ordered = true ∧
      Γ.lookup b = some vb ∧ vb.dead = false ∧ b ≠ a ∧ Env.lentFrom Γ b = false ∧ vb.role = .withOwner ∧
      vb.ty = vi.ty ∧ fc.prog.fns.find? (·.name == f) = some fn ∧ resolverOk fn kt vt = true ∧
      r = some (Γ.modify b fun vi => { vi with dead := true }) := by
  unfold checkMapMerge at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨vi, hlv, h⟩ := h
  obtain ⟨hl, hd⟩ := lookupVar_ok hlv
  split at h
  · rename_i kt vt hty
    split at h
    · rename_i hc'
      simp only [except_bind_eq_ok] at h
      obtain ⟨vb, hlvb, h⟩ := h
      obtain ⟨hlb, hdb⟩ := lookupVar_ok hlvb
      split at h
      · rename_i hc2
        simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨u2, hk, rfl⟩ := h
        obtain ⟨fn, hf, hro⟩ := checkResolver_ok hk
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq] at hc' hc2
        exact ⟨vi, kt, vt, vb, fn, hl, hd, hty, hc'.1.1.1.1, hc'.1.1.1.2, hc'.1.1.2, hc'.1.2, hc'.2, hlb, hdb,
          hc2.1.1.1, hc2.1.1.2, hc2.1.2, hc2.2, hf, hro, rfl⟩
      · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

/-- What `checkStmt` establishes of a map merge step. -/
theorem checkStmt_mapMerge_ok {fc : FnCx} {Γ : Env} {a b f : String} {r : Option Env}
    (h : checkStmt fc Γ (.mapMerge a b f) = .ok r) : checkMapMerge fc Γ a b f = .ok r := by
  rw [checkStmt] at h; exact h

/-- What `checkStmt` establishes of a map put step. -/
theorem checkStmt_mapPut_ok {fc : FnCx} {Γ : Env} {m : String} {k : Expr} {x : String} {r : Option Env}
    (h : checkStmt fc Γ (.mapPut m k x) = .ok r) : checkMapPut fc Γ m k x = .ok r := by
  rw [checkStmt] at h; exact h

/-- The scrutinee remains an available live owner until the consuming match moves it. -/
theorem checkWithMatchHead_ok {fc : FnCx} {Γ : Env} {src x : String} {error : Option String}
    {t : Ty} {et : Option Ty} (h : checkWithMatchHead fc Γ src x error = .ok (t, et)) :
    ∃ vi, Γ.lookup src = some vi ∧ vi.dead = false ∧ vi.role = .withOwner ∧
      Γ.lentFrom src = false ∧ fresh Γ x = .ok () ∧ fallibleOwner vi.ty = some (t, et) ∧
      t.hasHandle = true ∧ relTyOk fc.prog t = true ∧ t.hasPosition = false ∧
      (match error, et with
       | none, none => True
       | some name, some e => fresh Γ name = .ok () ∧ e.hasHandle = false ∧ e.hasPosition = false
       | _, _ => False) := by
  unfold checkWithMatchHead at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨⟨⟩, hx, vi, hv, h⟩ := h
  obtain ⟨hlv, hd⟩ := lookupVar_ok hv
  split at h
  rotate_left
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hr
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
  split at h
  rotate_left
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i a e ht
  split at h
  rotate_left
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
  split at h
  · simp only [except_pure_eq_ok] at h
    cases h
    exact ⟨vi, hlv, hd, hr.1.1, hr.1.2, hx, ht, ha.1.1, ha.1.2, ha.2, trivial⟩
  · simp only [except_bind_eq_ok] at h
    obtain ⟨⟨⟩, hn, ⟨⟩, hnh, hp⟩ := h
    split at hp
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hp
    · rename_i hpos
      simp only [except_pure_eq_ok] at hp
      cases hp
      have handleFree : ∀ q : Ty, noHandle q "fallible owner error" = .ok () → q.hasHandle = false := by
        intro q hq
        unfold noHandle at hq
        cases hα : q.hasHandle
        · rfl
        · simp [hα, fail, throw, throwThe, MonadExceptOf.throw] at hq
      have hnh' := handleFree _ hnh
      exact ⟨vi, hlv, hd, hr.1.1, hr.1.2, hx, ht, ha.1.1, ha.1.2, ha.2,
        hn, hnh', by simpa using hpos⟩
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- A consuming match checks each arm from the scope in which the transit wrapper has died. -/
theorem checkWithMatch_ok {fc : FnCx} {Γ : Env} {src x : String} {success failure : List Stmt}
    {error : Option String} {r : Option Env}
    (h : checkStmt fc Γ (.withMatch src x success error failure) = .ok r) :
    ∃ t et rs rf, checkWithMatchHead fc Γ src x error = .ok (t, et) ∧
      checkBlock fc ((x, ⟨t, .withOwner, false⟩) :: markDead Γ [src]) success = .ok rs ∧
      checkBlock fc (withMatchErrorEnv (markDead Γ [src]) error et) failure = .ok rf ∧
      join (rs.map (restrict (markDead Γ [src]))) (rf.map (restrict (markDead Γ [src]))) = .ok r := by
  simp only [checkStmt, except_bind_eq_ok] at h
  obtain ⟨⟨t, et⟩, hh, rs, hs, rf, hf, hj⟩ := h
  exact ⟨t, et, rs, rf, hh, hs, hf, hj⟩

/-- What `checkStmt` establishes of a map move step `mapTake x m k b`: its head and its body,
checked with `x : @V` a `with` owner over `Γ`. -/
theorem checkMapTake_ok {fc : FnCx} {Γ : Env} {x m : String} {k : Expr} {b : List Stmt}
    {r : Option Env} (h : checkStmt fc Γ (.mapTake x m k b) = .ok r) : ∃ vt rb,
      checkMapTakeHead fc Γ x m k = .ok vt ∧
      checkBlock fc ((x, ⟨.opt vt, .withOwner, false⟩) :: Γ) b = .ok rb ∧ r = rb.map (restrict Γ) := by
  simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at h
  obtain ⟨vt, hh, rb, hb, rfl⟩ := h
  exact ⟨vt, rb, hh, hb, rfl⟩

/-- What `checkMapClear` establishes. -/
theorem checkMapClear_ok {fc : FnCx} {Γ : Env} {m : String} {r : Option Env}
    (h : checkMapClear fc Γ m = .ok r) : ∃ vi kt vt, Γ.lookup m = some vi ∧ vi.dead = false ∧
      vi.ty = .map kt vt ∧ Env.lentFrom Γ m = false ∧ vi.role = .withOwner ∧
      relTyOk fc.prog vi.ty = true ∧ kt.hasHandle = false ∧ r = some Γ := by
  unfold checkMapClear at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨vi, hlv, h⟩ := h
  obtain ⟨hl, hd⟩ := lookupVar_ok hlv
  split at h
  · rename_i kt vt hty
    split at h
    · rename_i hc'
      simp only [except_pure_eq_ok] at h
      subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc'
      exact ⟨vi, kt, vt, hl, hd, hty, hc'.1.1.1, hc'.1.1.2, hc'.1.2, hc'.2, rfl⟩
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- What `checkMapRelease` establishes. -/
theorem checkMapRelease_ok {fc : FnCx} {Γ : Env} {m : String} {k : Expr} {r : Option Env}
    (h : checkMapRelease fc Γ m k = .ok r) : ∃ vi kt vt, Γ.lookup m = some vi ∧ vi.dead = false ∧
      vi.ty = .map kt vt ∧ Env.lentFrom Γ m = false ∧ vi.role = .withOwner ∧
      relTyOk fc.prog vi.ty = true ∧ kt.hasHandle = false ∧ check fc Γ false k kt = .ok () ∧ r = some Γ := by
  unfold checkMapRelease at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨vi, hlv, h⟩ := h
  obtain ⟨hl, hd⟩ := lookupVar_ok hlv
  split at h
  · rename_i kt vt hty
    split at h
    · rename_i hc'
      simp only [except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨u2, hk, rfl⟩ := h
      cases u2
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc'
      exact ⟨vi, kt, vt, hl, hd, hty, hc'.1.1.1, hc'.1.1.2, hc'.1.2, hc'.2, hk, rfl⟩
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

section ops
variable {K : Kills} {Γ Γ' : Env}

theorem ext_markDead {L : List String} (h : Ext K Γ Γ') (hL : ∀ x ∈ L, x ∈ K.lent) :
    Ext K Γ (markDead Γ' L) := by
  unfold markDead
  refine Ext.map' h fun p q _ hr => ?_
  obtain ⟨y, vi⟩ := q
  dsimp only
  split
  · rename_i hy
    obtain ⟨n, t, r, _⟩ := hr
    refine ⟨n, t, r, fun _ _ => .inr (.inl ?_)⟩
    simp only at n
    rw [← n]; exact hL y (by simpa using hy)
  · exact hr

theorem ext_killPositions {xs : List String} (h : Ext K Γ Γ') (hnd : NDE Γ') (hxs : ∀ x ∈ xs, x ∈ K.lc) :
    Ext K Γ (killPositions Γ' xs) := by
  unfold killPositions markDead
  refine Ext.map' h fun p q hq hr => ?_
  obtain ⟨y, vi⟩ := q
  dsimp only
  split
  · rename_i hy
    obtain ⟨n, t, r, _⟩ := hr
    refine ⟨n, t, r, fun _ _ => .inl ?_⟩
    have hy : y ∈ xs.flatMap (positionsOf Γ') := by simpa using hy
    obtain ⟨x0, hx0, hy⟩ := List.mem_flatMap.mp hy
    unfold positionsOf at hy
    obtain ⟨⟨y', vi0⟩, hm, hp⟩ := List.mem_filterMap.mp hy
    dsimp only at hp
    split at hp
    · rename_i hpl
      cases hp
      have := hnd.eq_of_mem hm hq
      subst this
      exact ⟨x0, by rw [← t]; simpa using hpl, hxs x0 hx0⟩
    · cases hp
  · exact hr

theorem ext_revive {x : String} (h : Ext K Γ Γ') :
    Ext K Γ (Γ'.modify x fun vi => { vi with dead := false }) := by
  unfold Env.modify
  refine Ext.map' h fun p q _ hr => ?_
  obtain ⟨y, vi⟩ := q
  dsimp only
  split
  · obtain ⟨n, t, r, _⟩ := hr
    exact ⟨n, t, r, fun hd => by simp at hd⟩
  · exact hr

theorem ext_release {x : String} {vi : VarInfo} (h : Ext K Γ Γ') (hnd : NDE Γ') (hl : Γ'.lookup x = some vi)
    (hr : vi.role = .withOwner) (hK : x ∈ K.owners) :
    Ext K Γ (Γ'.modify x fun vi => { vi with dead := true }) := by
  unfold Env.modify
  refine Ext.map' h fun p q hq hrv => ?_
  obtain ⟨y, vi'⟩ := q
  dsimp only
  split
  · rename_i hy
    have hy : y = x := by simpa using hy
    subst hy
    have := hnd.eq_of_mem hq (List.lookup_mem' hl)
    subst this
    obtain ⟨n, t, r, _⟩ := hrv
    exact ⟨n, t, r, fun _ _ => .inr (.inr ⟨by simp only at n; rw [← n]; exact hK, by rw [← r]; exact hr⟩)⟩
  · exact hrv

/-- Owners moved (by a `with` initialiser) die; each is a touched owner. -/
theorem ext_markOwners {L : List String} (h : Ext K Γ Γ') (hnd : NDE Γ')
    (hL : ∀ x ∈ L, (∃ vi, Γ'.lookup x = some vi ∧ vi.role = .withOwner) ∧ x ∈ K.owners) :
    Ext K Γ (markDead Γ' L) := by
  unfold markDead
  refine Ext.map' h fun p q hq hrv => ?_
  obtain ⟨y, vi'⟩ := q
  dsimp only
  split
  · rename_i hy
    obtain ⟨⟨vi, hl, hr⟩, hK⟩ := hL y (by simpa using hy)
    have := hnd.eq_of_mem hq (List.lookup_mem' hl)
    subst this
    obtain ⟨n, t, r, _⟩ := hrv
    exact ⟨n, t, r, fun _ _ => .inr (.inr ⟨by simp only at n; rw [← n]; exact hK, by rw [← r]; exact hr⟩)⟩
  · exact hrv

/-- Leaving a scope: the outer bindings, related. -/
theorem ext_restrict (h : Ext K Γ Γ') : All2 (RV K) Γ (restrict Γ Γ') := by
  obtain ⟨fr, m, rfl, a⟩ := h
  have hl := All2.length' a
  unfold restrict
  have : (fr ++ m).length - Γ.length = fr.length := by simp [hl]
  rw [this, List.drop_left]
  exact a

theorem NDE.drop {Γ : Env} (h : NDE Γ) (k : Nat) : NDE (Γ.drop k) := by
  unfold NDE at *
  rw [List.map_drop]
  exact h.sublist (List.drop_sublist _ _)

end ops

/-! ## Joins -/

theorem All2.rv_names {K : Kills} : ∀ {Γ m : Env}, All2 (RV K) Γ m → m.map Prod.fst = Γ.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons r rs => by simp [r.1, All2.rv_names rs]

theorem join_zip {K : Kills} : ∀ {Γ a b j : Env}, All2 (RV K) Γ a → All2 (RV K) Γ b →
    (a.zip b).mapM (fun ((x, va), (_, vb)) => match va.role with
      | .withOwner | .moveOwner =>
          if va.dead == vb.dead then pure (x, va)
          else fail s!"{x} is released or moved on one path only"
      | _ => pure (x, { va with dead := va.dead || vb.dead })) = .ok j → All2 (RV K) Γ j
  | _, _, _, j, .nil, .nil, h => by
      simp only [List.zip_nil_left, List.mapM_nil, except_pure_eq_ok] at h; subst h; exact .nil
  | _, _, _, j, .cons (a := g) (b := pa) ra rsa, .cons (b := pb) rb rsb, h => by
      obtain ⟨x, va⟩ := pa
      obtain ⟨y, vb⟩ := pb
      simp only [List.zip_cons_cons, List.mapM_cons, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨q, hq, js, hjs, rfl⟩ := h
      refine .cons ?_ (join_zip rsa rsb hjs)
      obtain ⟨na, ta, roa, da⟩ := ra
      obtain ⟨nb, tb, rob, db⟩ := rb
      split at hq
      rotate_left 2
      · simp only [except_pure_eq_ok] at hq
        subst hq
        refine ⟨na, ta, roa, fun hd hp => ?_⟩
        simp only [Bool.or_eq_true] at hd
        rcases hd with hd | hd
        · exact da hd hp
        · exact db hd hp
      all_goals
        split at hq
        · simp only [except_pure_eq_ok] at hq; subst hq; exact ⟨na, ta, roa, da⟩
        · simp at hq

theorem join_ok {K : Kills} {Γ : Env} {a b o : Option Env} (h : join a b = .ok o)
    (ha : ∀ g, a = some g → All2 (RV K) Γ g) (hb : ∀ g, b = some g → All2 (RV K) Γ g) :
    ∀ g, o = some g → All2 (RV K) Γ g := by
  intro g hg
  unfold join at h
  split at h
  · simp only [except_pure_eq_ok] at h; subst h; exact hb g hg
  · simp only [except_pure_eq_ok] at h; subst h; exact ha g hg
  · rename_i a' b'
    simp only [except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨j, hj, rfl⟩ := h
    cases hg
    exact join_zip (ha a' rfl) (hb b' rfl) hj

theorem foldl_join {K : Kills} {Γ : Env} : ∀ (rs : List (Option Env)) (acc o : Option Env),
    (∀ g, acc = some g → All2 (RV K) Γ g) → (∀ r ∈ rs, ∀ g, r = some g → All2 (RV K) Γ g) →
    rs.foldlM join acc = .ok o → ∀ g, o = some g → All2 (RV K) Γ g
  | [], acc, o, ha, _, h => by
      simp only [List.foldlM_nil, except_pure_eq_ok] at h; subst h; exact ha
  | r :: rs, acc, o, ha, hr, h => by
      simp only [List.foldlM_cons, except_bind_eq_ok] at h
      obtain ⟨acc', hj, hrest⟩ := h
      exact foldl_join rs acc' o (join_ok hj ha (hr r (.head _))) (fun r' hr' => hr r' (.tail _ hr')) hrest

theorem joinAll_ok {K : Kills} {Γ : Env} {rs : List (Option Env)} {o : Option Env} (h : joinAll rs = .ok o)
    (hr : ∀ r ∈ rs, ∀ g, r = some g → All2 (RV K) Γ g) : ∀ g, o = some g → All2 (RV K) Γ g :=
  foldl_join rs none o (fun _ h => by cases h) hr h

/-- An environment extending one with a binding in front extends the rest. -/
theorem Ext.uncons {K : Kills} {p : String × VarInfo} {Γ Γ' : Env} (h : Ext K (p :: Γ) Γ') : Ext K Γ Γ' := by
  obtain ⟨fr, m, rfl, a⟩ := h
  match m, a with
  | q :: m', .cons _ rs => exact ⟨fr ++ [q], m', by simp, rs⟩

/-! ## What a block kills -/

theorem KSub.of_flat {b b' : List Stmt} {K : Kills} (h : ∀ s ∈ flattenBlock b, s ∈ flattenBlock b')
    (hK : KSub b' K) : KSub b K := by
  obtain ⟨h1, h2, h3, h4⟩ := hK
  refine ⟨fun x hx => h1 x ?_, fun x hx => h2 x ?_, fun x hx => h3 x ?_, fun x hx => h4 x ?_⟩
  · simp only [lengthChangedIn, List.mem_flatMap] at hx ⊢
    obtain ⟨s, hs, hx⟩ := hx; exact ⟨s, h s hs, hx⟩
  · simp only [tryLoanedIn, List.mem_flatMap] at hx ⊢
    obtain ⟨s, hs, hx⟩ := hx; exact ⟨s, h s hs, hx⟩
  · simp only [ownersTouched, List.mem_flatMap] at hx ⊢
    obtain ⟨s, hs, hx⟩ := hx; exact ⟨s, h s hs, hx⟩
  · simp only [loanedIn, List.mem_flatMap] at hx ⊢
    obtain ⟨s, hs, hx⟩ := hx; exact ⟨s, h s hs, hx⟩

section flat
variable {s' : Stmt}

theorem flat_cons_l {s : Stmt} {ss : List Stmt} (h : s' ∈ flattenBlock [s]) : s' ∈ flattenBlock (s :: ss) := by
  simp only [flattenBlock, List.append_nil] at h ⊢; exact List.mem_append_left _ h
theorem flat_cons_r {s : Stmt} {ss : List Stmt} (h : s' ∈ flattenBlock ss) : s' ∈ flattenBlock (s :: ss) := by
  simp only [flattenBlock] at ⊢; exact List.mem_append_right _ h
theorem flat_cond_t {c : Expr} {t f : List Stmt} (h : s' ∈ flattenBlock t) :
    s' ∈ flattenBlock [.cond c t f] := by simp [flattenBlock, Stmt.flatten, h]
theorem flat_cond_f {c : Expr} {t f : List Stmt} (h : s' ∈ flattenBlock f) :
    s' ∈ flattenBlock [.cond c t f] := by simp [flattenBlock, Stmt.flatten, h]
theorem flat_while {c : Expr} {invs : List Expr} {b : List Stmt} (h : s' ∈ flattenBlock b) :
    s' ∈ flattenBlock [.while c invs b] := by simp [flattenBlock, Stmt.flatten, h]
theorem flat_try_b {b : List Stmt} {hs : List (Catch × String × List Stmt)} (h : s' ∈ flattenBlock b) :
    s' ∈ flattenBlock [.try b hs] := by simp [flattenBlock, Stmt.flatten, h]
theorem flat_try_h {b hb : List Stmt} {hs : List (Catch × String × List Stmt)} {c : Catch} {x : String}
    (hm : (c, x, hb) ∈ hs) (h : s' ∈ flattenBlock hb) : s' ∈ flattenBlock [.try b hs] := by
  simp [flattenBlock, Stmt.flatten, flattenHandlers_mem hm s' h]
theorem flat_with {h' : String} {t : Ty} {e : Expr} {b : List Stmt} (h : s' ∈ flattenBlock b) :
    s' ∈ flattenBlock [.with h' t e b] := by simp [flattenBlock, Stmt.flatten, h]
theorem flat_arm {scr : Expr} {arms : List (Pat × List Stmt)} {p : Pat} {b : List Stmt}
    (hm : (p, b) ∈ arms) (h : s' ∈ flattenBlock b) : s' ∈ flattenBlock [.case scr arms] := by
  simp [flattenBlock, Stmt.flatten, flattenArms_mem hm s' h]

end flat

mutual
/-- Flattening is transitive: the statements nested in a nested statement are nested. -/
theorem Stmt.flatten_trans : ∀ (u : Stmt) {s t : Stmt}, s ∈ u.flatten → t ∈ s.flatten → t ∈ u.flatten
  | .cond c tb fb, s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_cons, List.mem_append] at hs ⊢
      rcases hs with rfl | hs | hs
      · simpa [Stmt.flatten] using ht
      · exact .inr (.inl (flattenBlock_trans tb hs ht))
      · exact .inr (.inr (flattenBlock_trans fb hs ht))
  | .case scr arms, s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_cons] at hs ⊢
      rcases hs with rfl | hs
      · simpa [Stmt.flatten] using ht
      · exact .inr (flattenArms_trans arms hs ht)
  | .while c invs body, s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_cons] at hs ⊢
      rcases hs with rfl | hs
      · simpa [Stmt.flatten] using ht
      · exact .inr (flattenBlock_trans body hs ht)
  | .try body hs', s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_cons, List.mem_append] at hs ⊢
      rcases hs with rfl | hs | hs
      · simpa [Stmt.flatten] using ht
      · exact .inr (.inl (flattenBlock_trans body hs ht))
      · exact .inr (.inr (flattenHandlers_trans hs' hs ht))
  | .with h ty e body, s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_cons] at hs ⊢
      rcases hs with rfl | hs
      · simpa [Stmt.flatten] using ht
      · exact .inr (flattenBlock_trans body hs ht)
  | .withMatch src x success error failure, s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_cons, List.mem_append] at hs ⊢
      rcases hs with rfl | hs | hs
      · simpa [Stmt.flatten] using ht
      · exact .inr (.inl (flattenBlock_trans success hs ht))
      · exact .inr (.inr (flattenBlock_trans failure hs ht))
  | .mapTake x m k body, s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_cons] at hs ⊢
      rcases hs with rfl | hs
      · simpa [Stmt.flatten] using ht
      · exact .inr (flattenBlock_trans body hs ht)
  | .opaqueBlock body, s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_cons] at hs ⊢
      rcases hs with rfl | hs
      · simpa [Stmt.flatten] using ht
      · exact .inr (flattenBlock_trans body hs ht)
  | .opaque .., s, t, hs, ht
  | .decl _ _ _, s, t, hs, ht | .assign _ _, s, t, hs, ht | .loanCall _ _, s, t, hs, ht
  | .exit, s, t, hs, ht | .next, s, t, hs, ht | .ret _, s, t, hs, ht | .panic .., s, t, hs, ht | .raise _, s, t, hs, ht
  | .move _ _, s, t, hs, ht | .release _, s, t, hs, ht
  | .mapRelease _ _, s, t, hs, ht | .mapPut _ _ _, s, t, hs, ht | .mapMerge _ _ _, s, t, hs, ht
  | .mapClear _, s, t, hs, ht => by
      simp only [Stmt.flatten, List.mem_singleton] at hs; subst hs; exact ht

theorem flattenBlock_trans : ∀ (b : List Stmt) {s t : Stmt}, s ∈ flattenBlock b → t ∈ s.flatten →
    t ∈ flattenBlock b
  | [], _, _, hs, _ => by simp [flattenBlock] at hs
  | u :: us, s, t, hs, ht => by
      simp only [flattenBlock, List.mem_append] at hs ⊢
      rcases hs with hs | hs
      · exact .inl (Stmt.flatten_trans u hs ht)
      · exact .inr (flattenBlock_trans us hs ht)

theorem flattenArms_trans : ∀ (arms : List (Pat × List Stmt)) {s t : Stmt}, s ∈ flattenArms arms →
    t ∈ s.flatten → t ∈ flattenArms arms
  | [], _, _, hs, _ => by simp [flattenArms] at hs
  | (_, b) :: as, s, t, hs, ht => by
      simp only [flattenArms, List.mem_append] at hs ⊢
      rcases hs with hs | hs
      · exact .inl (flattenBlock_trans b hs ht)
      · exact .inr (flattenArms_trans as hs ht)

theorem flattenHandlers_trans : ∀ (hs : List (Catch × String × List Stmt)) {s t : Stmt},
    s ∈ flattenHandlers hs → t ∈ s.flatten → t ∈ flattenHandlers hs
  | [], _, _, h, _ => by simp [flattenHandlers] at h
  | (_, _, b) :: rest, s, t, h, ht => by
      simp only [flattenHandlers, List.mem_append] at h ⊢
      rcases h with h | h
      · exact .inl (flattenBlock_trans b h ht)
      · exact .inr (flattenHandlers_trans rest h ht)
end

theorem flat_try_mem {b body : List Stmt} {hs : List (Catch × String × List Stmt)} {t : Stmt}
    (h : Stmt.try body hs ∈ flattenBlock b) (ht : t ∈ flattenBlock body) : t ∈ flattenBlock b :=
  flattenBlock_trans b h (by simp [Stmt.flatten, ht])

theorem tryLoaned_loaned {b : List Stmt} {x : String} (h : x ∈ tryLoanedIn b) : x ∈ loanedIn b := by
  simp only [tryLoanedIn, List.mem_flatMap] at h
  obtain ⟨s, hs, hx⟩ := h
  cases s with
  | «try» body hs' =>
      simp only [loanedIn, List.mem_flatMap] at hx ⊢
      obtain ⟨s', hs'', hx'⟩ := hx
      exact ⟨s', flat_try_mem hs hs'', hx'⟩
  | _ => simp at hx

theorem tryLoaned_try {body : List Stmt} {hs : List (Catch × String × List Stmt)} {x : String}
    (h : x ∈ loanedIn body) : x ∈ tryLoanedIn [.try body hs] := by
  simp only [tryLoanedIn, flattenBlock, Stmt.flatten, List.append_nil, List.flatMap_cons, List.mem_append]
  exact .inl h

theorem KSub.pan {b : List Stmt} {K : Kills} (h : KSub b K) : KSub b K.pan :=
  ⟨h.1, fun x hx => h.2.2.2 x (tryLoaned_loaned hx), h.2.2.1, h.2.2.2⟩


/-- What `declRole` checked: the position type, and either a `plain` binding of a handle-free
type or a borrower of `declBorrow`'s source, checked in argument position. -/
theorem declRole_cases {fc : FnCx} {Γ : Env} {x : String} {t : Ty} {e : Expr} {r : Role}
    (h : declRole fc Γ x t e = .ok r) :
    checkPositionTy Γ s!"declaration of {x}" t = .ok () ∧
      ((r = .plain ∧ noHandle t s!"declaration of {x} (own a handle with `with`)" = .ok () ∧
          check fc Γ false e t = .ok ()) ∨
        (∃ src, r = .borrower src ∧ declBorrow Γ t e = some src ∧ check fc Γ true e t = .ok ())) := by
  unfold declRole at h
  split at h
  · rename_i src hs
    simp only [except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    exact ⟨by cases u1; exact h1, .inr ⟨src, rfl, hs, by cases u2; exact h2⟩⟩
  · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨u1, h1, u2, h2, u3, h3, rfl⟩ := h
    exact ⟨by cases u2; exact h2, .inl ⟨rfl, by cases u1; exact h1, by cases u3; exact h3⟩⟩

/-- What `assignOk` checked: a `plain` target, or a borrower advanced (`assignBorrow`). -/
theorem assignOk_cases {fc : FnCx} {Γ : Env} {x : String} {vi : VarInfo} {e : Expr} {u : Unit}
    (h : assignOk fc Γ x vi e = .ok u) :
    (vi.role = .plain ∧ check fc Γ false e vi.ty = .ok ()) ∨
      (assignBorrow Γ vi e = true ∧ check fc Γ true e vi.ty = .ok ()) := by
  unfold assignOk at h
  by_cases hb : assignBorrow Γ vi e = true
  · rw [if_pos hb] at h; exact .inr ⟨hb, by cases u; exact h⟩
  · rw [if_neg hb] at h
    by_cases hp : (vi.role == .plain) = true
    · have h' : check fc Γ false e vi.ty = .ok u := by simpa [hp] using h
      exact .inl ⟨by simpa using hp, by cases u; exact h'⟩
    · simp [hp, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem assignOk_role {fc : FnCx} {Γ : Env} {x : String} {vi : VarInfo} {e : Expr} {u : Unit}
    (h : assignOk fc Γ x vi e = .ok u) : vi.role = .plain ∨ ∃ src, vi.role = .borrower src := by
  rcases assignOk_cases h with ⟨hp, _⟩ | ⟨hb, _⟩
  · exact .inl hp
  · obtain ⟨src, _, _, _, hr, _⟩ := assignBorrow_true hb; exact .inr ⟨src, hr⟩

/-- An assigned binding is typed: `plain`, or a borrower iterator (`assignBorrow`). -/
theorem assignOk_typed {fc : FnCx} {Γ : Env} {x : String} {vi : VarInfo} {e : Expr} {u : Unit}
    (h : assignOk fc Γ x vi e = .ok u) : vi.typedB = true := by
  rcases assignOk_cases h with ⟨hp, _⟩ | ⟨hb, _⟩
  · simp [VarInfo.typedB, Role.typedRole, hp]
  · obtain ⟨src, _, _, _, hr, ht, _⟩ := assignBorrow_true hb
    simp [VarInfo.typedB, Role.typedRole, hr, ht, Ty.isIter]

theorem fresh_ok {Γ : Env} {x : String} {u : Unit} (h : fresh Γ x = .ok u) : Γ.lookup x = none := by
  unfold fresh Env.has at h
  split at h
  · simp at h
  · rename_i hx
    cases hl : Γ.lookup x with
    | none => rfl
    | some v => simp [hl] at hx

theorem fresh_ok1 {Γ : Env} {x : String} {u : Unit} (h : fresh Γ x = .ok u) :
    Γ.lookup x = none ∧ x ≠ "result" := by
  refine ⟨fresh_ok h, fun e => ?_⟩
  subst e
  unfold fresh at h
  split at h
  · simp at h
  · simp at h

theorem checkMapTakeHead_ok {fc : FnCx} {Γ : Env} {x m : String} {k : Expr} {vt : Ty}
    (h : checkMapTakeHead fc Γ x m k = .ok vt) : ∃ vi kt, Γ.lookup x = none ∧ x ≠ "result" ∧
      Γ.lookup m = some vi ∧ vi.dead = false ∧
      vi.ty = .map kt vt ∧ Env.lentFrom Γ m = false ∧ vi.role = .withOwner ∧
      relTyOk fc.prog vi.ty = true ∧ kt.hasHandle = false ∧ vt.hasHandle = true ∧
      relTyOk fc.prog (.opt vt) = true ∧ (Ty.opt vt).hasPosition = false ∧
      check fc Γ false k kt = .ok () := by
  unfold checkMapTakeHead at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨u, hfr, vi, hlv, h⟩ := h
  obtain ⟨hx, hxr⟩ := fresh_ok1 hfr
  obtain ⟨hl, hd⟩ := lookupVar_ok hlv
  split at h
  · rename_i kt vt' hty
    split at h
    · rename_i hc'
      split at h
      · rename_i hc2
        simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨u2, hk, rfl⟩ := h
        cases u2
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc' hc2
        exact ⟨vi, kt, hx, hxr, hl, hd, hty, hc'.1.1.1, hc'.1.1.2, hc'.1.2, hc'.2, hc2.1.1, hc2.1.2, hc2.2, hk⟩
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
    · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

/-- What `checkMapRelease` establishes. -/

theorem NDE.cons_fresh {Γ : Env} {x : String} {vi : VarInfo} (h : NDE Γ) (hx : Γ.lookup x = none) :
    NDE ((x, vi) :: Γ) := by
  unfold NDE at *
  refine List.nodup_cons.mpr ⟨fun hm => ?_, h⟩
  obtain ⟨⟨y, b⟩, hb, rfl⟩ := List.mem_map.mp hm
  have := List.lookup_isSome_of_mem' hb
  simp [hx] at this

theorem NDE.of_names {Γ m : Env} (h : NDE Γ) (hn : m.map Prod.fst = Γ.map Prod.fst) : NDE m := by
  unfold NDE at *; rw [hn]; exact h

theorem lookup_markDead (Γ : Env) (L : List String) (x : String) :
    (markDead Γ L).lookup x = (Γ.lookup x).map fun vi => if L.contains x then { vi with dead := true } else vi := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
      obtain ⟨y, vi⟩ := p
      unfold markDead at ih ⊢
      simp only [List.map_cons]
      by_cases hxy : x = y
      · subst hxy
        by_cases hL : L.contains x = true
        · simp only [hL, ↓reduceIte, List.lookup_cons, beq_self_eq_true, Option.map_some]
        · simp only [hL, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true, Option.map_some]
      · have h1 : (x == y) = false := by simpa using hxy
        by_cases hL : L.contains y = true
        · simp only [hL, ↓reduceIte, List.lookup_cons, h1]; exact ih
        · simp only [hL, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, h1]; exact ih

theorem markDead_lookup_none {Γ : Env} {L : List String} {x : String} (h : Γ.lookup x = none) :
    (markDead Γ L).lookup x = none := by
  rw [lookup_markDead, h]; rfl

theorem NDE.markDead {Γ : Env} (h : NDE Γ) (L : List String) : NDE (markDead Γ L) := by
  unfold Core.markDead; exact h.map fun _ => by dsimp only; split <;> rfl

/-- A name a `with` initialiser moves is a live owner named in transit position. -/
theorem mem_movedBy {Γ : Env} {t : Ty} {e : Expr} {x : String} (h : x ∈ movedBy Γ t e) :
    x ∈ withTransit t e ∧ ∃ vi, Γ.lookup x = some vi ∧ vi.role = .withOwner := by
  unfold movedBy at h
  obtain ⟨hx, hr⟩ := List.mem_filter.mp h
  refine ⟨hx, ?_⟩
  cases hl : Γ.lookup x with
  | none => simp [hl] at hr
  | some vi => exact ⟨vi, rfl, by simpa [hl] using hr⟩

/-- The outer bindings after a block, as one step of `Ext`. -/
theorem ext_of_restrict {K : Kills} {Γ g : Env} (h : Ext K Γ g) (hnd : NDE Γ) :
    Ext K Γ (restrict Γ g) ∧ NDE (restrict Γ g) :=
  ⟨⟨[], _, rfl, ext_restrict h⟩, hnd.of_names (All2.rv_names (ext_restrict h))⟩

/-! ## Every statement's environment extends the one before -/

def EM1 (fc : FnCx) (Γ : Env) (s : Stmt) : Prop :=
  ∀ K, KSub [s] K → NDE Γ → ∀ Γ', checkStmt fc Γ s = .ok (some Γ') → Ext K Γ Γ' ∧ NDE Γ'
def EM2 (fc : FnCx) (Γ : Env) (hs : List (Catch × String × List Stmt)) : Prop :=
  ∀ K, (∀ c x b, (c, x, b) ∈ hs → KSub b K) → NDE Γ → ∀ rs, checkHandlers fc Γ hs = .ok rs →
    ∀ r ∈ rs, ∀ g, r = some g → Ext K Γ g ∧ NDE g
def EM3 (fc : FnCx) (Γ : Env) (b : List Stmt) : Prop :=
  ∀ K, KSub b K → NDE Γ → ∀ Γ', checkBlock fc Γ b = .ok (some Γ') → Ext K Γ Γ' ∧ NDE Γ'
def EM4 (fc : FnCx) (Γ : Env) (scr : Ty) (br : Role) (arms : List (Pat × List Stmt)) : Prop :=
  ∀ K, (∀ p b, (p, b) ∈ arms → KSub b K) → NDE Γ → ∀ rs, checkArms fc Γ scr br arms = .ok rs →
    ∀ r ∈ rs, ∀ g, r = some g → Ext K Γ g ∧ NDE g

theorem mem_deadAtHead {Γ : Env} {body : List Stmt} {x : String} (h : x ∈ deadAtHead Γ body) :
    x ∈ tryLoanedIn body := by
  simp only [deadAtHead, loopCand, List.mem_filter] at h; exact h.1.1

theorem mem_deadAtExit {Γ : Env} {body : List Stmt} {x : String} (h : x ∈ deadAtExit Γ body) :
    x ∈ tryLoanedIn body := by
  simp only [deadAtExit, loopCand, List.mem_filter] at h; exact h.1.1

/-- A loop's head kills only what its body may: names lent in a `try`, positions of lists whose
length changes. -/
theorem ext_loopHead {K : Kills} {Γ : Env} {c : Expr} {invs : List Expr} {body : List Stmt}
    (hK : KSub [.while c invs body] K) (hnd : NDE Γ) :
    Ext K Γ (loopHead Γ body) ∧ NDE (loopHead Γ body) := by
  have hK' := KSub.of_flat (fun _ h => flat_while h) hK
  refine ⟨ext_killPositions (ext_markDead (Ext.refl K Γ) fun y hy => hK'.2.1 y (mem_deadAtHead hy))
    ?_ fun y hy => hK'.1 y hy, ?_⟩
  · exact hnd.map fun _ => by dsimp only; split <;> rfl
  · unfold loopHead killPositions markDead
    exact (hnd.map fun _ => by dsimp only; split <;> rfl).map fun _ => by dsimp only; split <;> rfl

/-- As `ext_loopHead`, after the loop. -/
theorem ext_loopExit {K : Kills} {Γ : Env} {c : Expr} {invs : List Expr} {body : List Stmt}
    (hK : KSub [.while c invs body] K) (hnd : NDE Γ) :
    Ext K Γ (loopExit Γ body) ∧ NDE (loopExit Γ body) := by
  obtain ⟨h1, h2⟩ := ext_loopHead hK hnd
  have hK' := KSub.of_flat (fun _ h => flat_while h) hK
  exact ⟨ext_markDead h1 fun y hy => hK'.2.1 y (mem_deadAtExit hy),
    by unfold loopExit markDead; exact h2.map fun _ => by dsimp only; split <;> rfl⟩

theorem check_ext_all :
    (∀ fc Γ s, EM1 fc Γ s) ∧ (∀ fc Γ hs, EM2 fc Γ hs) ∧ (∀ fc Γ b, EM3 fc Γ b) ∧
      (∀ fc Γ scr br arms, EM4 fc Γ scr br arms) := by
  apply checkStmt.mutual_induct (motive_1 := EM1) (motive_2 := EM2) (motive_3 := EM3) (motive_4 := EM4)
  -- decl
  · intro fc Γ x t e K hK hnd Γ' h
    simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok, Option.some.injEq] at h
    obtain ⟨_, hf, _, _, rfl⟩ := h
    have := fresh_ok hf
    exact ⟨Ext.cons _ (Ext.refl K Γ), hnd.cons_fresh this⟩
  -- assign
  · intro fc Γ x e vi hl K hK hnd Γ' h
    simp only [checkStmt, hl, except_bind_eq_ok, except_pure_eq_ok, Option.some.injEq] at h
    obtain ⟨_, _, h⟩ := h
    subst h
    have hr := ext_revive (K := K) (x := x) (Ext.refl K Γ)
    have hn : NDE (Γ.modify x fun vi => { vi with dead := false }) := hnd.map fun _ => by
      dsimp only; split <;> rfl
    split
    · exact ⟨hr, hn⟩
    · rename_i hk
      refine ⟨ext_killPositions hr hn fun y hy => hK.1 y ?_, ?_⟩
      · simp only [List.mem_singleton] at hy; subst hy
        simp [lengthChangedIn, flattenBlock, Stmt.flatten, hk]
      · unfold killPositions markDead; exact hn.map fun _ => by dsimp only; split <;> rfl
  · intro fc Γ x e hl K hK hnd Γ' h
    cases hx : Γ.lookup x with
    | none => simp [checkStmt, hx] at h
    | some vi => exact (hl vi hx).elim
  -- loanCall
  · intro fc Γ f args K hK hnd Γ' h
    simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    refine ⟨ext_killPositions (Ext.refl K Γ) hnd fun y hy => hK.1 y ?_, ?_⟩
    · obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hy
      cases a with
      | loan z =>
          simp only [Option.some.injEq] at he; subst he
          simp only [lengthChangedIn, flattenBlock, Stmt.flatten, List.append_nil, List.flatMap_cons,
            List.flatMap_nil, List.mem_filterMap]
          exact ⟨_, ha, rfl⟩
      | value _ => simp at he
    · unfold killPositions markDead; exact hnd.map fun _ => by dsimp only; split <;> rfl
  -- cond
  · intro fc Γ c t f iht ihf K hK hnd Γ' h
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨_, _, rt, hrt, rf, hrf, hj⟩ := h
    have ht : ∀ g, rt.map (restrict Γ) = some g → All2 (RV K) Γ g := by
      intro g hg
      cases rt with
      | none => cases hg
      | some r =>
          cases hg
          exact ext_restrict (iht K (KSub.of_flat (fun _ h => flat_cond_t h) hK) hnd r hrt).1
    have hf : ∀ g, rf.map (restrict Γ) = some g → All2 (RV K) Γ g := by
      intro g hg
      cases rf with
      | none => cases hg
      | some r =>
          cases hg
          exact ext_restrict (ihf K (KSub.of_flat (fun _ h => flat_cond_f h) hK) hnd r hrf).1
    have := join_ok hj ht hf Γ' rfl
    exact ⟨⟨[], _, rfl, this⟩, hnd.of_names (All2.rv_names this)⟩
  -- case
  · intro fc Γ scr arms iha K hK hnd Γ' h
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨st, _, _, _, rs, hrs, hj⟩ := h
    have harms := iha st K (fun p b hm => KSub.of_flat (fun _ h => flat_arm hm h) hK) hnd rs hrs
    have := joinAll_ok hj (Γ := Γ) (K := K) (by
      intro r hr g hg
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      cases r0 with
      | none => cases hg
      | some g0 => cases hg; exact ext_restrict (harms _ hr0 g0 rfl).1) Γ' rfl
    exact ⟨⟨[], _, rfl, this⟩, hnd.of_names (All2.rv_names this)⟩
  -- while
  · intro fc Γ c invs body _ K hK hnd Γ' h
    simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    exact ext_loopExit hK hnd
  -- exit, next
  all_goals first
    | (intro fc Γ hd K hK hnd Γ' h; simp [checkStmt, hd] at h; done)
    | (intro fc Γ hd K hK hnd Γ' h; simp only [checkStmt, hd] at h; cases atJump_none h; done)
    | skip
  -- ret
  · intro fc Γ e hr K hK hnd Γ' h; simp [checkStmt, hr] at h
  · intro fc Γ e t hr K hK hnd Γ' h
    simp only [checkStmt, hr, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h; cases h
  -- panic
  · intro fc Γ e pr site K hK hnd Γ' h
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    repeat' split at h
    all_goals simp_all [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  -- raise
  · intro fc Γ g K hK hnd Γ' h
    simp [checkStmt, pure, Except.pure] at h
  -- try
  · intro fc Γ body handlers ihb ihh K hK hnd Γ' h
    simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, _, rb, hrb, rh, hrh, r, hj, hres⟩ := h
    have hKb := KSub.of_flat (fun _ h => flat_try_b h) hK
    have hnm : NDE (markDead Γ (loanedIn body)) := hnd.map fun _ => by dsimp only; split <;> rfl
    have hh : Ext K Γ (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) :=
      ext_killPositions (ext_markDead (Ext.refl K Γ) fun x hx => hK.2.1 x (tryLoaned_try hx)) hnm hKb.1
    have hnh : NDE (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) := by
      unfold killPositions markDead; exact hnm.map fun _ => by dsimp only; split <;> rfl
    have hrh' := ihh K (fun c x b hm => KSub.of_flat (fun _ h => flat_try_h hm h) hK) hnh rh hrh
    have hg := joinAll_ok hj (Γ := Γ) (K := K) (by
      intro r0 hr0 g hg
      rcases List.mem_cons.mp hr0 with rfl | hr0
      · cases rb with
        | none => cases hg
        | some g0 => cases hg; exact ext_restrict (ihb K hKb hnd g0 hrb).1
      · obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hr0
        cases r1 with
        | none => cases hg
        | some g1 => cases hg; exact ext_restrict (hh.trans (hrh' _ hr1 g1 rfl).1))
    cases r with
    | none => cases hres
    | some g =>
        cases hres
        have ha := hg g rfl
        refine ⟨ext_markDead ⟨[], g, rfl, ha⟩ fun x hx => hK.2.1 x (tryLoaned_try hx), ?_⟩
        exact (hnd.of_names (All2.rv_names ha)).map fun _ => by dsimp only; split <;> rfl
  -- with
  · intro fc Γ hn t e body ihb K hK hnd Γ' h
    obtain ⟨_, rb, hf, _, _, _, hrb, hres⟩ := checkWith_ok h
    have hm : Ext K Γ (markDead Γ (movedBy Γ t e)) := ext_markOwners (Ext.refl K Γ) hnd fun x hx => by
      obtain ⟨ht, hvi⟩ := mem_movedBy hx
      exact ⟨hvi, hK.2.2.1 x (by simp [ownersTouched, flattenBlock, Stmt.flatten, ht])⟩
    have hndm := hnd.markDead (movedBy Γ t e)
    cases rb with
    | none => cases hres
    | some g =>
        cases hres
        have := ihb K (KSub.of_flat (fun _ h => flat_with h) hK)
          (hndm.cons_fresh (markDead_lookup_none (fresh_ok hf))) g hrb
        obtain ⟨e1, n1⟩ := ext_of_restrict this.1.uncons hndm
        exact ⟨hm.trans e1, n1⟩
  -- move
  · intro fc Γ dst src K hK hnd Γ' h; simp [checkStmt] at h
  -- release
  · intro fc Γ hn K hK hnd Γ' h
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨vi, hlv, h⟩ := h
    obtain ⟨hl, _⟩ := lookupVar_ok hlv
    split at h
    rotate_left
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    rename_i hrb
    have hr : vi.role = .withOwner := by simp only [Bool.and_eq_true, beq_iff_eq] at hrb; exact hrb.1.1.2
    simp [pure, Except.pure] at h
    subst h
    refine ⟨ext_release (Ext.refl K Γ) hnd hl hr (hK.2.2.1 _ (by simp [ownersTouched, flattenBlock, Stmt.flatten])), ?_⟩
    exact hnd.map fun _ => by dsimp only; split <;> rfl
  -- mapRelease, mapTake
  · intro fc Γ m k K _ hnd Γ' h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := checkMapRelease_ok (fc := fc) (k := k) (m := m)
      (by rw [checkStmt] at h; exact h)
    cases h; exact ⟨Ext.refl K Γ, hnd⟩
  -- mapClear
  · intro fc Γ m K _ hnd Γ' h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := checkMapClear_ok (fc := fc) (m := m)
      (by rw [checkStmt] at h; exact h)
    cases h; exact ⟨Ext.refl K Γ, hnd⟩
  -- mapPut: `x` was moved, so it is dead (as a release)
  · intro fc Γ m k x K hK hnd Γ' h
    obtain ⟨_, _, _, vx, _, _, _, _, _, _, _, _, hlx, _, _, _, hrx, _, _, h⟩ := checkMapPut_ok (checkStmt_mapPut_ok h)
    cases h
    refine ⟨ext_release (Ext.refl K Γ) hnd hlx hrx (hK.2.2.1 _ (by simp [ownersTouched, flattenBlock, Stmt.flatten])), ?_⟩
    exact hnd.map fun _ => by dsimp only; split <;> rfl
  -- mapMerge: `b` was consumed, so it is dead (as a release)
  · intro fc Γ a b f K hK hnd Γ' h
    obtain ⟨_, _, _, vb, _, _, _, _, _, _, _, _, _, hlb, _, _, _, hrb, _, _, _, h⟩ :=
      checkMapMerge_ok (checkStmt_mapMerge_ok h)
    cases h
    refine ⟨ext_release (Ext.refl K Γ) hnd hlb hrb (hK.2.2.1 _ (by simp [ownersTouched, flattenBlock, Stmt.flatten])), ?_⟩
    exact hnd.map fun _ => by dsimp only; split <;> rfl
  -- consuming match
  · intro fc Γ src x ts error fs iht ihf K hK hnd Γ' h
    obtain ⟨a, et, rs, rf, hh, hs, hf, hj⟩ := checkWithMatch_ok h
    obtain ⟨vi, hl, _, hr, _, hx, _, _, _, _, he⟩ := checkWithMatchHead_ok hh
    let Γm := markDead Γ [src]
    have hm : Ext K Γ Γm := ext_markOwners (Ext.refl K Γ) hnd fun y hy => by
      simp only [List.mem_singleton] at hy; subst y
      exact ⟨⟨vi, hl, hr⟩, hK.2.2.1 src (by simp [ownersTouched, flattenBlock, Stmt.flatten])⟩
    have hndm : NDE Γm := hnd.markDead [src]
    have hKs : KSub ts K := KSub.of_flat (fun _ hs => by simp [flattenBlock, Stmt.flatten, hs]) hK
    have hKf : KSub fs K := KSub.of_flat (fun _ hf => by simp [flattenBlock, Stmt.flatten, hf]) hK
    have hst : ∀ g, rs.map (restrict Γm) = some g → All2 (RV K) Γm g := by
      intro g hg
      cases rs with
      | none => cases hg
      | some r =>
        cases hg
        exact ext_restrict (iht a K hKs (hndm.cons_fresh
          (markDead_lookup_none (fresh_ok hx))) r hs).1.uncons
    have hft : ∀ g, rf.map (restrict Γm) = some g → All2 (RV K) Γm g := by
      intro g hg
      cases rf with
      | none => cases hg
      | some r =>
        cases hg
        cases error <;> cases et <;> simp only [withMatchErrorEnv] at hf
        · exact ext_restrict (ihf none K hKf hndm r hf).1
        · cases he
        · cases he
        · exact ext_restrict (ihf (some _) K hKf
            (hndm.cons_fresh (markDead_lookup_none (fresh_ok he.1))) r hf).1.uncons
    have hj' := join_ok hj hst hft Γ' rfl
    exact ⟨hm.trans ⟨[], _, rfl, hj'⟩, hndm.of_names (All2.rv_names hj')⟩
  · intro fc Γ x m k b ihb K hK hnd Γ' h
    obtain ⟨vt, rb, hh, hrb, hres⟩ := checkMapTake_ok h
    obtain ⟨_, _, hx, _⟩ := checkMapTakeHead_ok hh
    cases rb with
    | none => cases hres
    | some g =>
        cases hres
        have := ihb vt K (KSub.of_flat (fun _ h => by simp [flattenBlock, Stmt.flatten, h]) hK)
          (hnd.cons_fresh hx) g hrb
        exact ext_of_restrict this.1.uncons hnd
  -- proof-mode statements (finding #910): `Check` rejects them
  · intro fc Γ es as w K hK hnd Γ' h; simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at h
  · intro fc Γ b K hK hnd Γ' h; simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at h
  -- blocks
  · intro fc Γ K _ hnd Γ' h
    simp only [checkBlock, except_pure_eq_ok, Option.some.injEq] at h
    subst h; exact ⟨Ext.refl K Γ, hnd⟩
  all_goals try
    (intro fc Γ dst src r rest _ K _ hnd Γ' h
     simp only [checkBlock] at h
     revert h
     cases fresh Γ dst <;> cases lookupVar Γ src <;>
       simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] <;>
       (repeat' split) <;> simp_all
     done)
  · intro fc Γ s rest hnm ihs ihr K hK hnd Γ' h
    rw [checkBlock] at h
    · simp only [except_bind_eq_ok] at h
      obtain ⟨r1, h1, h⟩ := h
      cases r1 with
      | none =>
          simp only at h
          split at h <;> simp [fail, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
      | some Γ1 =>
          simp only at h
          obtain ⟨e1, n1⟩ := ihs K (KSub.of_flat (fun _ h => flat_cons_l h) hK) hnd Γ1 h1
          obtain ⟨e2, n2⟩ := ihr Γ1 K (KSub.of_flat (fun _ h => flat_cons_r h) hK) n1 Γ' h
          exact ⟨e1.trans e2, n2⟩
    · exact hnm
  -- arms
  · intro fc Γ scr br K _ hnd rs h r hr
    simp only [checkArms, except_pure_eq_ok] at h; subst h; cases hr
  · intro fc Γ scr br p b as ihb iha K hK hnd rs h r hr g hg
    simp only [checkArms, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨pb, _, h⟩ := h
    have hKb : KSub b K := hK p b (.head _)
    obtain ⟨Γa, hext, hn, r0, hr0, rs', hrs', rfl⟩ : ∃ Γa, Ext K Γ Γa ∧ NDE Γa ∧ ∃ r0,
        checkBlock fc Γa b = .ok r0 ∧ ∃ rs', checkArms fc Γ scr br as = .ok rs' ∧ r0 :: rs' = rs := by
      split at h
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨_, hf, _, _, _, _, _, rfl, r0, hr0, rs', hrs', e⟩ := h
        exact ⟨_, Ext.cons _ (Ext.refl K Γ), hnd.cons_fresh (fresh_ok hf), r0, hr0, rs', hrs', e⟩
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨_, rfl, r0, hr0, rs', hrs', e⟩ := h
        exact ⟨Γ, Ext.refl K Γ, hnd, r0, hr0, rs', hrs', e⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨e, n⟩ := ihb Γa K hKb hn g (hg ▸ hr0)
      exact ⟨hext.trans e, n⟩
    · exact iha K (fun p' b' hm => hK p' b' (.tail _ hm)) hnd rs' hrs' r hr g hg
  -- handlers
  · intro fc Γ K _ hnd rs h r hr
    simp only [checkHandlers, except_pure_eq_ok] at h; subst h; cases hr
  · intro fc Γ c x b hs ihb ihh K hK hnd rs h r hr g hg
    simp only [checkHandlers, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, hf, t, _, r0, hr0, rs', hrs', rfl⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨e, n⟩ := ihb t K (hK c x b (.head _)) (hnd.cons_fresh (fresh_ok hf)) g (hg ▸ hr0)
      exact ⟨(Ext.cons _ (Ext.refl K Γ)).trans e, n⟩
    · exact ihh K (fun c' x' b' hm => hK c' x' b' (.tail _ hm)) hnd rs' hrs' r hr g hg

/-- **A statement's environment extends the one before it.** -/
theorem check_ext {fc : FnCx} {Γ Γ' : Env} {s : Stmt} {K : Kills} (hK : KSub [s] K) (hnd : NDE Γ)
    (h : checkStmt fc Γ s = .ok (some Γ')) : Ext K Γ Γ' ∧ NDE Γ' :=
  check_ext_all.1 fc Γ s K hK hnd Γ' h

/-- **A block's environment extends the one before it.** -/
theorem checkBlock_ext {fc : FnCx} {Γ Γ' : Env} {b : List Stmt} {K : Kills} (hK : KSub b K) (hnd : NDE Γ)
    (h : checkBlock fc Γ b = .ok (some Γ')) : Ext K Γ Γ' ∧ NDE Γ' :=
  check_ext_all.2.2.1 fc Γ b K hK hnd Γ' h

/-! ## Lookups through `Ext` -/

theorem All2.rv_lookup {K : Kills} : ∀ {Γ m : Env}, All2 (RV K) Γ m → ∀ {x : String} {vi : VarInfo},
    Γ.lookup x = some vi → ∃ vi', m.lookup x = some vi' ∧ RV K (x, vi) (x, vi')
  | _, _, .nil, _, _, h => by simp at h
  | (y, a) :: _, (y', b) :: _, .cons hv rs, x, vi, h => by
      obtain ⟨hn, ht, hr, hd⟩ := hv
      have hn : y' = y := hn
      subst y'
      simp only [List.lookup_cons] at h ⊢
      split at h
      · rename_i hx
        have hx : x = y := by simpa using hx
        subst hx; cases h
        exact ⟨b, by simp, rfl, ht, hr, hd⟩
      · exact All2.rv_lookup rs h

theorem lookup_append_none {x : String} : ∀ {f m : Env}, f.lookup x = none → (f ++ m).lookup x = m.lookup x
  | [], _, _ => rfl
  | (y, a) :: f, m, h => by
      simp only [List.lookup_cons, List.cons_append] at h ⊢
      split at h
      · cases h
      · exact lookup_append_none h

/-- A binding of `Γ`, later: found, with the same type and role. -/
theorem Ext.lookup {K : Kills} {Γ Γ' : Env} (h : Ext K Γ Γ') (hnd : NDE Γ') {x : String} {vi : VarInfo}
    (hx : Γ.lookup x = some vi) : ∃ vi', Γ'.lookup x = some vi' ∧ RV K (x, vi) (x, vi') := by
  obtain ⟨f, m, rfl, a⟩ := h
  obtain ⟨vi', hm, hr⟩ := a.rv_lookup hx
  refine ⟨vi', ?_, hr⟩
  rw [lookup_append_none, hm]
  -- `x` is a name of `m`, so not of `f`
  cases hf : f.lookup x with
  | none => rfl
  | some w =>
      exfalso
      unfold NDE at hnd
      rw [List.map_append] at hnd
      have h1 : x ∈ f.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) (List.lookup_mem' hf)
      have h2 : x ∈ m.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) (List.lookup_mem' hm)
      exact (List.nodup_append.mp hnd).2.2 x h1 x h2 rfl

/-! ## Lent variables -/

theorem forIn_ok {α : Type} {f : α → PUnit → C (ForInStep PUnit)}
    (hy : ∀ a r, f a ⟨⟩ = .ok r → r = .yield ⟨⟩) :
    ∀ {l : List α} {u : PUnit}, forIn l ⟨⟩ f = .ok u → ∀ a ∈ l, ∃ r, f a ⟨⟩ = .ok r
  | [], _, _, a, ha => by cases ha
  | b :: l, u, h, a, ha => by
      rw [List.forIn_cons] at h
      cases hr : f b ⟨⟩ with
      | error e => rw [hr] at h; cases h
      | ok r =>
          rw [hr] at h
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨r, hr⟩
          · rw [hy b r hr] at h
            exact forIn_ok hy h a ha

theorem mapM_ok_length {α β : Type} {g : α → C β} :
    ∀ {l : List α} {r : List β}, l.mapM g = .ok r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil, except_pure_eq_ok] at h; subst h; rfl
  | a :: l, r, h => by
      simp only [List.mapM_cons, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨b, _, bs, hbs, rfl⟩ := h
      simp [mapM_ok_length hbs]

theorem paramTys_length {fn : Fn} {sub : List (String × String)} {ts : List Ty}
    (h : paramTys fn sub = .ok ts) : ts.length = fn.params.length := by
  unfold paramTys at h
  exact mapM_ok_length h

theorem zip_getElem? {α β : Type} : ∀ {l1 : List α} {l2 : List β} {i : Nat} {a : α} {b : β},
    l1[i]? = some a → l2[i]? = some b → (l1.zip l2)[i]? = some (a, b)
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | x :: l1, y :: l2, 0, a, b, h1, h2 => by simp at h1 h2; subst h1; subst h2; simp
  | x :: l1, y :: l2, i + 1, a, b, h1, h2 => by
      simp only [List.getElem?_cons_succ] at h1 h2
      simp [zip_getElem? h1 h2]

/-- A lent binding is assignable, or, with `lendHandles` on, a `with` owner of handles
(`checkLoanRole`, #811). -/
theorem checkLoanRole_off {fn : Fn} {f : String} {Γ : Env} {x : String} {vi : VarInfo} {u : Unit}
    (h : checkLoanRole fn f Γ x vi = .ok u) :
    vi.role = .plain ∨ (vi.role = .withOwner ∧ vi.ty.hasHandle = true ∧ lendHandles = true) := by
  unfold checkLoanRole at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    right
    by_cases hr : (vi.role == Role.withOwner && !Γ.lentFrom x) = true
    · simp only [Bool.and_eq_true] at hr; exact ⟨beq_iff_eq.mp hr.1, hc.2, hc.1⟩
    · simp [hr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · left
    by_cases hr : (vi.role == Role.plain) = true
    · exact beq_iff_eq.mp hr
    · simp [hr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- A lent variable is assignable or a `with` owner (#811), and is no position (`checkLoanCall`). -/
theorem checkLoanCall_lent {fc : FnCx} {Γ : Env} {f : String} {args : List Arg} {u : Unit}
    (h : checkLoanCall fc Γ f args = .ok u) {x : String} (hx : Arg.loan x ∈ args) :
    ∃ vi, Γ.lookup x = some vi ∧ vi.dead = false ∧
      (vi.role = .plain ∨ (vi.role = .withOwner ∧ vi.ty.hasHandle = true ∧ lendHandles = true)) ∧
      vi.ty.hasPosition = false := by
  unfold checkLoanCall at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨fn, _, h⟩ := h
  split at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hlen
  simp only [except_bind_eq_ok] at h
  obtain ⟨ptys, hp, _, hfor, _⟩ := h
  have hlen : fn.params.length = args.length := by simpa using hlen
  have hpl := paramTys_length hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  have hlt : i < args.length := by
    by_cases hc : i < args.length
    · exact hc
    · rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  obtain ⟨p, hpi⟩ : ∃ p, fn.params[i]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨t, hti⟩ : ∃ t, ptys[i]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hm := List.mem_of_getElem? (zip_getElem? (zip_getElem? hpi hti) hi)
  obtain ⟨r, hb⟩ := forIn_ok (by
      intro a r h
      obtain ⟨⟨q, ty⟩, a⟩ := a
      cases a <;> simp only [bind, Except.bind] at h <;> (repeat' split at h) <;>
        simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h <;>
        exact h.symm) hfor _ hm
  · simp only at hb
    split at hb
    rotate_left
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
    simp only [except_bind_eq_ok] at hb
    obtain ⟨vi, hlv, hb⟩ := hb
    obtain ⟨hl, hd⟩ := lookupVar_ok hlv
    obtain ⟨_, hcr, hb⟩ := hb
    have hr := checkLoanRole_off hcr
    split at hb
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
    rename_i hpos
    exact ⟨vi, hl, hd, hr, by simpa using hpos⟩

/-! ## Assigned and lent names of the outer environment -/

/-- What `Check` saw of an assignment or loan inside a block, for the names of
`Γ`. -/
def Good (Γ : Env) (s : Stmt) : Prop :=
  ∀ x vi, Γ.lookup x = some vi →
    (∀ e, s = .assign x e → (vi.role = .plain ∨ ∃ src, vi.role = .borrower src) ∧ vi.typedB = true) ∧
    (∀ f args, s = .loanCall f args → Arg.loan x ∈ args →
      (vi.role = .plain ∨ vi.role = .withOwner) ∧ vi.ty.hasPosition = false) ∧
    -- the map release/move step rebinds only an owner (R-15-WITH-3)
    ((∀ k, s = .mapRelease x k → vi.role = .withOwner) ∧ (∀ y k b, s = .mapTake y x k b → vi.role = .withOwner) ∧
      (∀ k y, s = .mapPut x k y → vi.role = .withOwner) ∧
      -- the map merge step rebinds both its map owners (R-17-MAP-4)
      (∀ y f, s = .mapMerge x y f → vi.role = .withOwner) ∧ (∀ y f, s = .mapMerge y x f → vi.role = .withOwner) ∧
      -- the map clear step empties its map owner (R-15-WITH-28, #811)
      (s = .mapClear x → vi.role = .withOwner) ∧
      -- a proof-mode statement (finding #910) is never checked
      (∀ es as w, s = .opaque es as w → x ∈ as → False))

/-- `Γa` sees every binding of `Γ` with the same type and role. -/
def SeesTR (Γ Γa : Env) : Prop :=
  ∀ x vi, Γ.lookup x = some vi → ∃ vi', Γa.lookup x = some vi' ∧ vi'.ty = vi.ty ∧ vi'.role = vi.role

theorem Good.of_sees {Γ Γa : Env} {s : Stmt} (hs : SeesTR Γ Γa) (h : Good Γa s) : Good Γ s := by
  intro x vi hx
  obtain ⟨vi', h', ht, hr⟩ := hs x vi hx
  obtain ⟨h1, h2, h3⟩ := h x vi' h'
  exact ⟨fun e he => ⟨hr ▸ (h1 e he).1, (VarInfo.typedB_congr hr ht).symm.trans (h1 e he).2⟩, fun f args he hm => by
    obtain ⟨a, b⟩ := h2 f args he hm; exact ⟨hr ▸ a, ht ▸ b⟩,
    fun k hk => hr ▸ h3.1 k hk, fun y k hk => hr ▸ h3.2.1 y k hk, fun k y hk => hr ▸ h3.2.2.1 k y hk,
    fun y f hk => hr ▸ h3.2.2.2.1 y f hk, fun y f hk => hr ▸ h3.2.2.2.2.1 y f hk, fun hk => hr ▸ h3.2.2.2.2.2.1 hk,
    h3.2.2.2.2.2.2⟩

theorem SeesTR.trans {Γ Γ1 Γ2 : Env} (h1 : SeesTR Γ Γ1) (h2 : SeesTR Γ1 Γ2) : SeesTR Γ Γ2 := by
  intro x vi hx
  obtain ⟨v1, l1, t1, r1⟩ := h1 x vi hx
  obtain ⟨v2, l2, t2, r2⟩ := h2 x v1 l1
  exact ⟨v2, l2, t2.trans t1, r2.trans r1⟩

theorem SeesTR.cons_fresh {Γ : Env} {y : String} {w : VarInfo} (hy : Γ.lookup y = none) :
    SeesTR Γ ((y, w) :: Γ) := by
  intro x vi hx
  refine ⟨vi, ?_, rfl, rfl⟩
  simp only [List.lookup_cons]
  split
  · rename_i h
    have : x = y := by simpa using h
    subst this; rw [hy] at hx; cases hx
  · exact hx

/-- An environment mapped without touching types and roles. -/
theorem SeesTR.map {Γ : Env} {f : String × VarInfo → String × VarInfo}
    (hf : ∀ p, (f p).1 = p.1 ∧ (f p).2.ty = p.2.ty ∧ (f p).2.role = p.2.role) : SeesTR Γ (Γ.map f) := by
  intro x vi hx
  induction Γ with
  | nil => simp at hx
  | cons p Γ ih =>
      obtain ⟨y, a⟩ := p
      obtain ⟨n, t, r⟩ := hf (y, a)
      have hf' : f (y, a) = (y, (f (y, a)).2) := Prod.ext n rfl
      simp only [List.map_cons]
      rw [hf']
      simp only [List.lookup_cons] at hx ⊢
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true] at hx ⊢
        cases hx; exact ⟨_, rfl, t, r⟩
      · have hne : (x == y) = false := by simpa using hxy
        simp only [hne] at hx ⊢
        exact ih hx

theorem SeesTR.markDead {Γ : Env} {L : List String} : SeesTR Γ (markDead Γ L) :=
  SeesTR.map fun ⟨y, vi⟩ => by dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem SeesTR.killPositions {Γ : Env} {L : List String} : SeesTR Γ (killPositions Γ L) := SeesTR.markDead

theorem Ext.sees {K : Kills} {Γ Γ' : Env} (h : Ext K Γ Γ') (hnd : NDE Γ') : SeesTR Γ Γ' := by
  intro x vi hx
  obtain ⟨vi', h', _, ht, hr, _⟩ := h.lookup hnd hx
  exact ⟨vi', h', ht, hr⟩

theorem Good.trivial {Γ : Env} {s : Stmt} (h1 : ∀ x e, s ≠ .assign x e) (h2 : ∀ f args, s ≠ .loanCall f args)
    (h3 : ∀ m k, s ≠ .mapRelease m k) (h4 : ∀ y m k b, s ≠ .mapTake y m k b) (h5 : ∀ m k y, s ≠ .mapPut m k y)
    (h6 : ∀ a b f, s ≠ .mapMerge a b f) (h7 : ∀ m, s ≠ .mapClear m)
    (h8 : ∀ es as w, s ≠ .opaque es as w := by intro _ _ _ h; cases h) :
    Good Γ s := fun _ _ _ => ⟨fun e he => absurd he (h1 _ e), fun f args he _ => absurd he (h2 f args),
      fun k hk => absurd hk (h3 _ k), fun y k b hk => absurd hk (h4 y _ k b), fun k y hk => absurd hk (h5 _ k y),
      fun y f hk => absurd hk (h6 _ y f), fun y f hk => absurd hk (h6 y _ f), fun hk => absurd hk (h7 _),
      fun es as w hk _ => absurd hk (h8 es as w)⟩

def GM1 (fc : FnCx) (Γ : Env) (s : Stmt) : Prop :=
  NDE Γ → ∀ r, checkStmt fc Γ s = .ok r → ∀ s' ∈ flattenBlock [s], Good Γ s'
def GM2 (fc : FnCx) (Γ : Env) (hs : List (Catch × String × List Stmt)) : Prop :=
  NDE Γ → ∀ rs, checkHandlers fc Γ hs = .ok rs → ∀ c x b, (c, x, b) ∈ hs → ∀ s' ∈ flattenBlock b, Good Γ s'
def GM3 (fc : FnCx) (Γ : Env) (b : List Stmt) : Prop :=
  NDE Γ → ∀ r, checkBlock fc Γ b = .ok r → ∀ s' ∈ flattenBlock b, Good Γ s'
def GM4 (fc : FnCx) (Γ : Env) (scr : Ty) (br : Role) (arms : List (Pat × List Stmt)) : Prop :=
  NDE Γ → ∀ rs, checkArms fc Γ scr br arms = .ok rs → ∀ p b, (p, b) ∈ arms → ∀ s' ∈ flattenBlock b, Good Γ s'

/-- `flattenArms` collects the arms' statements. -/
theorem mem_flattenArms : ∀ {arms : List (Pat × List Stmt)} {s : Stmt}, s ∈ flattenArms arms →
    ∃ p b, (p, b) ∈ arms ∧ s ∈ flattenBlock b
  | [], _, h => by simp [flattenArms] at h
  | (p, b) :: arms, s, h => by
      simp only [flattenArms, List.mem_append] at h
      rcases h with h | h
      · exact ⟨p, b, .head _, h⟩
      · obtain ⟨p', b', hm, h⟩ := mem_flattenArms h; exact ⟨p', b', .tail _ hm, h⟩

theorem mem_flattenHandlers : ∀ {hs : List (Catch × String × List Stmt)} {s : Stmt},
    s ∈ flattenHandlers hs → ∃ c x b, (c, x, b) ∈ hs ∧ s ∈ flattenBlock b
  | [], _, h => by simp [flattenHandlers] at h
  | (c, x, b) :: hs, s, h => by
      simp only [flattenHandlers, List.mem_append] at h
      rcases h with h | h
      · exact ⟨c, x, b, .head _, h⟩
      · obtain ⟨c', x', b', hm, h⟩ := mem_flattenHandlers h; exact ⟨c', x', b', .tail _ hm, h⟩

macro "good_triv" : tactic => `(tactic| exact Good.trivial (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ h => by cases h))

theorem check_good_all :
    (∀ fc Γ s, GM1 fc Γ s) ∧ (∀ fc Γ hs, GM2 fc Γ hs) ∧ (∀ fc Γ b, GM3 fc Γ b) ∧
      (∀ fc Γ scr br arms, GM4 fc Γ scr br arms) := by
  apply checkStmt.mutual_induct (motive_1 := GM1) (motive_2 := GM2) (motive_3 := GM3) (motive_4 := GM4)
  -- decl
  · intro fc Γ x t e _ r _ s' hs'; simp [flattenBlock, Stmt.flatten] at hs'; subst hs'; good_triv
  -- assign
  · intro fc Γ x e vi hl _ r h s' hs'
    simp [flattenBlock, Stmt.flatten] at hs'; subst hs'
    intro y vy hy
    refine ⟨fun e' he => ?_, fun _ _ he => (by cases he), fun _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun h => (by cases h), fun _ _ _ h => (by cases h)⟩
    cases he; rw [hl] at hy; cases hy
    simp only [checkStmt, hl, except_bind_eq_ok] at h
    obtain ⟨_, ha, _⟩ := h
    exact ⟨assignOk_role ha, assignOk_typed ha⟩
  · intro fc Γ x e hl _ r h
    cases hx : Γ.lookup x with
    | none => simp [checkStmt, hx] at h
    | some vi => exact (hl vi hx).elim
  -- loanCall
  · intro fc Γ f args _ r h s' hs'
    simp [flattenBlock, Stmt.flatten] at hs'; subst hs'
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨_, hc, _⟩ := h
    intro y vy hy
    refine ⟨fun _ he => (by cases he), fun f' args' he hm => ?_, fun _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun h => (by cases h), fun _ _ _ h => (by cases h)⟩
    cases he
    obtain ⟨vi, hl, _, hr, hp⟩ := checkLoanCall_lent hc hm
    rw [hl] at hy; cases hy; exact ⟨hr.imp id And.left, hp⟩
  -- cond
  · intro fc Γ c t f iht ihf hnd r h s' hs'
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨_, _, rt, hrt, rf, hrf, _⟩ := h
    simp only [flattenBlock, Stmt.flatten, List.append_nil, List.mem_cons, List.mem_append] at hs'
    rcases hs' with rfl | hs' | hs'
    · good_triv
    · exact iht hnd rt hrt s' hs'
    · exact ihf hnd rf hrf s' hs'
  -- case
  · intro fc Γ scr arms iha hnd r h s' hs'
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨st, _, _, _, rs, hrs, _⟩ := h
    simp only [flattenBlock, Stmt.flatten, List.append_nil, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · good_triv
    · obtain ⟨p, b, hm, hs'⟩ := mem_flattenArms hs'
      exact iha st hnd rs hrs p b hm s' hs'
  -- while
  · intro fc Γ c invs body ihb hnd r h s' hs'
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨_, _, _, _, _, _, rb, hrb, _⟩ := h
    simp only [flattenBlock, Stmt.flatten, List.append_nil, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · good_triv
    · have hnd' : NDE (loopHead Γ body) := by
        unfold loopHead killPositions markDead
        exact (hnd.map fun _ => by dsimp only; split <;> rfl).map fun _ => by dsimp only; split <;> rfl
      exact (ihb hnd' rb hrb s' hs').of_sees (SeesTR.markDead.trans SeesTR.killPositions)
  -- exit, next, ret, panic, raise
  iterate 8
    · intros
      unfold GM1
      intro _ _ _ s' hs'
      simp [flattenBlock, Stmt.flatten] at hs'
      subst hs'; good_triv
  -- try
  · intro fc Γ body handlers ihb ihh hnd r h s' hs'
    simp only [checkStmt, except_bind_eq_ok] at h
    obtain ⟨_, _, rb, hrb, rh, hrh, _⟩ := h
    simp only [flattenBlock, Stmt.flatten, List.append_nil, List.mem_cons, List.mem_append] at hs'
    rcases hs' with rfl | hs' | hs'
    · good_triv
    · exact ihb hnd rb hrb s' hs'
    · obtain ⟨c, x, b, hm, hs'⟩ := mem_flattenHandlers hs'
      have hnh : NDE (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) := by
        unfold killPositions markDead
        exact (hnd.map fun _ => by dsimp only; split <;> rfl).map fun _ => by dsimp only; split <;> rfl
      exact (ihh hnh rh hrh c x b hm s' hs').of_sees (SeesTR.markDead.trans SeesTR.killPositions)
  -- with
  · intro fc Γ hn t e body ihb hnd r h s' hs'
    simp only [flattenBlock, Stmt.flatten, List.append_nil, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · good_triv
    · obtain ⟨_, rb, hf, _, _, _, hrb, _⟩ := checkWith_ok h
      have hndm := hnd.markDead (movedBy Γ t e)
      have hfr := markDead_lookup_none (L := movedBy Γ t e) (fresh_ok hf)
      exact (ihb (hndm.cons_fresh hfr) rb hrb s' hs').of_sees (SeesTR.markDead.trans (SeesTR.cons_fresh hfr))
  -- move, release
  iterate 2
    · intros
      unfold GM1
      intro _ _ _ s' hs'
      simp [flattenBlock, Stmt.flatten] at hs'
      subst hs'; good_triv
  -- mapRelease, mapTake
  · intro fc Γ m k _ r h s' hs'
    obtain ⟨vi, _, _, hl, _, _, _, hr, _⟩ := checkMapRelease_ok (fc := fc) (k := k) (m := m)
      (by rw [checkStmt] at h; exact h)
    simp [flattenBlock, Stmt.flatten] at hs'
    subst hs'
    intro x vx hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; cases he
    · intro f args he; cases he
    · intro k' hk; cases hk; rw [hl] at hx; cases hx; exact hr
    · intro y k' b hk; cases hk
    · intro k' y hk; cases hk
    · intro y f hk; cases hk
    · intro y f hk; cases hk
    · intro hk; cases hk
    · intro es as w hk; cases hk
  -- mapClear: `m` is an owner
  · intro fc Γ m _ r h s' hs'
    obtain ⟨vi, _, _, hl, _, _, _, hr, _⟩ := checkMapClear_ok (fc := fc) (m := m)
      (by rw [checkStmt] at h; exact h)
    simp [flattenBlock, Stmt.flatten] at hs'
    subst hs'
    intro x vx hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; cases he
    · intro f args he; cases he
    · intro k' hk; cases hk
    · intro y k' b hk; cases hk
    · intro k' y hk; cases hk
    · intro y f hk; cases hk
    · intro y f hk; cases hk
    · intro hk; cases hk; rw [hl] at hx; cases hx; exact hr
    · intro es as w hk; cases hk
  -- mapPut: `m` is an owner
  · intro fc Γ m k x _ r h s' hs'
    obtain ⟨vi, _, _, _, hl, _, _, _, hr, _⟩ := checkMapPut_ok (checkStmt_mapPut_ok h)
    simp [flattenBlock, Stmt.flatten] at hs'
    subst hs'
    intro y vy hy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; cases he
    · intro f args he; cases he
    · intro k' hk; cases hk
    · intro y' k' b hk; cases hk
    · intro k' y' hk; cases hk; rw [hl] at hy; cases hy; exact hr
    · intro y' f hk; cases hk
    · intro y' f hk; cases hk
    · intro hk; cases hk
    · intro es as w hk; cases hk
  -- mapMerge: `a` and `b` are owners
  · intro fc Γ a b f _ r h s' hs'
    obtain ⟨vi, _, _, vb, _, hl, _, _, _, hr, _, _, _, hlb, _, _, _, hrb, _⟩ :=
      checkMapMerge_ok (checkStmt_mapMerge_ok h)
    simp [flattenBlock, Stmt.flatten] at hs'
    subst hs'
    intro y vy hy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; cases he
    · intro f args he; cases he
    · intro k' hk; cases hk
    · intro y' k' b' hk; cases hk
    · intro k' y' hk; cases hk
    · intro y' f' hk; cases hk; rw [hl] at hy; cases hy; exact hr
    · intro y' f' hk; cases hk; rw [hlb] at hy; cases hy; exact hrb
    · intro hk; cases hk
    · intro es as w hk; cases hk
  -- consuming match
  · intro fc Γ src x ts error fs iht ihf hnd r h s' hs'
    obtain ⟨a, et, rs, rf, hh, hs, hf, _⟩ := checkWithMatch_ok h
    obtain ⟨_, _, _, _, _, hx, _, _, _, _, he⟩ := checkWithMatchHead_ok hh
    have hndm := hnd.markDead [src]
    have hfr := markDead_lookup_none (L := [src]) (fresh_ok hx)
    simp only [flattenBlock, Stmt.flatten, List.append_nil, List.mem_cons, List.mem_append] at hs'
    rcases hs' with rfl | hts | hfs
    · good_triv
    · exact (iht a (hndm.cons_fresh hfr) rs hs s' hts).of_sees
        (SeesTR.markDead.trans (SeesTR.cons_fresh hfr))
    · cases error <;> cases et <;> simp only [withMatchErrorEnv] at hf
      · exact (ihf none hndm rf hf s' hfs).of_sees SeesTR.markDead
      · cases he
      · cases he
      · have hef := markDead_lookup_none (L := [src]) (fresh_ok he.1)
        exact (ihf (some _) (hndm.cons_fresh hef) rf hf s' hfs).of_sees
          (SeesTR.markDead.trans (SeesTR.cons_fresh hef))
  · intro fc Γ x m k b ihb hnd r h s' hs'
    obtain ⟨vt, rb, hh, hrb, _⟩ := checkMapTake_ok h
    obtain ⟨vi, _, hx, _, hl, _, _, _, hr, _⟩ := checkMapTakeHead_ok hh
    simp only [flattenBlock, Stmt.flatten, List.append_nil, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · intro y vy hy
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; cases he
      · intro f args he; cases he
      · intro k' hk; cases hk
      · intro y' k' b' hk; cases hk; rw [hl] at hy; cases hy; exact hr
      · intro k' y' hk; cases hk
      · intro y' f hk; cases hk
      · intro y' f hk; cases hk
      · intro hk; cases hk
      · intro es as w hk; cases hk
    · exact (ihb vt (hnd.cons_fresh hx) rb hrb s' hs').of_sees (SeesTR.cons_fresh hx)
  -- proof-mode statements (finding #910): `Check` rejects them
  · intro fc Γ es as w hnd r h s' hs'; simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at h
  · intro fc Γ b hnd r h s' hs'; simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at h
  -- blocks
  · intro fc Γ _ r _ s' hs'; simp [flattenBlock] at hs'
  · intro fc Γ dst src rr rest he _ r _ s' hs'
    simp only [List.isEmpty_iff] at he; subst he
    simp [flattenBlock, Stmt.flatten] at hs'
    rcases hs' with rfl | rfl <;> good_triv
  · intro fc Γ dst src rr rest he _ r h
    simp [checkBlock, he] at h
  · intro fc Γ st rest hnm ihs ihr hnd r h s' hs'
    rw [checkBlock] at h
    · simp only [except_bind_eq_ok] at h
      obtain ⟨r1, h1, h⟩ := h
      rw [flattenBlock, List.mem_append] at hs'
      rcases hs' with hs' | hs'
      · exact ihs hnd r1 h1 s' (by simpa [flattenBlock] using hs')
      · cases r1 with
        | none =>
            simp only at h
            split at h
            · rename_i he
              simp only [List.isEmpty_iff] at he; subst he; simp [flattenBlock] at hs'
            · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
        | some Γ1 =>
            simp only at h
            obtain ⟨e1, n1⟩ := check_ext (K := ⟨lengthChangedIn [st], tryLoanedIn [st], ownersTouched [st], loanedIn [st]⟩)
              ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩ hnd h1
            exact (ihr Γ1 n1 r h s' hs').of_sees (e1.sees n1)
    · exact hnm
  -- arms
  · intro fc Γ scr br _ rs _ p b hm; cases hm
  · intro fc Γ scr br p b as ihb iha hnd rs h p' b' hm s' hs'
    simp only [checkArms, except_bind_eq_ok] at h
    obtain ⟨pb, _, h⟩ := h
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      split at h
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨_, hf, _, _, _, _, _, rfl, r0, hr0, _⟩ := h
        exact (ihb _ (hnd.cons_fresh (fresh_ok hf)) r0 hr0 s' hs').of_sees (SeesTR.cons_fresh (fresh_ok hf))
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨_, rfl, r0, hr0, _⟩ := h
        exact ihb Γ hnd r0 hr0 s' hs'
    · have : ∃ rs', checkArms fc Γ scr br as = .ok rs' := by
        split at h
        · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
          obtain ⟨_, _, _, _, _, _, _, _, _, _, rs', hrs', _⟩ := h; exact ⟨rs', hrs'⟩
        · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
          obtain ⟨_, _, _, _, rs', hrs', _⟩ := h; exact ⟨rs', hrs'⟩
      obtain ⟨rs', hrs'⟩ := this
      exact iha hnd rs' hrs' p' b' hm s' hs'
  -- handlers
  · intro fc Γ _ rs _ c x b hm; cases hm
  · intro fc Γ c x b hs ihb ihh hnd rs h c' x' b' hm s' hs'
    simp only [checkHandlers, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, hf, t, _, r0, hr0, rs', hrs', _⟩ := h
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact (ihb t (hnd.cons_fresh (fresh_ok hf)) r0 hr0 s' hs').of_sees (SeesTR.cons_fresh (fresh_ok hf))
    · exact ihh hnd rs' hrs' c' x' b' hm s' hs'

/-- **A name a checked block assigns or lends is `plain` in the outer environment, or a borrower
iterator it advances** (`assignBorrow`). -/
theorem checkBlock_assigned_role {fc : FnCx} {Γ : Env} {b : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ b = .ok r) (hnd : NDE Γ) {x : String} (hx : x ∈ assignedIn b) {vi : VarInfo}
    (hl : Γ.lookup x = some vi) :
    vi.role = .plain ∨ (∃ src, vi.role = .borrower src) ∨ (vi.role = .withOwner ∧ x ∈ ownersTouched b) := by
  simp only [assignedIn, List.mem_flatMap] at hx
  obtain ⟨s', hs', hx⟩ := hx
  have hg := check_good_all.2.2.1 fc Γ b hnd r h s' hs' x vi hl
  cases s' with
  | assign y e =>
      simp at hx; subst hx
      rcases (hg.1 e rfl).1 with h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
  | loanCall f args =>
      have hxo : x ∈ ownersTouched b := List.mem_flatMap.mpr ⟨_, hs', hx⟩
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hx
      cases a with
      | loan z =>
          simp only [Option.some.injEq] at he; subst he
          rcases (hg.2.1 f args rfl ha).1 with h1 | h1
          · exact .inl h1
          · exact .inr (.inr ⟨h1, hxo⟩)
      | value _ => simp at he
  | mapRelease m k =>
      simp at hx; subst hx
      exact .inr (.inr ⟨hg.2.2.1 k rfl, List.mem_flatMap.mpr ⟨_, hs', by simp⟩⟩)
  | mapTake y m k b =>
      simp at hx; subst hx
      exact .inr (.inr ⟨hg.2.2.2.1 y k b rfl, List.mem_flatMap.mpr ⟨_, hs', by simp⟩⟩)
  | mapPut m k y =>
      simp at hx; subst hx
      exact .inr (.inr ⟨hg.2.2.2.2.1 k y rfl, List.mem_flatMap.mpr ⟨_, hs', by simp⟩⟩)
  | mapMerge a b f =>
      simp at hx
      rcases hx with rfl | rfl
      · exact .inr (.inr ⟨hg.2.2.2.2.2.1 b f rfl, List.mem_flatMap.mpr ⟨_, hs', by simp⟩⟩)
      · exact .inr (.inr ⟨hg.2.2.2.2.2.2.1 a f rfl, List.mem_flatMap.mpr ⟨_, hs', by simp⟩⟩)
  | mapClear m =>
      simp at hx; subst hx
      exact .inr (.inr ⟨hg.2.2.2.2.2.2.2.1 rfl, List.mem_flatMap.mpr ⟨_, hs', by simp⟩⟩)
  | «opaque» es as w => exact (hg.2.2.2.2.2.2.2.2 es as w rfl (by simpa using hx)).elim
  | _ => simp at hx

/-- An assigned name is typed (`VarInfo.typedB`): `plain`, or a borrower iterator. -/
theorem checkBlock_assigned_typed {fc : FnCx} {Γ : Env} {b : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ b = .ok r) (hnd : NDE Γ) {x : String} (hx : x ∈ assignedIn b) {vi : VarInfo}
    (hl : Γ.lookup x = some vi) : vi.typedB = true := by
  simp only [assignedIn, List.mem_flatMap] at hx
  obtain ⟨s', hs', hx⟩ := hx
  have hg := check_good_all.2.2.1 fc Γ b hnd r h s' hs' x vi hl
  cases s' with
  | assign y e => simp at hx; subst hx; exact (hg.1 e rfl).2
  | loanCall f args =>
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hx
      cases a with
      | loan z =>
          simp only [Option.some.injEq] at he; subst he
          rcases (hg.2.1 f args rfl ha).1 with h1 | h1
          · simp [VarInfo.typedB, Role.typedRole, h1]
          · exact VarInfo.typedB_of_role (by rw [h1]; rfl)
      | value _ => simp at he
  | mapRelease m k => simp at hx; subst hx; exact VarInfo.typedB_of_role (by rw [hg.2.2.1 k rfl]; rfl)
  | mapTake y m k b => simp at hx; subst hx; exact VarInfo.typedB_of_role (by rw [hg.2.2.2.1 y k b rfl]; rfl)
  | mapPut m k y => simp at hx; subst hx; exact VarInfo.typedB_of_role (by rw [hg.2.2.2.2.1 k y rfl]; rfl)
  | mapMerge a b f =>
      simp at hx
      rcases hx with rfl | rfl
      · exact VarInfo.typedB_of_role (by rw [hg.2.2.2.2.2.1 b f rfl]; rfl)
      · exact VarInfo.typedB_of_role (by rw [hg.2.2.2.2.2.2.1 a f rfl]; rfl)
  | mapClear m => simp at hx; subst hx; exact VarInfo.typedB_of_role (by rw [hg.2.2.2.2.2.2.2.1 rfl]; rfl)
  | «opaque» es as w => exact (hg.2.2.2.2.2.2.2.2 es as w rfl (by simpa using hx)).elim
  | _ => simp at hx

/-- An assigned name that is not a borrower is `plain`. -/
theorem checkBlock_assigned_plain {fc : FnCx} {Γ : Env} {b : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ b = .ok r) (hnd : NDE Γ) {x : String} (hx : x ∈ assignedIn b) {vi : VarInfo}
    (hl : Γ.lookup x = some vi) (hnb : ∀ src, vi.role ≠ .borrower src) (hno : vi.role ≠ .withOwner) :
    vi.role = .plain := by
  rcases checkBlock_assigned_role h hnd hx hl with hr | ⟨src, hr⟩ | ⟨hr, _⟩
  · exact hr
  · exact absurd hr (hnb src)
  · exact absurd hr hno

/-- An assigned name is not read-only (a borrower is typed, `Role.typedRole`). -/
theorem checkBlock_assigned_nro {fc : FnCx} {Γ : Env} {b : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ b = .ok r) (hnd : NDE Γ) {x : String} (hx : x ∈ assignedIn b) {vi : VarInfo}
    (hl : Γ.lookup x = some vi) : vi.role ≠ .readOnly := by
  rcases checkBlock_assigned_role h hnd hx hl with hr | ⟨_, hr⟩ | ⟨hr, _⟩ <;> rw [hr] <;> intro h <;> cases h

/-- An assigned name is not an owner, unless the block releases or moves out of it (a map step). -/
theorem checkBlock_assigned_nown {fc : FnCx} {Γ : Env} {b : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ b = .ok r) (hnd : NDE Γ) {x : String} (hx : x ∈ assignedIn b) {vi : VarInfo}
    (hl : Γ.lookup x = some vi) (hno : x ∉ ownersTouched b) : vi.role ≠ .withOwner := by
  rcases checkBlock_assigned_role h hnd hx hl with hr | ⟨_, hr⟩ | ⟨_, ht⟩
  · rw [hr]; intro h; cases h
  · rw [hr]; intro h; cases h
  · exact absurd ht hno

/-- **A name a checked block lends is `plain` in the outer environment, or a `with` owner the
block touches** (a loan of handles, #811). -/
theorem checkBlock_loaned_role {fc : FnCx} {Γ : Env} {b : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ b = .ok r) (hnd : NDE Γ) {x : String} (hx : x ∈ loanedIn b) {vi : VarInfo}
    (hl : Γ.lookup x = some vi) : vi.role = .plain ∨ (vi.role = .withOwner ∧ x ∈ ownersTouched b) := by
  simp only [loanedIn, List.mem_flatMap] at hx
  obtain ⟨s', hs', hx⟩ := hx
  have hg := check_good_all.2.2.1 fc Γ b hnd r h s' hs' x vi hl
  cases s' with
  | loanCall f args =>
      have hxo : x ∈ ownersTouched b := List.mem_flatMap.mpr ⟨_, hs', hx⟩
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hx
      cases a with
      | loan z =>
          simp only [Option.some.injEq] at he; subst he
          rcases (hg.2.1 f args rfl ha).1 with h1 | h1
          · exact .inl h1
          · exact .inr ⟨h1, hxo⟩
      | value _ => simp at he
  | _ => simp at hx

/-- **A name a checked block lends is `plain` in the outer environment**, when it is no owner the
block touches. -/
theorem checkBlock_loaned_plain {fc : FnCx} {Γ : Env} {b : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ b = .ok r) (hnd : NDE Γ) {x : String} (hx : x ∈ loanedIn b) {vi : VarInfo}
    (hl : Γ.lookup x = some vi) (hown : x ∈ ownersTouched b → vi.role ≠ .withOwner) :
    vi.role = .plain := by
  rcases checkBlock_loaned_role h hnd hx hl with h1 | ⟨h1, h2⟩
  · exact h1
  · exact absurd h1 (hown h2)

/-- **A name a checked block lends is no position.** -/
theorem checkBlock_lent_nopos {fc : FnCx} {Γ : Env} {b : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ b = .ok r) (hnd : NDE Γ) {x : String} (hx : x ∈ loanedIn b) {vi : VarInfo}
    (hl : Γ.lookup x = some vi) : vi.ty.hasPosition = false := by
  simp only [loanedIn, List.mem_flatMap] at hx
  obtain ⟨s', hs', hx⟩ := hx
  have hg := check_good_all.2.2.1 fc Γ b hnd r h s' hs' x vi hl
  cases s' with
  | loanCall f args =>
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hx
      cases a with
      | loan z => simp only [Option.some.injEq] at he; subst he; exact (hg.2.1 f args rfl ha).2
      | value _ => simp at he
  | _ => simp at hx

end Core
