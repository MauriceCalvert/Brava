/-
Featherweight Brava — the renaming lemmas of a call's contracts (split from `ExprT7`):
binding a record binds it field by field, abstractions along paths, renamed facts, and the
link between a callee's parameters and the caller's argument variables.
-/
import Featherweight.Typing
import Featherweight.BindSound
import Featherweight.CloTy
import Featherweight.RelEval
import Featherweight.PredSound
import Featherweight.EnsAtom

namespace Core

open Core.Proof

/-! ## The setting -/

/-- The trust premise (R-16-TRUST-1): a gateway returns a value of its
declared type that fits, or a fresh handle of a handle type, or faults. A release step
(`releaseId`) may also panic, with a resource group it can raise as a call that allocates
(`ReleaseRaise`, R-15-CAT-4); a gateway never panics. -/
def OracleTrusted (cx : Ctx) : Prop :=
  ∀ g vs k, match cx.oracle g vs k with
    | .value v => Fits v ∧ ∀ gw, cx.prog.gateways.find? (·.name == g) = some gw → HasTy gw.result v
    | .newHandle => ∀ gw, cx.prog.gateways.find? (·.name == g) = some gw → ∃ nm, gw.result = .handle nm
    | .foreignFault => True
    | .raise grp => ReleaseRaise grp ∧ cx.prog.gateways.find? (·.name == g) = none

theorem OracleTrusted.fits {cx : Ctx} (h : OracleTrusted cx) : OracleFits cx := by
  intro g vs k v hv
  have := h g vs k
  rw [hv] at this
  exact this.1

/-- A completion that is not a logic panic (T7), and not a control signal
(`return`, `exit`, `next`) escaping where none is expected. -/
def NoLogic : Signal → Prop
  | .panic p => p.cls ≠ .logic
  | .ret _ | .exit | .next => False
  | _ => True

/-- `Check` typed the expression: inferred, or checked against `T`. -/
def TypedAt (fc : FnCx) (Γ : Env) (ap : Bool) (e : Expr) (T : Ty) : Prop :=
  infer fc Γ ap e = .ok T ∨ check fc Γ ap e T = .ok ()

/-- `Check` types no proof-mode opaque term (finding #910). -/
theorem typedAt_opaque {fc : FnCx} {Γ : Env} {ap : Bool} {ty : Option Ty} {args : List Expr}
    {w : String} {t : Bool} {o : Option String} {c : Bool} {sc : Int} {i cv : Bool} {T : Ty}
    (h : TypedAt fc Γ ap (.opaque ty args w t o c sc i cv) T) : False := by
  rcases h with h | h
  · simp [infer, fail, throw, throwThe, MonadExceptOf.throw] at h
  · simp [check, infer, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- The environment the proof layer types expressions in. -/
def envOf (st : AState) : Env := st.map fun (x, t, _) => (x, ⟨t, .plain, false⟩)

/-- What an expression's evaluation may rely on: the abstract state covers
the frame, the frame fits, `Check`'s environment agrees with the abstract
state on types, and every live binding is valid for its declared type
(positions; closures, of the program `pg`). -/
structure EInv (pg : Program) (st : AState) (Γ : Env) (env : List (String × Binding)) : Prop where
  covers : Covers st env
  fits : EnvFits env
  agree : ∀ x vi t a, Γ.lookup x = some vi → vi.dead = false → st.lookup x = some (t, a) → t = vi.ty
  valty : ∀ x vi b w, Γ.lookup x = some vi → vi.dead = false → env.lookup x = some b →
    b.val = some w → ValTy env vi.ty w
  posok : ∀ x vi, Γ.lookup x = some vi → vi.ty.positionOk = true
  clo : ∀ x vi b w, Γ.lookup x = some vi → env.lookup x = some b → b.val = some w → CloTy pg vi.ty w

theorem lookup_envOf (st : AState) (x : String) :
    (envOf st).lookup x = (st.lookup x).map fun (t, _) => ⟨t, .plain, false⟩ := by
  unfold envOf
  induction st with
  | nil => rfl
  | cons p st ih =>
      obtain ⟨y, t, a⟩ := p
      simp only [List.map_cons, List.lookup_cons]
      split <;> simp_all

theorem lookupVar_ok {Γ : Env} {x : String} {vi : VarInfo} (h : lookupVar Γ x = .ok vi) :
    Γ.lookup x = some vi ∧ vi.dead = false := by
  unfold lookupVar at h
  split at h
  · rename_i vi' hv
    split at h
    · split at h <;> simp at h
    · rename_i hd; cases h; exact ⟨hv, by simpa using hd⟩
  · simp at h

theorem EInv.tyAgree {st : AState} {Γ : Env} {env : List (String × Binding)} (h : EInv pg st Γ env) :
    TyAgree Γ (envOf st) := by
  intro x vi vi' h1 h2
  obtain ⟨hv1, hd1⟩ := lookupVar_ok h1
  obtain ⟨hv2, _⟩ := lookupVar_ok h2
  rw [lookup_envOf] at hv2
  simp only [Option.map_eq_some_iff] at hv2
  obtain ⟨⟨t, a⟩, hst, e⟩ := hv2
  cases e
  exact (h.agree x vi t a hv1 hd1 hst).symm

/-! ## What expressions and calls guarantee -/

/-- After an expression: the frame is unchanged, no logic panic began, and a
value is admitted by the abstract result, fits, and is valid for the static
type (positions; closures of `pg`). -/
def EPost (pg : Program) (env : List (String × Binding)) (r : AVal) (T : Ty) : Except Signal Val × St → Prop
  | (.ok v, s') => s'.env = env ∧ Conc r v ∧ Fits v ∧ ValTy env T v ∧ CloTy pg T v
  | (.error e, s') => s'.env = env ∧ NoLogic e

/-- A position result of a parameter's list is a valid position of the list
passed for that parameter (R51). -/
def ResPos (fn : Fn) (vs : List Val) (v : Val) : Prop :=
  ∀ q, (fn.result = some (.position q) ∨ fn.result = some (.opt (.position q))) →
    (∃ p ∈ fn.params, p.name = q) →
    (v = .none ∧ fn.result = some (.opt (.position q))) ∨
    ∃ (i : Nat) (p : Param) (ls : List Val) (m : Int), fn.params[i]? = some p ∧ p.name = q ∧
      vs[i]? = some (Val.list ls) ∧
      (v = .int m ∨ v = .some (.int m)) ∧ 1 ≤ m ∧ m ≤ ls.length

/-- The callee's view after a loan returns, as `aloan` computes it. -/
def loanAfter (fn : Fn) (frame : AState) : AState :=
  let after := frame.map fun (y, t, v) =>
    if fn.params.any (fun p => p.isMutable && p.name == y) then (y, t, topOf t) else (y, t, v)
  (assumeAll after fn.ensure).getD after

/-- After a call: the caller's frame is restored, no logic panic began, the
result has the declared type and, for a callee with no `mutable` parameters,
is admitted by `callResult` (`ensure` sees the final values) and its
positions are valid for the arguments, and the
final values of the `mutable` parameters are admitted by `loanAfter` and are
values of their types. -/
def CPost (pg : Program) (fn : Fn) (frame : AState) (vs : List Val) (env : List (String × Binding)) :
    Except Signal (Option Val × List Val) × St → Prop
  | (.ok (res, finals), s') => s'.env = env ∧
      (∀ v, res = some v → (fn.params.any (·.isMutable) = false → Conc (callResult pg fn frame) v ∧
        ResPos fn vs v) ∧ Fits v ∧ ∀ t, fn.result = some t → HasTy t v ∧ CloTy pg t v) ∧
      All2 (fun (p : Param) w => Conc ((loanAfter fn frame).get p.name) w ∧ HasTy p.ty w ∧ Fits w ∧
        CloTy pg p.ty w)
        (fn.params.filter (·.isMutable)) finals
  | (.error e, s') => s'.env = env ∧ NoLogic e

/-- A step of building the callee's frame: each parameter bound to its argument
(obligation 1), with its entry value. -/
def FrameStep (F : Param × AVal → AState → Except String (ForInStep AState)) : Prop :=
  ∀ pa fr r, F pa fr = .ok r → ∃ what v', bindTo what pa.1.ty pa.2 = .ok v' ∧
    r = .yield ((pa.1.name ++ "'old", pa.1.ty, v') :: (pa.1.name, pa.1.ty, v') :: fr)

/-- The callee's frame as a contract sees it, however the bindings are named in
messages: `calleeFrame` at an ordinary call, `fnValueParam` at a call through a
function value. -/
def FrameOf (fn : Fn) (avs : List AVal) (frame : AState) : Prop :=
  ∃ F, FrameStep F ∧ forIn (fn.params.zip avs) ([] : AState) F = .ok frame

theorem frameOf_calleeFrame {fn : Fn} {avs : List AVal} {frame : AState}
    (h : calleeFrame fn avs = .ok frame) : FrameOf fn avs frame := by
  unfold calleeFrame at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨fr, hfor, hfr⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at hfr
  subst hfr
  refine ⟨_, ?_, hfor⟩
  intro pa fr0 r h
  simp only [except_bind_eq_ok, except_pure_eq_ok] at h
  obtain ⟨v', hb, rfl⟩ := h
  exact ⟨_, v', hb, rfl⟩

/-- `conform` turned `v` into `w`. -/
def ConfOK (t : Ty) (v w : Val) : Prop := ∃ s1 s2, (ExceptT.run (conform t v)).run s1 = (.ok w, s2)

/-- The callee's frame holds the arguments, each bound to its parameter's type. -/
def ParamVals (fn : Fn) (vs : List Val) (env : List (String × Binding)) : Prop :=
  ∀ (i : Nat) q v, fn.params[i]? = some q → vs[i]? = some v →
    ∃ w, ConfOK q.ty v w ∧ (env.lookup q.name).bind (·.val) = some w

/-- The callee's `require` is proven: for every argument of the parameter types, where the
function became a function value (a call through one, finding #450), or, for the call's
arguments `vs`, in every frame the callee's abstract frame covers that holds them (an
ordinary call: `proveRequiresAt`, from the callee's frame and the caller's facts, #779). -/
def ReqOK (cx : Ctx) (fn : Fn) (frame : AState) (vs : List Val) : Prop :=
  (∀ c ∈ fn.require, proven (stInit fn) c = true) ∨
  ∀ env, Covers frame env → EnvFits env → ParamVals fn vs env →
    ∀ c ∈ fn.require, ¬ Evals cx env c (.bool false)

/-! ### `proveRequiresAt` is sound (finding #779) -/

section reqAt
open Core.Proof.RelDom

/-- Binding a number to a numeric type returns it. -/
theorem conf_num {t : Ty} {v w : Val} (ht : t.numRen = true) (h : ConfOK t v w) : w = v := by
  obtain ⟨s1, s2, h⟩ := h
  cases t <;> simp [Ty.numRen] at ht <;> cases v <;> unfold conform at h <;>
    (try split at h) <;> (try split at h) <;>
    simp_all [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run, raise, stuck,
      throw, throwThe, MonadExceptOf.throw]
  all_goals (first | (cases h; rfl) | (cases h))

/-- `conform` keeps a list's length. -/
theorem conform_list_len {el : Ty} {ws : List Val} {v' : Val} {s s' : St}
    (h : (ExceptT.run (conform (.list el) (.list ws))).run s = (.ok v', s')) :
    ∃ ws', v' = .list ws' ∧ ws'.length = ws.length := by
  simp only [conform] at h
  have := Hoare.mapM' (I := fun _ => True) (R := fun _ => True) (l := ws) (f := conform el)
    (E := fun _ _ => True) (fun w _ => Hoare.post (Hoare.pre (P := fun _ => True) (fun s _ => by
      generalize (ExceptT.run (conform el w)).run s = p
      obtain ⟨r, _⟩ := p
      cases r <;> trivial) fun _ _ => trivial) fun _ _ h => ⟨h, trivial⟩) s trivial
  revert this
  rw [show (ExceptT.run (Val.list <$> ws.mapM (conform el))).run s =
      (match (ExceptT.run (ws.mapM (conform el))).run s with
       | (.ok a, s1) => (.ok (.list a), s1)
       | (.error e, s1) => (.error e, s1)) from by
    simp only [ExceptT.run_map, StateT.run_map]
    generalize (ExceptT.run (ws.mapM (conform el))).run s = p
    obtain ⟨r, _⟩ := p; cases r <;> rfl] at h
  generalize (ExceptT.run (ws.mapM (conform el))).run s = p at h ⊢
  obtain ⟨r, s1⟩ := p
  cases r with
  | error e => cases h
  | ok a => cases h; intro ⟨_, hl, _⟩; exact ⟨a, rfl, hl⟩

/-- Binding to a list or string type keeps the length. -/
theorem conf_len {t : Ty} {v w : Val} (ht : t.lenRen = true) (h : ConfOK t v w) :
    stepV (some w) countF = stepV (some v) countF := by
  obtain ⟨s1, s2, h⟩ := h
  cases t with
  | list el =>
    cases v with
    | list ls =>
        obtain ⟨ls', rfl, hl⟩ := conform_list_len h
        simp [stepV, hl]
    | _ =>
        simp [conform, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
          StateT.pure] at h
        exact absurd (congrArg Prod.fst h) (by simp)
  | _ => simp [Ty.lenRen] at ht

/-! ### Binding that keeps the value (`Ty.confId`, findings #814, #819)

`conform` returns the value it checks for every scalar type but a float and for a record of
such types: a call atom's argument renames through a parameter of such a type. -/

/-- Binding to a `Ty.confId` type keeps the value. -/
theorem conf_id {t : Ty} {v w : Val} (ht : t.confId = true) (h : ConfOK t v w) : w = v := by
  obtain ⟨s1, s2, h⟩ := h
  exact conform_id t v w s1 s2 ht h

/-- A call atom renamed: each argument through `renArg`. -/
theorem renAtom_call {σ : List (String × String × Ty)} {f : String} {ys : List String} {b : Atom}
    (h : renAtom σ (f, callF :: ys) = some b) :
    ∃ zs, ys.mapM (renArg σ) = some zs ∧ b = (f, callF :: zs) := by
  unfold renAtom at h
  simp only [isCallA, List.head?_cons, beq_self_eq_true, if_true, List.tail_cons] at h
  obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨zs, hz, rfl⟩

/-- The renamed arguments of a call atom hold, in the caller's frame, the values the callee's
arguments hold, when each renamed parameter holds the caller variable's value. A key that is
no variable (`isKey`) renames to itself and reads no frame. -/
theorem renArgs_vals {pg : Program} {σ : List (String × String × Ty)} {env Γe : List (String × Binding)}
    (hσ : ∀ p z t w, σ.lookup p = some (z, t) → t.confId = true →
      (env.lookup p).bind (·.val) = some w → (Γe.lookup z).bind (·.val) = some w) :
    ∀ {ys zs : List String} {vs : List Val}, ys.mapM (renArg σ) = some zs → argVals pg env ys = some vs →
      argVals pg Γe zs = some vs
  | [], zs, vs, hz, ha => by simp at hz; subst hz; simpa [argVals] using ha
  | y :: ys, zs, vs, hz, ha => by
      cases hzy : renArg σ y with
      | none => simp [List.mapM_cons, hzy] at hz
      | some z =>
      cases hzs : ys.mapM (renArg σ) with
      | none => simp [List.mapM_cons, hzy, hzs] at hz
      | some zs' =>
      have hz' : zs = z :: zs' := by simp [List.mapM_cons, hzy, hzs] at hz; exact hz.symm
      subst hz'
      cases hwy : argDec pg env y with
      | none => simp [argVals, List.mapM_cons, hwy] at ha
      | some w =>
      cases hws : argVals pg env ys with
      | none => unfold argVals at hws; simp [argVals, List.mapM_cons, hwy, hws] at ha
      | some ws =>
      have hv : vs = w :: ws := by
        unfold argVals at hws; simp [argVals, List.mapM_cons, hwy, hws] at ha; exact ha.symm
      subst hv
      have h2 := renArgs_vals (pg := pg) hσ hzs hws
      have h1 : argDec pg Γe z = some w := by
        cases hp : argPathDec y with
        | none =>
          by_cases hk : isKey y = true
          · simp only [renArg, hp, hk, if_true, Option.some.injEq] at hzy
            subst hzy
            simp only [argDec, hp, hk, if_true] at hwy ⊢; exact hwy
          · have hk' : isKey y = false := by simpa using hk
            simp only [renArg, hp, hk', Bool.false_eq_true, if_false] at hzy
            rw [argDec_var _ _ hk'] at hwy
            cases hl : σ.lookup y with
            | none => simp [hl] at hzy
            | some zt =>
            obtain ⟨z0, t⟩ := zt
            simp only [hl] at hzy
            split at hzy
            · rename_i hc
              cases hzy
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
              rw [argDec_var _ _ hc.2]; exact hσ y z t w hl hc.1 hwy
            · cases hzy
        | some path =>
          obtain ⟨x, fs⟩ := path
          simp only [renArg, hp] at hzy
          cases hl : σ.lookup x with
          | none => simp [hl] at hzy
          | some zt =>
            obtain ⟨z0, t⟩ := zt
            simp only [hl] at hzy
            split at hzy
            · rename_i ht
              have hz := argPath_spec hzy
              simp only [argDec, hp] at hwy
              cases hu : (env.lookup x).bind (·.val) with
              | none => simp [hu] at hwy
              | some u => simpa [argDec, hz, hσ x z0 t u hl ht hu, hu] using hwy
            · cases hzy
      unfold argVals at h2 ⊢
      simp [List.mapM_cons, h1, h2]

theorem holds_append' {ρ : Atom → Int} {fs gs : Facts} (h1 : Holds ρ fs) (h2 : Holds ρ gs) :
    Holds ρ (fs ++ gs) := fun f hf => (List.mem_append.mp hf).elim (h1 f) (h2 f)

theorem renTs_eval {σ : List (String × String × Ty)} {ρ ρ' : Atom → Int}
    (hr : ∀ a b, renAtom σ a = some b → ρ a = ρ' b) :
    ∀ (ts ts' : Terms), ts.mapM (fun t => (renAtom σ t.1).map fun b => (b, t.2)) = some ts' →
      sumT ρ' ts' = sumT ρ ts
  | [], ts', h => by simp at h; subst h; rfl
  | (a, k) :: ts, ts', h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨⟨b, k'⟩, ⟨b', hb, hbk⟩, ts'', hts, rfl⟩ := h
      cases hbk
      simp only [sumT, renTs_eval hr ts ts'' hts, hr a b hb]

theorem renFacts_holds {σ : List (String × String × Ty)} {ρ ρ' : Atom → Int}
    (hr : ∀ a b, renAtom σ a = some b → ρ a = ρ' b) {fs : Facts} (h : Holds ρ fs) :
    Holds ρ' (renFacts σ fs) := by
  intro f' hf'
  obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp hf'
  unfold renLin at hfe
  obtain ⟨ts', hts, rfl⟩ := Option.map_eq_some_iff.mp hfe
  have := h f hf
  simp only [Lin.eval] at this ⊢
  rw [renTs_eval hr _ _ hts]
  exact this

theorem dropLast_last : ∀ (l : List String) (x : String), l.getLast? = some x → l = l.dropLast ++ [x]
  | [], _, h => by simp at h
  | [y], x, h => by simp at h; simp [h]
  | y :: z :: l, x, h => by
      have : (z :: l).getLast? = some x := by simpa [List.getLast?_cons_cons] using h
      rw [List.dropLast_cons₂, List.cons_append, ← dropLast_last (z :: l) x this]

theorem renAtom_some {σ : List (String × String × Ty)} {a b : Atom} (hc : isCallA a = false)
    (hmd : mulDec a = none) (h : renAtom σ a = some b) :
    ∃ y t, σ.lookup a.1 = some (y, t) ∧ b = (y, a.2) ∧
      (((a.2 = [] ∨ (a.2 = [powF] ∧ isKey y = false)) ∧ t.numRen = true) ∨
        (∃ fs t', a.2 = fs ++ [countF] ∧ powF ∉ fs ∧ powFm ∉ fs ∧ t.atPath fs = some t' ∧ t'.lenRen = true) ∨
        (t.confId = true ∧ countF ∉ a.2 ∧ powF ∉ a.2 ∧ powFm ∉ a.2 ∧ ∃ t', t.atPath a.2 = some t' ∧ t'.numRen = true)) := by
  unfold renAtom at h
  rw [hc, hmd] at h
  simp only [Bool.false_eq_true, if_false] at h
  unfold renAtom0 at h
  split at h
  · rename_i y t hl
    split at h
    · rename_i hc
      cases h
      refine ⟨y, t, hl, rfl, ?_⟩
      rcases hc with hc | ⟨hlast, hnp, hnq, hat⟩ | ⟨hci, hnc, hnp, hnq, hat⟩
      · exact .inl hc
      · obtain ⟨t', ht', hlr⟩ := Option.map_eq_some_iff.mp hat
        have he := dropLast_last a.2 countF hlast
        refine .inr (.inl ⟨a.2.dropLast, t', he, fun hm => hnp ?_, fun hm => hnq ?_, ht', hlr⟩)
        · rw [he]; exact List.mem_append_left _ hm
        · rw [he]; exact List.mem_append_left _ hm
      · obtain ⟨t', ht', hnr⟩ := Option.map_eq_some_iff.mp hat
        exact .inr (.inr ⟨hci, hnc, hnp, hnq, t', ht', hnr⟩)
    · cases h
  · cases h

/-- A renamed atom reads, under a valuation with its products read as products, what the
caller's valuation reads (finding #991): a product atom renames factor by factor (`renAtom0`),
and the caller's valuation reads the renamed product as the product of the renamed factors. -/
theorem withMuls_ren {σ : List (String × String × Ty)} {ρ ρ' : Atom → Int}
    (hr : ∀ a b, renAtom σ a = some b → mulDec a = none → ρ a = ρ' b) (hm : MulAgree ρ') :
    ∀ a b, renAtom σ a = some b → withMuls ρ a = ρ' b := by
  intro a b h
  cases hd : mulDec a with
  | none => rw [withMuls_none hd]; exact hr a b h hd
  | some p =>
    obtain ⟨a1, a2⟩ := p
    obtain ⟨hca, hc1, hc2, hm1, hm2, -, -⟩ := mulDec_some hd
    have h' := h
    unfold renAtom at h'
    rw [hca, hd] at h'
    simp only [Bool.false_eq_true, if_false] at h'
    cases h1 : renAtom0 σ a1 with
    | none => rw [h1] at h'; cases h'
    | some b1 =>
    cases h2 : renAtom0 σ a2 with
    | none => rw [h1, h2] at h'; cases h'
    | some b2 =>
    rw [h1, h2] at h'
    simp only at h'
    split at h'
    · rename_i hok
      cases h'
      have e1 : renAtom σ a1 = some b1 := by
        unfold renAtom; rw [hc1, hm1]; simpa using h1
      have e2 : renAtom σ a2 = some b2 := by
        unfold renAtom; rw [hc2, hm2]; simpa using h2
      rw [hm _ _ _ (beq_iff_eq.mp hok)]
      simp only [withMuls, hd]
      rw [hr a1 b1 e1 hm1, hr a2 b2 e2 hm2]
    · cases h'

/-! ### Lengths at field paths (finding #814 (c)(2)) -/

theorem countF_ne_callF : countF ≠ callF := by decide

/-- An atom's path never steps through `callF`. -/
theorem atomOf_noCall : ∀ (p : Expr) (a : Atom), atomOf p = some a → callF ∉ a.2
  | .var x, a, h => by simp [atomOf] at h; subst h; simp
  | .field e f, a, h => by
      unfold atomOf at h
      split at h
      · cases h
      · rename_i hf
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        have := atomOf_noCall e b hb
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨this, fun h' => hf (.inl h'.symm)⟩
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
        have := atomOf_noCall e b hb
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨this, by simp [countF, callF, powF, powFm]⟩
  | .val _, _, h | .record _ _, _, h | .inject _ _, _, h | .call _ _, _, h
  | .callValue _ _ _ _, _, h | .gateway _ _, _, h => by simp [atomOf] at h

/-- The expression reading `e` then the steps `fs` (a field, or `countF` the length). -/
def extPath : Expr → List String → Expr
  | e, [] => e
  | e, f :: fs => extPath (if f = countF then .prim .count [e] else .field e f) fs

theorem extPath_atom : ∀ (fs : List String) (e : Expr) (a : Atom), callF ∉ fs → mulF ∉ fs → powF ∉ fs →
    powFm ∉ fs → atomOf e = some a → atomOf (extPath e fs) = some (a.1, a.2 ++ fs)
  | [], e, a, _, _, _, _, h => by simp [extPath, h]
  | f :: fs, e, a, hn, hm, hp, hq, h => by
      simp only [List.mem_cons, not_or] at hn hm hp hq
      unfold extPath
      have h1 : atomOf (if f = countF then .prim .count [e] else .field e f) = some (a.1, a.2 ++ [f]) := by
        split
        · next hf => subst hf; simp [atomOf, h]
        · have : ¬ (f = callF ∨ f = mulF ∨ f = powF ∨ f = powFm) := fun h' =>
            h'.elim (fun h' => hn.1 h'.symm) (fun h' => h'.elim (fun h' => hm.1 h'.symm)
              (fun h' => h'.elim (fun h' => hp.1 h'.symm) (fun h' => hq.1 h'.symm)))
          simp only [atomOf, this, if_false, h, Option.map_some]
      rw [extPath_atom fs _ _ hn.2 hm.2 hp.2 hq.2 h1]
      simp

theorem extPath_val (env : List (String × Binding)) : ∀ (fs : List String) (e : Expr),
    pathVal env (extPath e fs) = fs.foldl stepV (pathVal env e)
  | [], e => rfl
  | f :: fs, e => by
      unfold extPath
      rw [extPath_val env fs]
      simp only [List.foldl_cons]
      congr 1
      split
      · next hf => subst hf; rfl
      · rfl

theorem conformFields_lookup : ∀ (fts : List (String × Ty)) (fvs ws : List (String × Val)) (s1 s2 : St)
    (f : String) (t : Ty), (ExceptT.run (conformFields fts fvs)).run s1 = (.ok ws, s2) →
    fts.lookup f = some t → ∃ v w, fvs.lookup f = some v ∧ ws.lookup f = some w ∧ ConfOK t v w
  | [], _, _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, h, _ => by unfold conformFields at h; cases h
  | (g, t0) :: fts, (g', v) :: fvs, ws, s, s', f, t, h, hl => by
      rw [conformFields] at h
      split at h
      · rename_i hgg
        obtain ⟨w, s1, h1, h2⟩ := bind_ok h
        obtain ⟨ws', s3, h3, h4⟩ := bind_ok h2
        cases h4
        simp only [beq_iff_eq] at hgg
        subst hgg
        by_cases hf : f = g
        · subst hf
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl ⊢
          subst hl
          exact ⟨v, w, rfl, rfl, _, _, h1⟩
        · have hb : (f == g) = false := beq_false_of_ne hf
          simp only [List.lookup_cons, hb] at hl ⊢
          exact conformFields_lookup fts fvs ws' _ _ f t h3 hl
      · cases h

/-- Binding a value to `t` binds it field by field: at a path where `t` has the type `t'`, the
bound value's part is the argument's part bound to `t'`. -/
theorem conf_path : ∀ (fs : List String) (t t' : Ty) (v w : Val), ConfOK t v w → t.atPath fs = some t' →
    ∃ v' w', fs.foldl stepV (some v) = some v' ∧ fs.foldl stepV (some w) = some w' ∧ ConfOK t' v' w'
  | [], t, t', v, w, h, hp => by
      simp only [Ty.atPath, Option.some.injEq] at hp; subst hp; exact ⟨v, w, rfl, rfl, h⟩
  | f :: fs, t, t', v, w, h, hp => by
      cases t with
      | record name fts =>
          simp only [Ty.atPath] at hp
          split at hp
          · rename_i tf hl
            obtain ⟨s1, s2, h⟩ := h
            cases v with
            | record m fvs =>
                unfold conform at h
                split at h
                · simp only [map_eq_pure_bind] at h
                  obtain ⟨ws, s3, h1, h2⟩ := bind_ok h
                  cases h2
                  obtain ⟨v1, w1, hv1, hw1, hc1⟩ := conformFields_lookup fts fvs ws _ _ f tf h1 hl
                  obtain ⟨v', w', h3, h4, h5⟩ := conf_path fs tf t' v1 w1 hc1 hp
                  refine ⟨v', w', ?_, ?_, h5⟩
                  · simp only [List.foldl_cons, stepV, hv1]; exact h3
                  · simp only [List.foldl_cons, stepV, hw1]; exact h4
                · cases h
            | _ => unfold conform at h; cases h
          · cases hp
      | _ => simp [Ty.atPath] at hp

theorem lookup_avalFields : ∀ (fvs : List (String × Val)) (f : String),
    (avalFields fvs).lookup f = (fvs.lookup f).map avalOf
  | [], _ => rfl
  | (g, v) :: fvs, f => by
      unfold avalFields
      by_cases hf : f = g
      · subst hf; simp
      · have hb : (f == g) = false := beq_false_of_ne hf
        simp only [List.lookup_cons, hb]
        exact lookup_avalFields fvs f

theorem aval_step {w w' : Val} {f : String} (h : stepV (some w) f = some w') :
    fieldAV (avalOf w) f = avalOf w' := by
  cases w with
  | record n fvs =>
      simp only [stepV] at h
      simp [avalOf, fieldAV, lookup_avalFields, h]
  | list vs =>
      simp only [stepV] at h
      split at h
      · next hf => cases h; simp [avalOf, fieldAV, hf]
      · cases h
  | set vs =>
      simp only [stepV] at h
      split at h
      · next hf => cases h; simp [avalOf, fieldAV, hf]
      · cases h
  | map es =>
      simp only [stepV] at h
      split at h
      · next hf => cases h; simp [avalOf, fieldAV, hf]
      · cases h
  | int n =>
      simp only [stepV] at h
      split at h
      · next hf =>
        cases h
        obtain ⟨rfl, hn⟩ := hf
        simp [avalOf, fieldAV, powAV, AVal.itv, Itv.pt, hn]
      · split at h
        · next hf' hf =>
          cases h
          obtain ⟨rfl, hn⟩ := hf
          have hne : powFm ≠ powF := by decide
          have hadd : (Itv.pt n).add (Itv.pt (-1)) = Itv.pt (n - 1) := by
            simp [Itv.add, Itv.pt]; omega
          simp only [avalOf, fieldAV, hne, ite_false, ite_true, powAVm, AVal.itv, hadd]
          unfold powAV
          simp [AVal.itv, Itv.pt]
          omega
        · cases h
  | _ => simp [stepV] at h

theorem foldl_stepV_none : ∀ gs : List String, gs.foldl stepV none = none
  | [] => rfl
  | _ :: gs => by simp only [List.foldl_cons]; exact foldl_stepV_none gs

/-- The abstraction of a value, stepped along a path, is the abstraction of its part there. -/
theorem aval_path : ∀ (fs : List String) (w w' : Val), fs.foldl stepV (some w) = some w' →
    fs.foldl fieldAV (avalOf w) = avalOf w'
  | [], w, w', h => by simp only [List.foldl_nil, Option.some.injEq] at h; subst h; rfl
  | f :: fs, w, w', h => by
      simp only [List.foldl_cons] at h ⊢
      cases hs : stepV (some w) f with
      | none => rw [hs, foldl_stepV_none] at h; cases h
      | some u => rw [hs] at h; rw [aval_step hs]; exact aval_path fs u w' h

theorem lookup_mem_str {β : Type} : ∀ {l : List (String × β)} {a : String} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (k, v) :: l, a, b, h => by
      by_cases hk : a = k
      · subst hk; simp at h; subst h; exact .head _
      · have : (a == k) = false := by simpa using hk
        simp only [List.lookup_cons, this] at h
        exact .tail _ (lookup_mem_str h)

/-- The renaming's link: each renamed parameter holds its argument variable's value, bound
to the parameter's type. -/
theorem argRen_link {fn : Fn} {names : List (Option String)} {vs : List Val}
    {Γe env : List (String × Binding)}
    (hargs : ∀ (i : Nat) y, names[i]? = some (some y) → ∃ v, vs[i]? = some v ∧ (Γe.lookup y).bind (·.val) = some v)
    (hpv : ParamVals fn vs env) :
    ∀ p y t, (argRen fn names).lookup p = some (y, t) → ∃ v w, (Γe.lookup y).bind (·.val) = some v ∧
      (env.lookup p).bind (·.val) = some w ∧ ConfOK t v w := by
  intro p y t hl
  obtain ⟨⟨q, o⟩, hm, he⟩ := List.mem_filterMap.mp (lookup_mem_str hl)
  obtain ⟨y', rfl, hy⟩ := Option.map_eq_some_iff.mp he
  simp only [Prod.mk.injEq] at hy
  obtain ⟨rfl, rfl, rfl⟩ := hy
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  rw [List.getElem?_zip_eq_some] at hi
  obtain ⟨hq, hn⟩ := hi
  obtain ⟨v, hv, hyv⟩ := hargs i y' hn
  obtain ⟨w, hc, hw⟩ := hpv i q v hq hv
  exact ⟨v, w, hyv, hw, hc⟩


/-- Arguments that are variables evaluate to the variables' values (an expression changes no
binding, so each reads the caller's frame). -/
theorem evalArgs_vars {cx : Ctx} : ∀ (n : Nat) (args : List Expr) (s s' : St) (vs : List Val),
    (ExceptT.run (evalArgs cx n args)).run s = (.ok vs, s') →
    ∀ (i : Nat) y, (args.map exprVar)[i]? = some (some y) →
      ∃ v, vs[i]? = some v ∧ (s.env.lookup y).bind (·.val) = some v
  | _, [], _, _, _, _, i, _, h => by simp at h
  | n, a :: as, s, s', vs, h, i, y, hi => by
      obtain ⟨k, rfl, va, vs', s1, h1, h2, rfl⟩ := evalArgs_cons_ok h
      have he1 : s1.env = s.env := by
        have := (eval_env cx k).1 a s; rw [h1] at this; exact this
      cases i with
      | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hi
          cases a <;> simp [exprVar] at hi
          subst hi
          obtain ⟨b, hb, hbv⟩ := Evals.var ⟨k, s, s1, rfl, h1⟩
          exact ⟨va, rfl, by simp [hb, hbv]⟩
      | succ i =>
          simp only [List.map_cons, List.getElem?_cons_succ] at hi
          obtain ⟨v, hv, hy⟩ := evalArgs_vars k as s1 s' vs' h2 i y hi
          exact ⟨v, by simpa using hv, he1 ▸ hy⟩

end reqAt

end Core
