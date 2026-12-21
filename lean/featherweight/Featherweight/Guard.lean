import Featherweight.T1T2
import Featherweight.T3
import Featherweight.Deloan
import Featherweight.Proof
import Featherweight.T5Main

/-!
# The gateway guard (finding #2043, rationale 27 section 8)

Every gateway answer is adversarial input (finding #2050): out of range, of the wrong shape, too
long, a handle where none is due. The headline theorems (`t1_t7`) state their premise on the
oracle as `OracleSound`; this file removes the premise from the programs a user runs. `guardOracle
p o` is `o` filtered by decision procedures: an answer is passed on only when it is one the premise
describes, and anything else becomes `ForeignFault` (the defined outcome of a foreign failure,
R-15-CAT-7). `OracleSound ⟨p, guardOracle p o⟩` holds for every `o`, so `t1_t7_guarded` holds for
every oracle.

The decision procedure `okB` is sound, not complete: it accepts the value shapes a foreign call
can return as data (ranges, `Integral`, decimals, floats, booleans, enumerations, records, unions,
options, lists, sets, maps) and refuses the rest (closures, iterators, positions, handles,
recursive groups, opaque types), whose values a foreign call cannot construct. A refused answer is
a `ForeignFault`, never a wrong value. -/

namespace Core

mutual
/-- `v` is a value of `t` (shape and bounds): the decision procedure of `WT` and `HasTy` together
for the types a gateway can answer by value. Sound (`okB_sound`), not complete. -/
def okB : Ty → Val → Bool
  | .range _ lo hi _ ex, .int n => decide (lo ≤ n) && decide (n ≤ hi) && !inExcept ex n
  | .integral, .int _ => true
  | .decimal _ q lo hi _, .dec u q' => decide (q' = q) && decide (lo ≤ u) && decide (u ≤ hi)
  | .float _ d lo hi _, .flt f b =>
      decide (f = Fmt.ofDigits d) && (normFloat b == some b) && decide (fltKey lo ≤ fltKey b) &&
        decide (fltKey b ≤ fltKey hi)
  | .boolean, .bool _ => true
  | .enum nm lits, .lit nm' o => nm' == nm && decide (o < lits.length)
  | .record nm fts, .record nm' fvs => nm' == nm && okFields fts fvs
  | .union _ mems, .tagged tag p => okMember mems tag p
  | .opt _, .none => true
  | .opt t, .some v => okB t v
  | .list t, .list vs => vs.all fun w => okB t w
  | .set t, .set vs => vs.all fun w => okB t w
  | .map k v, .map es => es.all fun kv => okB k kv.1 && okB v kv.2
  | _, _ => false
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; try omega)

def okFields : List (String × Ty) → List (String × Val) → Bool
  | [], [] => true
  | (f, t) :: fts, (g, v) :: fvs => f == g && okB t v && okFields fts fvs
  | _, _ => false
termination_by fts => sizeOf fts
decreasing_by all_goals (simp_wf; try omega)

/-- The member of a union named `tag` (the first, as `List.lookup`), holding `p`. -/
def okMember : List (String × Ty) → String → Val → Bool
  | [], _, _ => false
  | (f, t) :: ms, tag, p => if f == tag then okB t p else okMember ms tag p
termination_by ms => sizeOf ms
decreasing_by all_goals (simp_wf; try omega)
end

mutual
theorem okB_sound (p : Program) : ∀ (t : Ty) (v : Val), okB t v = true → WT p t v ∧ HasTy t v
  | .range nm lo hi sup ex, v, h => by
      cases v with
      | int n =>
          simp only [okB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
          exact ⟨.range, .range h.1.1 h.1.2 h.2⟩
      | _ => simp [okB] at h
  | .integral, v, h => by
      cases v with
      | int n => exact ⟨.integral n, .integral n⟩
      | _ => simp [okB] at h
  | .decimal nm q lo hi sup, v, h => by
      cases v with
      | dec u q' =>
          simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          subst h1
          exact ⟨.decimal, .decimal h2 h3⟩
      | _ => simp [okB] at h
  | .float nm d lo hi sup, v, h => by
      cases v with
      | flt f b =>
          simp only [okB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
          subst h1
          exact ⟨.float, .float h2 h3 h4⟩
      | _ => simp [okB] at h
  | .boolean, v, h => by
      cases v with
      | bool b => exact ⟨.boolean b, .boolean b⟩
      | _ => simp [okB] at h
  | .enum nm lits, v, h => by
      cases v with
      | lit nm' o =>
          simp only [okB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1
          exact ⟨.enum h2, .enum h2⟩
      | _ => simp [okB] at h
  | .record nm fts, v, h => by
      cases v with
      | record nm' fvs =>
          simp only [okB, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1
          have := okFields_sound p fts fvs h2
          exact ⟨.record this.1, .record this.2⟩
      | _ => simp [okB] at h
  | .union nm mems, v, h => by
      cases v with
      | tagged tag q =>
          have := okMember_sound p mems tag q (by simpa only [okB] using h)
          obtain ⟨t, hl, hw, ht⟩ := this
          exact ⟨.union hl hw, .union hl ht⟩
      | _ => simp [okB] at h
  | .opt t, v, h => by
      cases v with
      | none => exact ⟨.none t, .none t⟩
      | some w =>
          have := okB_sound p t w (by simpa only [okB] using h)
          exact ⟨.some this.1, .some this.2⟩
      | _ => simp [okB] at h
  | .list t, v, h => by
      cases v with
      | list vs =>
          have h' : ∀ w ∈ vs, okB t w = true := by
            simpa only [okB, List.all_eq_true] using h
          exact ⟨.list fun w hw => (okB_sound p t w (h' w hw)).1,
            .list fun w hw => (okB_sound p t w (h' w hw)).2⟩
      | _ => simp [okB] at h
  | .set t, v, h => by
      cases v with
      | set vs =>
          have h' : ∀ w ∈ vs, okB t w = true := by
            simpa only [okB, List.all_eq_true] using h
          exact ⟨.set fun w hw => (okB_sound p t w (h' w hw)).1,
            .set fun w hw => (okB_sound p t w (h' w hw)).2⟩
      | _ => simp [okB] at h
  | .map k w, v, h => by
      cases v with
      | map es =>
          have h' : ∀ kv ∈ es, okB k kv.1 = true ∧ okB w kv.2 = true := by
            intro kv hkv
            have := (List.all_eq_true.mp (by simpa only [okB] using h)) kv hkv
            simpa only [Bool.and_eq_true] using this
          exact ⟨.map (fun kv hkv => (okB_sound p k kv.1 (h' kv hkv).1).1)
              (fun kv hkv => (okB_sound p w kv.2 (h' kv hkv).2).1),
            .map (fun kv hkv => (okB_sound p k kv.1 (h' kv hkv).1).2)
              (fun kv hkv => (okB_sound p w kv.2 (h' kv hkv).2).2)⟩
      | _ => simp [okB] at h
  | .fn .., v, h => by simp [okB] at h
  | .iter _, v, h => by simp [okB] at h
  | .handle _, v, h => by simp [okB] at h
  | .position _, v, h => by simp [okB] at h
  | .opaque .., v, h => by simp [okB] at h
  | .enumSub .., v, h => by simp [okB] at h
  | .named .., v, h => by simp [okB] at h
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; try omega)

theorem okFields_sound (p : Program) : ∀ (fts : List (String × Ty)) (fvs : List (String × Val)),
    okFields fts fvs = true → WTFields p fts fvs ∧ HasTyFields fts fvs
  | [], [], _ => ⟨.nil, .nil⟩
  | (f, t) :: fts, (g, v) :: fvs, h => by
      simp only [okFields, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      subst h1
      have a := okB_sound p t v h2
      have b := okFields_sound p fts fvs h3
      exact ⟨.cons a.1 b.1, .cons a.2 b.2⟩
  | [], _ :: _, h => by simp [okFields] at h
  | _ :: _, [], h => by simp [okFields] at h
termination_by fts => sizeOf fts
decreasing_by all_goals (simp_wf; try omega)

theorem okMember_sound (p : Program) : ∀ (ms : List (String × Ty)) (tag : String) (q : Val),
    okMember ms tag q = true → ∃ t, ms.lookup tag = some t ∧ WT p t q ∧ HasTy t q
  | [], _, _, h => by simp [okMember] at h
  | (f, t) :: ms, tag, q, h => by
      by_cases hf : (f == tag) = true
      · have h' : okB t q = true := by simpa [okMember, hf] using h
        have := okB_sound p t q h'
        have he := beq_iff_eq.mp hf
        subst he
        exact ⟨t, by simp [List.lookup], this.1, this.2⟩
      · have h' : okMember ms tag q = true := by simpa [okMember, hf] using h
        obtain ⟨t', hl, hw, ht⟩ := okMember_sound p ms tag q h'
        have hf2 : (tag == f) = false := by
          cases h2 : tag == f
          · rfl
          · exact absurd (by rw [beq_iff_eq] at h2 ⊢; exact h2.symm) hf
        exact ⟨t', by simp [List.lookup, hf2, hl], hw, ht⟩
termination_by ms => sizeOf ms
decreasing_by all_goals (simp_wf; try omega)
end

/-- The `ensure` of a gateway's `is external` binding (R-16-EXT-2) holds of the answer `v` to the
call with arguments `vs`: each clause is evaluated with the parameters (`pnames`) and `result`
bound, in a program with no function and no gateway, so a clause that calls one, is stuck, panics or
is not `true` fails. An answer that fails is a `ForeignFault`. -/
def ensureOk (gw : Gateway) (vs : List Val) (v : Val) : Bool :=
  gw.ensure.all fun e =>
    let cx : Ctx := ⟨{ fns := [], main := "" }, noGateways⟩
    let m : M Val := do
      for (x, a) in gw.pnames.zip vs do declare x none a
      declare "result" none v
      evalExpr cx 1000 e
    match (m.run.run {}).1 with
    | .ok (.bool true) => true
    | _ => false

/-- The filter on one answer `r` of gateway `g` called with arguments `vs`. -/
def guardAns (p : Program) (g : String) (vs : List Val) : GwResult → GwResult
  | .value v =>
      match p.gateways.find? (·.name == g) with
      | some gw => if v.fitsB && !gw.result.hasHandle && okB gw.result v && ensureOk gw vs v then .value v else .foreignFault
      | none => if v.fitsB then .value v else .foreignFault
  | .newHandle =>
      match p.gateways.find? (·.name == g) with
      | some gw => match gw.result with
          | .handle _ => .newHandle
          | _ => .foreignFault
      | none => .newHandle
  | .foreignFault => .foreignFault
  | .raise grp =>
      if (grp == .stackExhausted || grp == .allocationFailure) && (p.gateways.find? (·.name == g)).isNone
      then .raise grp else .foreignFault

/-- **The guarded oracle.** `o`'s answers, filtered: a value is passed on only when it fits, and for
a declared gateway has a handle-free result type and is a value of it (`okB`); a fresh handle only
for a handle-result gateway; a release raise only for a group a release can raise, under the
reserved name no gateway has. Every other answer is a `ForeignFault`. -/
def guardOracle (p : Program) (o : Oracle) : Oracle := fun g vs k => guardAns p g vs (o g vs k)

/-- What `OracleSound` says of one answer. -/
def AnsSound (p : Program) (g : String) : GwResult → Prop
  | .value v => Fits v ∧ ∀ gw, p.gateways.find? (·.name == g) = some gw →
        gw.result.hasHandle = false ∧ WT p gw.result v ∧ HasTy gw.result v
  | .newHandle => ∀ gw, p.gateways.find? (·.name == g) = some gw → ∃ nm, gw.result = .handle nm
  | .foreignFault => True
  | .raise grp => ReleaseRaise grp ∧ p.gateways.find? (·.name == g) = none

theorem guardAns_sound (p : Program) (g : String) (vs : List Val) : ∀ r, AnsSound p g (guardAns p g vs r)
  | .foreignFault => trivial
  | .value v => by
      unfold guardAns
      cases hf : p.gateways.find? (·.name == g) with
      | none =>
          simp only []
          by_cases hc : v.fitsB = true
          · rw [ite_cond_eq_true _ _ (eq_true hc)]
            exact ⟨fitsB_fits hc, fun gw hg => by simp [hf] at hg⟩
          · rw [ite_cond_eq_false _ _ (eq_false hc)]; trivial
      | some gw0 =>
          simp only []
          by_cases hc : (v.fitsB && !gw0.result.hasHandle && okB gw0.result v && ensureOk gw0 vs v) = true
          · rw [ite_cond_eq_true _ _ (eq_true hc)]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hc
            refine ⟨fitsB_fits h1, fun gw hg => ?_⟩
            rw [hf] at hg
            cases hg
            have := okB_sound p gw0.result v h3
            exact ⟨h2, this.1, this.2⟩
          · rw [ite_cond_eq_false _ _ (eq_false hc)]; trivial
  | .newHandle => by
      unfold guardAns
      cases hf : p.gateways.find? (·.name == g) with
      | none => intro gw hg; simp [hf] at hg
      | some gw0 =>
          simp only []
          cases hr : gw0.result with
          | handle nm =>
              intro gw hg
              rw [hf] at hg
              cases hg
              exact ⟨nm, hr⟩
          | _ => trivial
  | .raise grp => by
      unfold guardAns
      simp only []
      by_cases hc : ((grp == .stackExhausted || grp == .allocationFailure) &&
          (p.gateways.find? (·.name == g)).isNone) = true
      · rw [ite_cond_eq_true _ _ (eq_true hc)]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
        exact ⟨hc.1, hc.2⟩
      · rw [ite_cond_eq_false _ _ (eq_false hc)]; trivial

/-- The guard makes every oracle sound: the trust premise of the headline theorems holds of the
guarded oracle of any `o`. -/
theorem guardOracle_sound (p : Program) (o : Oracle) : OracleSound ⟨p, guardOracle p o⟩ := by
  intro g vs k
  exact guardAns_sound p g vs (o g vs k)

/-- **T1 with T7 over every oracle** (finding #2043): a proven program, run from a `main` with no
parameters and no `require`, against the guarded oracle of any `o`, is never stuck and never ends
in a logic panic. -/
theorem t1_t7_guarded (p : Program) (o : Oracle) (fuel stack : Nat) (hp : Proof.provenProgram p = true)
    (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = [] ∧ fn.require = []) :
    (run p [] (guardOracle p o) fuel stack).notStuck = true ∧
      (run p [] (guardOracle p o) fuel stack).noLogicPanic = true :=
  t1_t7 p (guardOracle p o) fuel stack hp (guardOracle_sound p o) hmain

/-- **T2 over every oracle**: an accepted program with a parameterless `main` releases everything
it acquired, against the guarded oracle of any `o`. -/
theorem t2_guarded (p : Program) (o : Oracle) (fuel stack : Nat) (hacc : accepts p = true)
    (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = []) :
    (run p [] (guardOracle p o) fuel stack).allReleased = true :=
  t2_check p (guardOracle p o) fuel stack hacc (guardOracle_sound p o).typed hmain

/-- **T3 over every oracle**: the guard is a function of the answer, so two oracles that agree on
the calls of a run agree after the guard, and the run is the same. -/
theorem t3_guarded (p : Program) (args : List Val) (o1 o2 : Oracle) (fuel stack : Nat)
    (hag : Agree o1 o2 (run p args (guardOracle p o1) fuel stack).final.gwLog) :
    run p args (guardOracle p o2) fuel stack = run p args (guardOracle p o1) fuel stack :=
  t3 p args (guardOracle p o1) (guardOracle p o2) fuel stack (by
    intro q hq
    have := hag q hq
    simp only [guardOracle, this])

/-- The guard of the rewritten program is the guard of the original: `deloan` keeps the
gateways, so T5 over every oracle is T5 at `guardOracle p o`. -/
theorem guardOracle_deloan (p : Program) (o : Oracle) : guardOracle (Deloan.deloan p) o = guardOracle p o := rfl

open Deloan in
/-- **T5 over every oracle**: the loan elimination of a `Clean` program, run against the guard of the
same `o` (`guardOracle_deloan`), ends as the original does and leaves the same gateway log. -/
theorem t5_guarded (p : Program) (hc : Clean p) (args : List Val) (o : Oracle) (fuel stack : Nat)
    (hgood : (run p args (guardOracle p o) fuel stack).outcome.good) (fuel' : Nat) (hf : φ p fuel ≤ fuel') :
    (run (deloan p) args (guardOracle (deloan p) o) fuel' stack).outcome =
        (run p args (guardOracle p o) fuel stack).outcome ∧
      (run (deloan p) args (guardOracle (deloan p) o) fuel' stack).final.gwLog =
        (run p args (guardOracle p o) fuel stack).final.gwLog := by
  rw [guardOracle_deloan]
  have := t5 p hc args (guardOracle p o) fuel stack hgood fuel' hf
  exact ⟨this.1, this.2.2.2⟩

end Core
