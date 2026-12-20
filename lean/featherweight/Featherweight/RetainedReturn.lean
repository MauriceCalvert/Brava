import Featherweight.PartKeepRun
import Featherweight.EnsAtom

namespace Core.Proof

open Core

theorem FV.congrReads {look look' : String → Option Val} {c : Expr} {w : Val}
    (h : FV look c w) (agree : ∀ x ∈ clauseReads c, look' x = look x) : FV look' c w := by
  induction h with
  | val v hf => exact .val v hf
  | var x v hx => exact .var x v ((agree x (by simp [clauseReads])).trans hx)
  | field e f nm fvs w _ hf ih =>
      exact .field e f nm fvs w (ih (by simpa [clauseReads] using agree)) hf
  | prim1 op a va w ha ho _ hp ih =>
      exact .prim1 op a va w ha ho (ih (by simpa [clauseReads] using agree)) hp
  | prim2 op a b va vb w ha ho _ _ hp iha ihb =>
      exact .prim2 op a b va vb w ha ho
        (iha fun x hx => agree x (by simp [clauseReads, hx]))
        (ihb fun x hx => agree x (by simp [clauseReads, hx])) hp
  | andF a b _ ih => exact .andF a b (ih fun x hx => agree x (by simp [clauseReads, hx]))
  | andT a b w _ _ iha ihb =>
      exact .andT a b w
        (iha fun x hx => agree x (by simp [clauseReads, hx]))
        (ihb fun x hx => agree x (by simp [clauseReads, hx]))
  | orT a b _ ih => exact .orT a b (ih fun x hx => agree x (by simp [clauseReads, hx]))
  | orF a b w _ _ iha ihb =>
      exact .orF a b w
        (iha fun x hx => agree x (by simp [clauseReads, hx]))
        (ihb fun x hx => agree x (by simp [clauseReads, hx]))

def clauseField (env : List (String × Binding)) (src : String) (f : String) : Option Val :=
  RelDom.pathValA env (src, [f])

private theorem fvConjuncts_aux {look : String → Option Val} :
    ∀ (n : Nat) (c : Expr), sizeOf c < n →
      (FV look c (.bool true) ↔ ∀ leaf ∈ flattenConjuncts c, FV look leaf (.bool true))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, hs => by
      unfold flattenConjuncts
      split
      · rename_i left right
        have hleft := fvConjuncts_aux (look := look) n left (by simp at hs ⊢; omega)
        have hright := fvConjuncts_aux (look := look) n right (by simp at hs ⊢; omega)
        constructor
        · intro h leaf hm
          rcases List.mem_append.mp hm with hm | hm
          · cases h with
            | prim2 _ _ _ _ _ _ h _ _ _ => exact (h rfl).elim
            | andT _ _ _ hl _ => exact hleft.mp hl leaf hm
          · cases h with
            | prim2 _ _ _ _ _ _ h _ _ _ => exact (h rfl).elim
            | andT _ _ _ _ hr => exact hright.mp hr leaf hm
        · intro h
          exact .andT left right _ (hleft.mpr fun leaf hm => h leaf (List.mem_append_left _ hm))
            (hright.mpr fun leaf hm => h leaf (List.mem_append_right _ hm))
      · simp

theorem fvConjuncts {look : String → Option Val} {c : Expr} :
    FV look c (.bool true) ↔ ∀ leaf ∈ flattenConjuncts c, FV look leaf (.bool true) :=
  fvConjuncts_aux _ c (Nat.lt_succ_self _)

private theorem fvFalseConjunct_aux {look : String → Option Val} :
    ∀ (n : Nat) (c : Expr), sizeOf c < n → FV look c (.bool false) →
      ∃ leaf ∈ flattenConjuncts c, FV look leaf (.bool false)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, c, hs, falseValue => by
      unfold flattenConjuncts
      split
      · rename_i left right
        cases falseValue with
        | prim2 _ _ _ _ _ _ h _ _ _ => exact (h rfl).elim
        | andF _ _ hl =>
            have small : sizeOf left < n := by simp at hs ⊢; omega
            obtain ⟨leaf, hm, h⟩ := fvFalseConjunct_aux n left small hl
            exact ⟨leaf, List.mem_append_left _ hm, h⟩
        | andT _ _ _ _ hr =>
            have small : sizeOf right < n := by simp at hs ⊢; omega
            obtain ⟨leaf, hm, h⟩ := fvFalseConjunct_aux n right small hr
            exact ⟨leaf, List.mem_append_right _ hm, h⟩
      · exact ⟨c, by simp, falseValue⟩

/-- Refuting the expanded invariant requires refuting one actually evaluated
    clause. This form fits the existing `¬ Evals … false` ensure theorem. -/
theorem fvFalseConjunct {look : String → Option Val} {c : Expr}
    (falseValue : FV look c (.bool false)) :
    ∃ leaf ∈ flattenConjuncts c, FV look leaf (.bool false) :=
  fvFalseConjunct_aux _ c (Nat.lt_succ_self _) falseValue

private def clauseEnv (look : String → Option Val) (names : List String) : List (String × Binding) :=
  names.map fun x => (x, ⟨none, look x⟩)

private theorem clauseEnvLookup (look : String → Option Val) (x : String) :
    ∀ names, (clauseEnv look names).lookup x =
      if x ∈ names then some ⟨none, look x⟩ else none
  | [] => rfl
  | y :: ys => by
      by_cases he : x = y
      · subst he; simp [clauseEnv]
      · have e : (x == y) = false := by simpa using he
        change ((y, ⟨none, look y⟩) :: clauseEnv look ys).lookup x = _
        simp [List.lookup_cons, e, he, clauseEnvLookup look x ys]

/-- A call-free valuation cannot witness two results for one clause. -/
theorem FV.deterministic {cx : Ctx} {look : String → Option Val} {c : Expr} {w w' : Val}
    (h : FV look c w) (h' : FV look c w') : w = w' := by
  let names := clauseReads c
  let s : St := {env := clauseEnv look names}
  let localLook := lkE s.env
  have agree : ∀ x ∈ clauseReads c, localLook x = look x := by
    intro x hx
    simp [localLook, s, lkE, clauseEnvLookup, names, hx]
  have flow := (h.congrReads agree).eval (cx := cx) (fdep c) (Nat.le_refl _) s (fun _ _ hv => hv)
  have flow' := (h'.congrReads agree).eval (cx := cx) (fdep c) (Nat.le_refl _) s (fun _ _ hv => hv)
  rw [flow] at flow'
  exact Except.ok.inj (congrArg Prod.fst flow')

private theorem clauseFieldShape_lookup (root f : String) :
    ∀ fields, (clauseFieldShape root fields).lookup f = if f ∈ fields then some (.field (.var root) f) else none
  | [] => rfl
  | g :: gs => by
      by_cases same : f = g
      · subst same; simp [clauseFieldShape]
      · have different : (f == g) = false := by simpa using same
        change ((g, .field (.var root) g) :: clauseFieldShape root gs).lookup f = _
        simp [List.lookup_cons, different, same, clauseFieldShape_lookup root f gs]

private theorem flattenClauseFields_aux (root : String) (fields : List String) :
    ∀ (n : Nat) (c : Expr), sizeOf c < n →
    flattenConjuncts (substE (clauseFieldShape root fields) c) =
      (flattenConjuncts c).map (substE (clauseFieldShape root fields))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, hs => by
      cases c with
      | var x =>
          simp only [substE, flattenConjuncts, List.map_cons, List.map_nil]
          rw [clauseFieldShape_lookup]
          split <;> rfl
      | prim op args =>
          cases args with
          | nil => cases op <;> rfl
          | cons a rest =>
              cases rest with
              | nil => cases op <;> rfl
              | cons b rest' =>
                  cases rest' with
                  | nil =>
                      cases op <;> try rfl
                      simp only [substE, flattenConjuncts, List.map_append]
                      rw [flattenClauseFields_aux root fields n a (by simp at hs ⊢; omega),
                        flattenClauseFields_aux root fields n b (by simp at hs ⊢; omega)]
                  | cons _ _ => cases op <;> rfl
      | _ => rfl

/-- Instantiating formal field names keeps the exact ordered conjunction plan. -/
theorem flattenClauseFields (root : String) (fields : List String) (c : Expr) :
    flattenConjuncts (substE (clauseFieldShape root fields) c) =
      (flattenConjuncts c).map (substE (clauseFieldShape root fields)) :=
  flattenClauseFields_aux root fields _ c (Nat.lt_succ_self _)

private theorem predOkFlattenAux (fields : List String) :
    ∀ (n : Nat) (c : Expr), sizeOf c < n → predOk fields c = true →
      ∀ leaf ∈ flattenConjuncts c, predOk fields leaf = true
  | 0, _, small, _, _, _ => absurd small (Nat.not_lt_zero _)
  | n + 1, c, size, supported, leaf, membership => by
      unfold flattenConjuncts at membership
      split at membership
      · rename_i a b
        simp only [predOk, Bool.and_eq_true] at supported
        rcases List.mem_append.mp membership with left | right
        · exact predOkFlattenAux fields n a (by simp at size ⊢; omega) supported.1.2 leaf left
        · exact predOkFlattenAux fields n b (by simp at size ⊢; omega) supported.2 leaf right
      · rwa [List.mem_singleton.mp membership]

theorem predOkFlatten {fields : List String} {c : Expr} (supported : predOk fields c = true) :
    ∀ leaf ∈ flattenConjuncts c, predOk fields leaf = true :=
  predOkFlattenAux fields _ c (Nat.lt_succ_self _) supported

private theorem fvReadFieldsAux (env : List (String × Binding)) (root : String) (fields : List String) :
    ∀ (n : Nat) (c : Expr) (w : Val), sizeOf c < n → predOk fields c = true →
      FV (lkE env) (substE (clauseFieldShape root fields) c) w →
      FV (clauseField env root) c w
  | 0, _, _, small, _, _ => absurd small (Nat.not_lt_zero _)
  | n + 1, c, w, size, supported, value => by
      cases c with
      | var x =>
          have hm : x ∈ fields := List.contains_iff_mem.mp supported
          simp only [substE, clauseFieldShape_lookup, hm, ↓reduceIte, Option.getD_some] at value
          cases value with
          | field _ _ nm fvs _ receiver hv =>
              cases receiver with
              | var _ _ h =>
                  apply FV.var x w
                  change RelDom.stepV (lkE env root) x = some w
                  rw [h]
                  exact hv
      | val v =>
          simp only [substE] at value
          cases value with
          | val _ fit => exact .val _ fit
      | field a f =>
          have ok : predOk fields a = true := supported
          have small : sizeOf a < n := by simp at size ⊢; omega
          simp only [substE] at value
          cases value with
          | field _ _ nm fvs _ receiver hv =>
              exact .field a f nm fvs w (fvReadFieldsAux env root fields n a _ small ok receiver) hv
      | prim op args =>
          match args with
          | [] | _ :: _ :: _ :: _ =>
              cases op <;> simp [predOk] at supported
          | [a] =>
              have ok : predOk fields a = true := by
                simp only [predOk, Bool.and_eq_true] at supported
                exact supported.2
              have small : sizeOf a < n := by simp at size ⊢; omega
              simp only [substE] at value
              cases value with
              | prim1 _ _ va _ na no evaluated prim =>
                  exact .prim1 op a va w na no (fvReadFieldsAux env root fields n a _ small ok evaluated) prim
          | [a, b] =>
              simp only [predOk, Bool.and_eq_true] at supported
              have smallA : sizeOf a < n := by simp at size ⊢; omega
              have smallB : sizeOf b < n := by simp at size ⊢; omega
              have readA := fun va => fvReadFieldsAux env root fields n a va smallA supported.1.2
              have readB := fun vb => fvReadFieldsAux env root fields n b vb smallB supported.2
              simp only [substE] at value
              cases value with
              | prim2 _ _ _ va vb _ na no ea eb pr => exact .prim2 op a b va vb w na no (readA _ ea) (readB _ eb) pr
              | andF _ _ ea => exact .andF a b (readA _ ea)
              | andT _ _ _ ea eb => exact .andT a b w (readA _ ea) (readB _ eb)
              | orT _ _ ea => exact .orT a b (readA _ ea)
              | orF _ _ _ ea eb => exact .orF a b w (readA _ ea) (readB _ eb)
      | _ => simp [predOk] at supported

/-- Read the expanded expression as a clause over its formal field valuation. -/
theorem fvReadFields {env : List (String × Binding)} {root : String} {fields : List String}
    {c : Expr} {w : Val} (supported : predOk fields c = true)
    (value : FV (lkE env) (substE (clauseFieldShape root fields) c) w) :
    FV (clauseField env root) c w :=
  fvReadFieldsAux env root fields _ c w (Nat.lt_succ_self _) supported value

private theorem substFieldReceiverAux (temp dst : String) (fields : List String) :
    ∀ (n : Nat) (c : Expr), sizeOf c < n → predOk fields c = true →
      substE [(temp, .var dst)] (substE (clauseFieldShape temp fields) c) =
        substE (clauseFieldShape dst fields) c
  | 0, _, small, _ => absurd small (Nat.not_lt_zero _)
  | n + 1, c, size, supported => by
      cases c with
      | var x =>
          have hm : x ∈ fields := List.contains_iff_mem.mp supported
          simp [substE, clauseFieldShape_lookup, hm]
      | val _ => rfl
      | field a f =>
          have valid : predOk fields a = true := supported
          have small : sizeOf a < n := by simp at size ⊢; omega
          simp only [substE, substFieldReceiverAux temp dst fields n a small valid]
      | prim op args =>
          match args with
          | [] | _ :: _ :: _ :: _ =>
              cases op <;> simp [predOk] at supported
          | [a] =>
              have ok : predOk fields a = true := by
                simp only [predOk, Bool.and_eq_true] at supported
                exact supported.2
              have small : sizeOf a < n := by simp at size ⊢; omega
              simp only [substE, substFieldReceiverAux temp dst fields n a small ok]
          | [a,b] =>
              simp only [predOk, Bool.and_eq_true] at supported
              have smallA : sizeOf a < n := by simp at size ⊢; omega
              have smallB : sizeOf b < n := by simp at size ⊢; omega
              simp only [substE, substFieldReceiverAux temp dst fields n a smallA supported.1.2,
                substFieldReceiverAux temp dst fields n b smallB supported.2]
      | _ => simp [predOk] at supported

theorem substFieldReceiver (temp dst : String) (fields : List String) {c : Expr}
    (supported : predOk fields c = true) :
    substE [(temp, .var dst)] (substE (clauseFieldShape temp fields) c) =
      substE (clauseFieldShape dst fields) c :=
  substFieldReceiverAux temp dst fields _ c (Nat.lt_succ_self _) supported

/-- One canonical field reading certifies the wrapper expansion at any receiver. -/
theorem wrapperFieldExpansion {p : Program} {wrapper temp : String} {definition : Fn}
    {fields : List String} {c raw : Expr}
    (found : p.fns.find? (·.name == wrapper) = some definition)
    (header : predHdr definition false = some raw)
    (paramNames : definition.params.map (·.name) = [temp])
    (expanded : flatX (callK p (predDepth - 1) true) [temp] raw =
      some (substE (clauseFieldShape temp fields) c))
    (supported : predOk fields c = true) (receiver : String) :
    callK p predDepth false wrapper [.var receiver] =
      some (substE (clauseFieldShape receiver fields) c) := by
  have one : definition.params.length = 1 := by
    have sized := congrArg List.length paramNames
    simpa using sized
  rw [show predDepth = (predDepth - 1) + 1 from rfl, callK]
  simp [found, header, one, paramNames, expanded, substFieldReceiver _ _ _ supported]

private theorem wrapperFV {cx : Ctx} {wrapper root : String} {fields : List String}
    {c : Expr} {env : List (String × Binding)} {w : Val}
    (shape : callK cx.prog predDepth false wrapper [.var root] =
      some (substE (clauseFieldShape root fields) c))
    (value : Evals cx env (.call wrapper [.var root]) w) :
    FV (lkE env) (substE (clauseFieldShape root fields) c) w := by
  obtain ⟨n, s, s', henv, h⟩ := value
  obtain ⟨_, proof⟩ := callK_sound n predDepth false (fun _ => true) wrapper [.var root]
    _ (by intro a ha; have same := List.mem_singleton.mp ha; subst a; rfl)
    shape s w s' h
  subst env
  exact proof (lkE s.env) (fun _ _ _ hv => hv)

/-- The whole ensured wrapper cannot evaluate to false if every affected
    clause is checked and every other clause reads identical field values. -/
theorem retainedWrapperNoFalse {cx : Ctx} {wrapper src dst : String} {fields preserved : List String}
    {c : Expr} {entry result : List (String × Binding)}
    (sourceShape : callK cx.prog predDepth false wrapper [.var src] =
      some (substE (clauseFieldShape src fields) c))
    (returnShape : callK cx.prog predDepth false wrapper [.var dst] =
      some (substE (clauseFieldShape dst fields) c))
    (supported : ∀ leaf ∈ flattenConjuncts c, predOk fields leaf = true)
    (input : Evals cx entry (.call wrapper [.var src]) (.bool true))
    (agree : ∀ f ∈ preserved, clauseField result dst f = clauseField entry src f)
    (affected : ∀ leaf ∈ flattenConjuncts c, (¬ ∀ f ∈ clauseReads leaf, f ∈ preserved) →
      ¬ Evals cx result (substE (clauseFieldShape dst fields) leaf) (.bool false)) :
    ¬ Evals cx result (.call wrapper [.var dst]) (.bool false) := by
  intro falseValue
  obtain ⟨bad, membership, falseLeaf⟩ := fvFalseConjunct (wrapperFV returnShape falseValue)
  rw [flattenClauseFields] at membership
  obtain ⟨leaf, hm, rfl⟩ := List.mem_map.mp membership
  by_cases kept : ∀ f ∈ clauseReads leaf, f ∈ preserved
  · have origMem : substE (clauseFieldShape src fields) leaf ∈
        flattenConjuncts (substE (clauseFieldShape src fields) c) := by
      rw [flattenClauseFields]
      exact List.mem_map_of_mem hm
    have initial := fvReadFields (supported leaf hm) (fvConjuncts.mp (wrapperFV sourceShape input) _ origMem)
    have output := fvReadFields (supported leaf hm) falseLeaf
    have equality := FV.deterministic (cx := cx)
      (initial.congrReads fun f hf => agree f (kept f hf)) output
    cases equality
  · let s : St := {env := result}
    have discharge := falseLeaf.eval (cx := cx) _ (Nat.le_refl _) s (fun _ _ hv => hv)
    exact affected leaf hm kept ⟨_, s, s, rfl, discharge⟩

theorem forwardedFields_spec (receiver : String) :
    ∀ {args names}, forwardedFields receiver args = some names →
      args = names.map (fun f => .field (.var receiver) f)
  | [], _, h => by simp [forwardedFields] at h; subst_vars; rfl
  | arg :: rest, _, h => by
      cases arg <;> try simp [forwardedFields] at h
      case field e f =>
        cases e <;> try simp [forwardedFields] at h
        case var x =>
          obtain ⟨same, tail, htail, rfl⟩ := h
          rw [List.map_cons, same, forwardedFields_spec receiver htail]

private theorem wrapperFieldsZip (receiver : String) : ∀ fields,
    fields.zip (fields.map (fun f => Expr.field (.var receiver) f)) = clauseFieldShape receiver fields
  | [] => rfl
  | f :: fs => by rw [List.map_cons, List.zip_cons_cons, wrapperFieldsZip receiver fs]; rfl

private theorem innerFieldExpansion {p : Program} {inner receiver : String} {definition : Fn}
    {fields : List String} {args : List Expr} {raw body : Expr}
    (found : p.fns.find? (·.name == inner) = some definition)
    (header : predHdr definition true = some raw)
    (names : definition.params.map (·.name) = fields)
    (forward : forwardedFields receiver args = some fields)
    (expanded : flatX (callK p (predDepth - 2) true) fields raw = some body) :
    callK p (predDepth - 1) true inner args =
      some (substE (clauseFieldShape receiver fields) body) := by
  have namesLength := congrArg List.length names
  rw [List.length_map] at namesLength
  rw [show predDepth - 1 = (predDepth - 2) + 1 from rfl, callK]
  rw [forwardedFields_spec receiver forward]
  simp [found, header, names, namesLength, expanded, wrapperFieldsZip]

theorem invariantFieldBody_spec {p : Program} {wrapper : String} {t : Ty} {fields : List String} {body : Expr}
    (h : invariantFieldBody p wrapper t fields = some body) :
    predOk fields body = true ∧ ∀ receiver, callK p predDepth false wrapper [.var receiver] =
      some (substE (clauseFieldShape receiver fields) body) := by
  unfold invariantFieldBody at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, definition, found, h⟩ := h
  split at h
  · rename_i receiver params
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, guardBody, header, h⟩ := h
    split at h
    · rename_i inner args
      simp only [Option.bind_eq_some_iff, Option.pure_apply] at h
      obtain ⟨helper, helperFound, _, named, _, forward, raw, innerHeader, canonical, expanded, _, supported, final⟩ := h
      have equality := Option.some.inj final
      subst body
      have names : helper.params.map (·.name) = fields := by
        unfold guard at named
        split at named
        · rename_i both
          simp only [Bool.and_eq_true, beq_iff_eq] at both
          exact both.1
        · cases named
      have hforward : forwardedFields receiver.name args = some fields := by
        unfold guard at forward
        split at forward
        · exact beq_iff_eq.mp ‹_›
        · cases forward
      have good : predOk fields canonical = true := by
        unfold guard at supported
        split at supported
        · assumption
        · cases supported
      refine ⟨good, fun target => ?_⟩
      apply wrapperFieldExpansion (temp := receiver.name) found header (by simp [params]) _ good target
      have expansion := innerFieldExpansion helperFound innerHeader names hforward expanded
      have argsEq := forwardedFields_spec receiver.name hforward
      have paths : args.all (isPath [receiver.name].contains) = true := by
        rw [argsEq]
        simp [List.all_map, Function.comp_def, isPath]
      simp [flatX, paths, expansion]
    · cases h
  · cases h

theorem returnInvariantPlan_spec {fc : PCx} {t : Ty} {returned : Expr} {plan : ReturnInvariantPlan}
    (h : returnInvariantPlan fc t returned = some plan) :
    fc.fn.ensure = .call plan.wrapper [.var "result"] :: plan.others ∧
    plan.param ∈ fc.fn.params ∧ plan.param.name ∉ assignedIn fc.fn.body ∧
    .call plan.wrapper [.var plan.param.name] ∈ fc.fn.require ∧
    plan.copied = copiedFields plan.param.name t returned ∧ plan.copied ≠ [] ∧
    invariantFieldBody fc.prog plan.wrapper t plan.fields = some plan.body := by
  unfold returnInvariantPlan at h
  split at h
  · rename_i recName typedFields
    split at h
    · rename_i wrapper others he
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨body, hb, ⟨param, copied⟩, picked, constructed⟩ := h
      change some {wrapper, param, fields := typedFields.map Prod.fst, copied, body, others} = some plan at constructed
      cases constructed
      obtain ⟨before, q, after, atParam, selected, _⟩ := List.findSome?_eq_some_iff.mp picked
      simp only [guard, Bool.and_eq_true] at selected
      split at selected
      · rename_i eligible
        split at selected
        · rename_i required
          split at selected
          · rename_i nonempty
            split at selected
            · have eq : (q, copiedFields q.name (.record recName typedFields) returned) = (param, copied) :=
                Option.some.inj selected
              cases eq
              rcases List.any_eq_true.mp required with ⟨clause, hc, call⟩
              have same : clause = .call wrapper [.var param.name] := by
                unfold isInvariantCall at call
                split at call
                · simp only [Bool.and_eq_true, beq_iff_eq] at call
                  obtain ⟨rfl, rfl⟩ := call
                  rfl
                · cases call
              exact ⟨he, by simp [atParam], by simpa using eligible.2, same ▸ hc, rfl,
                by simpa using nonempty, hb⟩
            · cases selected
          · cases selected
        · cases selected
      · cases selected
    · cases h
  · cases h

theorem proveReturnEnsures_evidence {cx : Ctx} {fc : PCx} {fs : RelDom.Facts} {kv : Option Val}
    {st : AState} {a : AVal} {rf : RelDom.Facts} {t : Ty} {returned : Expr}
    {n : Nat} {s s' : St} {v0 v : Val}
    (checked : proveReturnEnsures fc fs kv st a rf t returned = .ok ())
    (run : (ExceptT.run (evalExpr cx n returned)).run s = (.ok v0, s'))
    (conformed : ConfOK t v0 v) : ReturnEnsuresEvidence fc t v s.env fs kv st a rf := by
  unfold proveReturnEnsures at checked
  split at checked
  · exact .inl checked
  · rename_i plan shape
    split at checked
    · rename_i proved
      have spec := returnInvariantPlan_spec shape
      have fields := spec.2.2.2.2.1
      refine .inr ⟨returned, plan, shape, proved, ?_, ?_⟩
      · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil plan.copied spec.2.2.2.2.2.1
        let resultEnv := ("result", (⟨none, some v⟩ : Binding)) :: s.env
        obtain ⟨u, _, source, _, _⟩ := copied_field_value_views (env' := resultEnv) (dst := "result")
          run conformed (by simp [resultEnv]) f (fields ▸ hf)
        cases hl : (s.env.lookup plan.param.name).bind (·.val) with
        | some value => exact ⟨value, rfl⟩
        | none => simp [hl, RelDom.stepV] at source
      · intro f hf
        exact copied_path_to run conformed (by simp) f (fields ▸ hf) []
    · exact .inl checked

end Core.Proof
