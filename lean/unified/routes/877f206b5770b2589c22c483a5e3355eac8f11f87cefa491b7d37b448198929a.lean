import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p

namespace OrtopiaOpen
open Lean Meta Elab Tactic
private def expandSelected (target : Expr) (ids : List String) : MetaM Expr :=
  Meta.transform target (pre := fun e => do
    if let .const c _ := e.getAppFn then
      if let some user := privateToUserName? c then
        if ids.contains user.toString then
          if let some v ← unfoldDefinition? e then return .visit v
    return .continue)
elab "ortopia_open " id:ident " [" ns:ident,* "]" : tactic => withMainContext do
  let names := ns.getElems.toList.map fun i =>
    if i.getId.isAtomic then "WholeReference." ++ i.getId.toString else i.getId.toString
  let localId ← getFVarId id
  let typ ← inferType (mkFVar localId)
  let g ← (← getMainGoal).changeLocalDecl localId (← expandSelected typ names)
  let g ← g.withContext do g.change (← expandSelected (← g.getType) names)
  replaceMainGoal [g]
end OrtopiaOpen

namespace BusinessGraph
open ModelJudge
variable {I J P Q V : Type}

/-- The encoder is total on the original instances. The decoder can read
    private variables, but cannot alter their feasibility or objective. -/
def Across (a : Model I P V) (b : Model J Q V) (encode : I → J)
    (decode : (d : I) → b.Raw (encode d) → P) : Prop :=
  a.sense = b.sense ∧ ∀ d, a.accepts d → ∀ plan val,
    PlanGraph.Reachable a d plan val ↔
      ∃ y : b.Raw (encode d), b.feasible (encode d) y ∧
        decode d y = plan ∧ b.value (encode d) y = val

theorem viaEncoding (a : Model I P V) (b : Model J Q V) (encode : I → J)
    (decode : (d : I) → b.Raw (encode d) → P)
    (proof : PlanGraph.Equivalent a
      { Raw := fun i => b.Raw (encode i)
        accepts := fun i => b.accepts (encode i)
        feasible := fun i => b.feasible (encode i)
        observe := decode
        value := fun i => b.value (encode i)
        sense := b.sense }) : Across a b encode decode := proof

/-- Some input formats admit multiple encodings (e.g. a permutation of
    records or a choice of padding). The association is fixed by the judge;
    prove coverage and preserve each observable for EVERY related encoding.
    There is no equality of input types, no converse coverage of irrelevant
    encodings, and no test on the mere intersection of the two domains. -/
structure Related (a : Model I P V) (b : Model J Q V) (same : I → J → Prop)
    (decode : I → (j : J) → b.Raw j → P) : Prop where
  covers : ∀ i, a.accepts i → ∃ j, same i j
  sense : a.sense = b.sense
  graph : ∀ i, a.accepts i → ∀ j, same i j → ∀ plan val,
    PlanGraph.Reachable a i plan val ↔
      ∃ y : b.Raw j, b.feasible j y ∧ decode i j y = plan ∧ b.value j y = val

theorem ofRelated {a : Model I P V} {b : Model J Q V} {same : I → J → Prop}
    {decode : I → (j : J) → b.Raw j → P}
    (rel : Related a b same decode) (encode : I → J)
    (represents : ∀ d, a.accepts d → same d (encode d)) :
    Across a b encode (fun d => decode d (encode d)) :=
  ⟨rel.sense, fun d hd => rel.graph d hd (encode d) (represents d hd)⟩

end BusinessGraph

namespace Reload
open WholeReference
def swapPeriod {p : Parameter} (x : Plan p) : Plan p :=
  ⟨x.select, fun b l n m j u t => x.route b l n m j t u⟩
def output (p : GParam) := {submitted p with observe := fun _ y => swapPeriod (p:=p) y}
theorem excess (a : ℝ) : (if a > 0 then a else 0) = max 0 a := by
  split
  · exact (max_eq_right (le_of_lt (by assumption))).symm
  · exact (max_eq_left (le_of_not_gt (by assumption))).symm
theorem reorder (a b : Prop) [Decidable a] [Decidable b] (r : ℝ) :
    (if a ∧ b then r else 0) = (if b ∧ a then r else 0) := by
  by_cases h : a <;> by_cases h' : b <;> simp [h,h']
theorem mask {n : Nat} (a b c : Fin n) (r : ℝ) :
    (if b.val ≤ c.val ∧ b.val ≥ a.val then r else 0) = (if a ≤ b ∧ b ≤ c then r else 0) :=
  reorder _ _ _
theorem feas (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).feasible d (swapPeriod x) ↔ (submitted p).feasible d x := by
  simp only [gold,WholeReference.model,WholeReference.feasible,swapPeriod,submitted,
             bit,arrivals,mask,mul_one,Finset.mul_sum,mul_ite,mul_zero]
  constructor
  · rintro ⟨s,c,b,f⟩
    exact ⟨s,fun m j l u a n t => f a l n m j t u,c,b⟩
  · rintro ⟨s,f,c,b⟩
    exact ⟨s,c,b,fun a l n m j t u => f m j l u a n t⟩
theorem val (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).value d (swapPeriod x) = (submitted p).value d x := by
  simp only [gold,WholeReference.model,WholeReference.objective,swapPeriod,submitted,
      penaltyCost,arrivals,bit,excess,mask,mul_one,Finset.mul_sum,mul_ite,ite_mul,
      mul_zero,zero_mul,mul_assoc]
  <;> rfl
theorem decoded (p : GParam) : PlanGraph.Equivalent (gold p) (output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x hx => ⟨swapPeriod x,(feas p d (swapPeriod x)).mp hx,rfl,(val p d (swapPeriod x)).symm⟩
  · exact fun d _ y hy => ⟨swapPeriod y,(feas p d y).mpr hy,rfl,val p d y⟩
end Reload


theorem verifiedAcross (p : GParam) :
    BusinessGraph.Across (gold p) (submitted p) id (fun _ y => Reload.swapPeriod (p:=p) y) :=
  BusinessGraph.viaEncoding _ _ _ _ (Reload.decoded p)
end
#print axioms verifiedAcross

#check verifiedAcross

#check verifiedAcross
