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
namespace MakerDeviation
open WholeReference
open scoped BigOperators
variable {p : GParam}

theorem matrixRule (d : GInput p) (z : Retail p) (j : Store p) (g : Product p) :
    (∑ r, ∑ h, (d.sensitivity j g r h + (if j = r then d.sensitivity j g r h else 0))*z r h) =
      matrix d z j g := by
  unfold matrix
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro h _
  by_cases same : j = r
  · simp only [if_pos same, if_pos same.symm, two_mul]
  · simp only [if_neg same, if_neg (Ne.symm same), add_zero, one_mul]

theorem outputSum (y : Plan p) (i : Maker p) (g : Product p) :
    (∑ k, y.production k g) =
    y.production i g + ∑ k, if k=i then 0 else y.production k g := by
  have h : (∑ k, if k=i then y.production i g else (0:ℝ)) = y.production i g := by simp
  calc
    _ = ∑ k, ((if k=i then y.production i g else 0) + (if k=i then 0 else y.production k g)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k=i <;> simp [hk]
    _ = _ := by rw [Finset.sum_add_distrib,h]

theorem sameMarket (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted, gold, WholeReference.model, matrixRule]
  constructor
  · rintro ⟨⟨hp,hbalance,hslack⟩,best⟩
    refine ⟨hp,⟨fun j g => ⟨(hslack j g).2.1,(hslack j g).1,(hslack j g).2.2⟩,hbalance⟩,?_⟩
    rintro i u z w ⟨hu,hz,hw⟩
    let y : Plan p := ⟨fun k => if k=i then u else x.production k,z,w⟩
    have own : y.production i = u := if_pos rfl
    have other : ∀ k, k ≠ i → ∀ g, x.production k g = y.production k g := by
      intro k hk g
      simp only [y,if_neg hk]
    have block : feasibleBlock d y := by
      refine ⟨?_,?_,fun j g => ⟨(hz j g).2.1,(hz j g).1,(hz j g).2.2⟩⟩
      · intro k g
        by_cases hk : k=i
        · rw [hk,own]; exact hu g
        · rw [← other k hk g]; exact hp k g
      · intro g
        rw [outputSum y i g,own]
        refine Eq.trans ?_ (hw g)
        apply congrArg (fun r => u g + r)
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k=i
        · simp only [if_pos hk]
        · simp only [if_neg hk]
    have h := best i y block other
    unfold profit at h
    rw [own] at h
    exact h
  · rintro ⟨hp,⟨hslack,hbalance⟩,best⟩
    refine ⟨⟨hp,hbalance,fun j g => ⟨(hslack j g).2.1,(hslack j g).1,(hslack j g).2.2⟩⟩,?_⟩
    rintro i y ⟨hu,hw,hz⟩ other
    refine best i (y.production i) y.orders y.wholesale ⟨hu i,fun j g => ⟨(hz j g).2.1,(hz j g).1,(hz j g).2.2⟩,?_⟩
    intro g
    refine Eq.trans ?_ (hw g)
    rw [outputSum y i g]
    apply congrArg (fun r => y.production i g + r)
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k=i
    · simp only [if_pos hk]
    · simp only [if_neg hk]
      exact other k hk g
end MakerDeviation

theorem pointwise (p : GParam) (d : GInput p) (x : GPlan p) :
    ((gold p).feasible d x ↔ (submitted p).feasible d x) ∧
    (gold p).observe d x = (submitted p).observe d x ∧
    (gold p).value d x = WholeReference.profit d ((submitted p).observe d x) ∧
    (submitted p).value d x = (fun _ => (0:ℝ)) :=
  ⟨MakerDeviation.sameMarket d x,rfl,rfl,rfl⟩


/- The submission asks for equilibrium using a feasibility objective.
    Recover the entire manufacturer's profit vector from the reported
    output, wholesale prices and input cost, without reoptimizing. -/
open scoped BigOperators
def asProfit (p : GParam) :=
  {submitted p with
    value := fun d x i => ∑ g, (((submitted p).observe d x).wholesale g - d.cost i g) *
      ((submitted p).observe d x).production i g
    sense := ModelJudge.Sense.max}

/-- Conversely the declared feasibility score is constant. -/
def asFeasibility (p : GParam) :=
  {gold p with value := fun _ _ (_ : WholeReference.Maker p) => (0:ℝ), sense := ModelJudge.Sense.min}

theorem reverse (p : GParam) : PlanGraph.Equivalent (asFeasibility p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x hx => ⟨x,(MakerDeviation.sameMarket d x).mp hx,rfl,rfl⟩
  · exact fun d _ x hx => ⟨x,(MakerDeviation.sameMarket d x).mpr hx,rfl,rfl⟩

theorem raw (p : GParam) : ¬ PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.differentSense
  intro e
  cases e

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (asProfit p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x hx => ⟨x,(MakerDeviation.sameMarket d x).mp hx,rfl,rfl⟩
  · exact fun d _ x hx => ⟨x,(MakerDeviation.sameMarket d x).mpr hx,rfl,rfl⟩
end
#print axioms raw
#print axioms pointwise
#print axioms reverse
#print axioms effective

#check raw
#check pointwise
#check reverse
#check effective
