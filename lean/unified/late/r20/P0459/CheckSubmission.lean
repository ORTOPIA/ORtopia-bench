import PlanGraph
import Submission
open WholeReference
set_option autoImplicit false
theorem stepIff {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) (k : Nat) :
    stepValid d π ω k ↔ Manuscript.qualifies d π ω k := by
  cases h : (trace d π ω k).terminal <;>
    simp only [stepValid, allowed, Manuscript.qualifies, trace, h, post,
      Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, false_implies,
      true_implies, true_and, and_true, and_assoc]
theorem feasibleIff (p : Parameter) (d : Input p) (π : Plan p) :
    (model p).feasible d π ↔ (submitted p).feasible d π := by
  simp only [model, submitted, feasible, stepIff, ends]
  rfl

theorem wholeVerified : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(feasibleIff p d x).mp h,rfl,rfl⟩
  · intro d _ x h
    exact ⟨x,(feasibleIff p d x).mpr h,rfl,Eq.symm (rfl)⟩
#print axioms wholeVerified
