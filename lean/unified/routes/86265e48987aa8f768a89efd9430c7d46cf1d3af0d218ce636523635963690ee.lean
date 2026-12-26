import Predicates
import PlanGraph
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5400
variable {p : Parameter}

theorem identical (d : Input p) (x : Decision p) :
    (submitted p).feasible d x ↔ (model p).feasible d x := by
  simp only [submitted,model,feasible,actual_constraint,sub0,sub1,sub2,
    forall_and,mul_zero,add_zero,true_and,and_assoc,ge_iff_le]

theorem firstOnly (d : Input p) (x : Decision p) :
    (submitted p).value d x = (model p).value d x := by
  unfold submitted model
  dsimp only [actual_objective,sub3]
  rw [Finset.sum_eq_single (0 : Hour)]
  · simp
  · intro i _ h
    simp only [nativeStageZero,if_neg h,zero_mul,Finset.sum_const_zero]
  · simp

theorem effective : ∀ p, PlanGraph.Equivalent (model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(identical d x).mpr h,rfl,firstOnly d x⟩
  · exact fun d _ x h => ⟨x,(identical d x).mp h,rfl,(firstOnly d x).symm⟩
end
#print axioms identical
#print axioms firstOnly
#print axioms effective
#check effective

example : ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
