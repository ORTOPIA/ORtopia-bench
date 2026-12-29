import Submission
import PlanGraph
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 680000
set_option maxRecDepth 2800
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
/- This proof only succeeds if the very same witness works in both graphs.
   Normalize conjunctions, harmless identities, guarded equalities and objectives.
   Failure to prove any component leaves the candidate undecided. -/
open WholeReference
theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  all_goals
    intro d hd x hx
    refine ⟨x, ?_, rfl, ?_⟩
    · first
      | exact hx
      | simpa only [WholeReference.model, submitted, and_assoc, and_comm, and_left_comm,
            forall_and, and_true, true_and, and_self, ge_iff_le, gt_iff_lt,
            sub_eq_zero, div_one, add_zero, zero_add, sub_zero, mul_one, one_mul,
            mul_zero, zero_mul, pow_two, add_assoc, add_left_comm, add_comm,
            mul_assoc, mul_left_comm, mul_comm] using hx
    · first
      | rfl
      | (simp only [WholeReference.model, submitted, div_one, add_zero,
           zero_add, sub_zero, mul_one, one_mul, zero_mul, mul_zero,
           add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
         <;> first | rfl | ring1)
#print axioms verified
