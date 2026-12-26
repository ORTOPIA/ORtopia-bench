import Predicates
open WholeReference Pilot ModelJudge
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
noncomputable section
def guard0 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ((d.vehicleCap)) ≠ 0) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd
      exact ne_of_gt (show 0 < d.vehicleCap from hd)
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted
    rw [cover_input p d] at accepted
    try simp only [gold0, WholeReference.model, WholeReference.positiveLoad, WholeReference.serveOnce, WholeReference.facilityLimit, WholeReference.allocationLink, WholeReference.routeLink, WholeReference.countFleet, WholeReference.minimumFleet, WholeReference.domains, WholeReference.totalCost] at accepted
    have a0 := accepted
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown