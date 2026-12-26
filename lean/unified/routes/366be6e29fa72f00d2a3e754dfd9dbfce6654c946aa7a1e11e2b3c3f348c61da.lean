import Predicates
open WholeReference Pilot ModelJudge
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
noncomputable section
def guard0 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → 0 ≤ (∑ idx3 : Fin (p.directions), (((x.sensitivity) (0 : Fin 6) idx3) * ((x.sensitivity) (0 : Fin 6) idx3)))) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd
      exact nativeSumNonnegative (fun _ => mul_self_nonneg _)
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted
    rw [cover_input p d] at accepted
    try simp only [gold0, WholeReference.model] at accepted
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
def guard1 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → 0 ≤ (∑ idx4 : Fin (p.directions), (((x.sensitivity) (0 : Fin 6) idx4) * ((x.sensitivity) (0 : Fin 6) idx4)))) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd
      exact nativeSumNonnegative (fun _ => mul_self_nonneg _)
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted
    rw [cover_input p d] at accepted
    try simp only [gold0, WholeReference.model] at accepted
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
def guard2 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → actual_constraint p d x → 0 ≤ (∑ idx6 : Fin (p.directions), (((x.sensitivity) (0 : Fin 6) idx6) * ((x.sensitivity) (0 : Fin 6) idx6)))) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd hx
      exact nativeSumNonnegative (fun _ => mul_self_nonneg _)
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted feasible
    rw [cover_input p d] at accepted
    try simp only [gold0, WholeReference.model] at accepted
    have a0 := accepted
    try simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, WholeReference.model] at feasible
    rcases feasible with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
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