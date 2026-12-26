import Predicates
open WholeReference Pilot ModelJudge
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
noncomputable section
def guard0 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → (((d.c)) + (∑ idx4 : Fin (p.nests), (∑ idx5 : Fin (p.pieces idx4), ((d.d) idx4 idx5)))) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, WholeReference.model, AssortScore.den] at accepted
    rcases accepted with ⟨a0, a1, a2⟩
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
def guard1 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ((d.c)) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, WholeReference.model, AssortScore.den] at accepted
    rcases accepted with ⟨a0, a1, a2⟩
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
def guard2 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p.products)), ((d.c)) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, WholeReference.model, AssortScore.den] at accepted
    rcases accepted with ⟨a0, a1, a2⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard3 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p.nests)), ∀ (idx1 : Fin (p.pieces idx0)), ((d.c)) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0 idx1
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, WholeReference.model, AssortScore.den] at accepted
    rcases accepted with ⟨a0, a1, a2⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair0_idx1 : _ ∧ _ := a0 idx1; obtain ⟨boundL0_idx1, boundR0_idx1⟩ := pair0_idx1)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair1_idx1 : _ ∧ _ := a1 idx1; obtain ⟨boundL1_idx1, boundR1_idx1⟩ := pair1_idx1)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair2_idx1 : _ ∧ _ := a2 idx1; obtain ⟨boundL2_idx1, boundR2_idx1⟩ := pair2_idx1)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown