import Predicates
open WholeReference Pilot ModelJudge
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
noncomputable section
def guard0 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p)), 0 ≤ ((((idx0).val) : ℝ) + (1 : ℝ))) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard1 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx1 : Fin (p)), (Real.sqrt ((((idx1).val) : ℝ) + (1 : ℝ))) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx1
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx1 : _ ∧ _ := a0 idx1; obtain ⟨boundL0_idx1, boundR0_idx1⟩ := pair0_idx1)
        try (have pair1_idx1 : _ ∧ _ := a1 idx1; obtain ⟨boundL1_idx1, boundR1_idx1⟩ := pair1_idx1)
        try (have pair2_idx1 : _ ∧ _ := a2 idx1; obtain ⟨boundL2_idx1, boundR2_idx1⟩ := pair2_idx1)
        try (have pair3_idx1 : _ ∧ _ := a3 idx1; obtain ⟨boundL3_idx1, boundR3_idx1⟩ := pair3_idx1)
        try (have pair4_idx1 : _ ∧ _ := a4 idx1; obtain ⟨boundL4_idx1, boundR4_idx1⟩ := pair4_idx1)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard2 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx1 : Fin (p)), 0 ≤ ((((idx1).val) : ℝ) + (1 : ℝ))) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx1
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx1 : _ ∧ _ := a0 idx1; obtain ⟨boundL0_idx1, boundR0_idx1⟩ := pair0_idx1)
        try (have pair1_idx1 : _ ∧ _ := a1 idx1; obtain ⟨boundL1_idx1, boundR1_idx1⟩ := pair1_idx1)
        try (have pair2_idx1 : _ ∧ _ := a2 idx1; obtain ⟨boundL2_idx1, boundR2_idx1⟩ := pair2_idx1)
        try (have pair3_idx1 : _ ∧ _ := a3 idx1; obtain ⟨boundL3_idx1, boundR3_idx1⟩ := pair3_idx1)
        try (have pair4_idx1 : _ ∧ _ := a4 idx1; obtain ⟨boundL4_idx1, boundR4_idx1⟩ := pair4_idx1)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard3 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx1 : Fin (p)), 0 ≤ ((((idx1).val) : ℝ) + (1 : ℝ))) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx1
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx1 : _ ∧ _ := a0 idx1; obtain ⟨boundL0_idx1, boundR0_idx1⟩ := pair0_idx1)
        try (have pair1_idx1 : _ ∧ _ := a1 idx1; obtain ⟨boundL1_idx1, boundR1_idx1⟩ := pair1_idx1)
        try (have pair2_idx1 : _ ∧ _ := a2 idx1; obtain ⟨boundL2_idx1, boundR2_idx1⟩ := pair2_idx1)
        try (have pair3_idx1 : _ ∧ _ := a3 idx1; obtain ⟨boundL3_idx1, boundR3_idx1⟩ := pair3_idx1)
        try (have pair4_idx1 : _ ∧ _ := a4 idx1; obtain ⟨boundL4_idx1, boundR4_idx1⟩ := pair4_idx1)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard4 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → 0 ≤ ((((x.arc)) * ((x.speed))) / ((p) : ℝ))) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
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
def guard5 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ((p) : ℝ) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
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
def guard6 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (((p) : ℝ) * ((x.speed))) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0 branch6
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard7 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (Real.sqrt ((((((idx0).val) : ℝ) + (1 : ℝ)) * ((x.arc))) / (((p) : ℝ) * ((x.speed))))) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0 branch4
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard8 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → 0 ≤ ((((((idx0).val) : ℝ) + (1 : ℝ)) * ((x.arc))) / (((p) : ℝ) * ((x.speed))))) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0 branch4
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard9 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (((p) : ℝ) * ((x.speed))) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0 branch4
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard10 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (Real.sqrt ((((((idx0).val) : ℝ) + (1 : ℝ)) * ((x.arc))) / (((p) : ℝ) * ((x.speed))))) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0 branch6
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard11 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → 0 ≤ ((((((idx0).val) : ℝ) + (1 : ℝ)) * ((x.arc))) / (((p) : ℝ) * ((x.speed))))) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0 branch6
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, WholeReference.model, WholeReference.profit] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown