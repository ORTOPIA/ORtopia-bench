import Predicates
open WholeReference Pilot ModelJudge
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
noncomputable section
def guard0 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → actual_constraint p d x → (∑ idx1 : Fin (p.requests), ((d.arrivalRate) idx1)) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted feasible
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, WholeReference.model] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5⟩
    try simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, WholeReference.model] at feasible
    rcases feasible with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩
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
def guard1 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → actual_constraint p d x → ∀ (idx1 : Fin (p.requests)), ∀ (idx2 : Fin (p.bases)), (((if (((d.eligible) idx1 idx2) = true) then (1 : ℝ) else (0 : ℝ)) = (1 : ℝ))) → ((d.speed)) ≠ 0) := by
  classical
  first
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted feasible idx1 idx2 branch3
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, WholeReference.model] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5⟩
    try simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7, sub8, sub9, sub10, sub11, sub12, sub13, sub14, WholeReference.model] at feasible
    rcases feasible with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx1 : _ ∧ _ := a0 idx1; obtain ⟨boundL0_idx1, boundR0_idx1⟩ := pair0_idx1)
        try (have pair0_idx2 : _ ∧ _ := a0 idx2; obtain ⟨boundL0_idx2, boundR0_idx2⟩ := pair0_idx2)
        try (have pair1_idx1 : _ ∧ _ := a1 idx1; obtain ⟨boundL1_idx1, boundR1_idx1⟩ := pair1_idx1)
        try (have pair1_idx2 : _ ∧ _ := a1 idx2; obtain ⟨boundL1_idx2, boundR1_idx2⟩ := pair1_idx2)
        try (have pair2_idx1 : _ ∧ _ := a2 idx1; obtain ⟨boundL2_idx1, boundR2_idx1⟩ := pair2_idx1)
        try (have pair2_idx2 : _ ∧ _ := a2 idx2; obtain ⟨boundL2_idx2, boundR2_idx2⟩ := pair2_idx2)
        try (have pair3_idx1 : _ ∧ _ := a3 idx1; obtain ⟨boundL3_idx1, boundR3_idx1⟩ := pair3_idx1)
        try (have pair3_idx2 : _ ∧ _ := a3 idx2; obtain ⟨boundL3_idx2, boundR3_idx2⟩ := pair3_idx2)
        try (have pair4_idx1 : _ ∧ _ := a4 idx1; obtain ⟨boundL4_idx1, boundR4_idx1⟩ := pair4_idx1)
        try (have pair4_idx2 : _ ∧ _ := a4 idx2; obtain ⟨boundL4_idx2, boundR4_idx2⟩ := pair4_idx2)
        try (have pair5_idx1 : _ ∧ _ := a5 idx1; obtain ⟨boundL5_idx1, boundR5_idx1⟩ := pair5_idx1)
        try (have pair5_idx2 : _ ∧ _ := a5 idx2; obtain ⟨boundL5_idx2, boundR5_idx2⟩ := pair5_idx2)
        try (have pair6_idx1 : _ ∧ _ := s0 idx1; obtain ⟨boundL6_idx1, boundR6_idx1⟩ := pair6_idx1)
        try (have pair6_idx2 : _ ∧ _ := s0 idx2; obtain ⟨boundL6_idx2, boundR6_idx2⟩ := pair6_idx2)
        try (have pair7_idx1 : _ ∧ _ := s1 idx1; obtain ⟨boundL7_idx1, boundR7_idx1⟩ := pair7_idx1)
        try (have pair7_idx2 : _ ∧ _ := s1 idx2; obtain ⟨boundL7_idx2, boundR7_idx2⟩ := pair7_idx2)
        try (have pair8_idx1 : _ ∧ _ := s2 idx1; obtain ⟨boundL8_idx1, boundR8_idx1⟩ := pair8_idx1)
        try (have pair8_idx2 : _ ∧ _ := s2 idx2; obtain ⟨boundL8_idx2, boundR8_idx2⟩ := pair8_idx2)
        try (have pair9_idx1 : _ ∧ _ := s3 idx1; obtain ⟨boundL9_idx1, boundR9_idx1⟩ := pair9_idx1)
        try (have pair9_idx2 : _ ∧ _ := s3 idx2; obtain ⟨boundL9_idx2, boundR9_idx2⟩ := pair9_idx2)
        try (have pair10_idx1 : _ ∧ _ := s4 idx1; obtain ⟨boundL10_idx1, boundR10_idx1⟩ := pair10_idx1)
        try (have pair10_idx2 : _ ∧ _ := s4 idx2; obtain ⟨boundL10_idx2, boundR10_idx2⟩ := pair10_idx2)
        try (have pair11_idx1 : _ ∧ _ := s5 idx1; obtain ⟨boundL11_idx1, boundR11_idx1⟩ := pair11_idx1)
        try (have pair11_idx2 : _ ∧ _ := s5 idx2; obtain ⟨boundL11_idx2, boundR11_idx2⟩ := pair11_idx2)
        try (have pair12_idx1 : _ ∧ _ := s6 idx1; obtain ⟨boundL12_idx1, boundR12_idx1⟩ := pair12_idx1)
        try (have pair12_idx2 : _ ∧ _ := s6 idx2; obtain ⟨boundL12_idx2, boundR12_idx2⟩ := pair12_idx2)
        try (have pair13_idx1 : _ ∧ _ := s7 idx1; obtain ⟨boundL13_idx1, boundR13_idx1⟩ := pair13_idx1)
        try (have pair13_idx2 : _ ∧ _ := s7 idx2; obtain ⟨boundL13_idx2, boundR13_idx2⟩ := pair13_idx2)
        try (have pair14_idx1 : _ ∧ _ := s8 idx1; obtain ⟨boundL14_idx1, boundR14_idx1⟩ := pair14_idx1)
        try (have pair14_idx2 : _ ∧ _ := s8 idx2; obtain ⟨boundL14_idx2, boundR14_idx2⟩ := pair14_idx2)
        try (have pair15_idx1 : _ ∧ _ := s9 idx1; obtain ⟨boundL15_idx1, boundR15_idx1⟩ := pair15_idx1)
        try (have pair15_idx2 : _ ∧ _ := s9 idx2; obtain ⟨boundL15_idx2, boundR15_idx2⟩ := pair15_idx2)
        try (have pair16_idx1 : _ ∧ _ := s10 idx1; obtain ⟨boundL16_idx1, boundR16_idx1⟩ := pair16_idx1)
        try (have pair16_idx2 : _ ∧ _ := s10 idx2; obtain ⟨boundL16_idx2, boundR16_idx2⟩ := pair16_idx2)
        try (have pair17_idx1 : _ ∧ _ := s11 idx1; obtain ⟨boundL17_idx1, boundR17_idx1⟩ := pair17_idx1)
        try (have pair17_idx2 : _ ∧ _ := s11 idx2; obtain ⟨boundL17_idx2, boundR17_idx2⟩ := pair17_idx2)
        try (have pair18_idx1 : _ ∧ _ := s12 idx1; obtain ⟨boundL18_idx1, boundR18_idx1⟩ := pair18_idx1)
        try (have pair18_idx2 : _ ∧ _ := s12 idx2; obtain ⟨boundL18_idx2, boundR18_idx2⟩ := pair18_idx2)
        try (have pair19_idx1 : _ ∧ _ := s13 idx1; obtain ⟨boundL19_idx1, boundR19_idx1⟩ := pair19_idx1)
        try (have pair19_idx2 : _ ∧ _ := s13 idx2; obtain ⟨boundL19_idx2, boundR19_idx2⟩ := pair19_idx2)
        try (have pair20_idx1 : _ ∧ _ := s14 idx1; obtain ⟨boundL20_idx1, boundR20_idx1⟩ := pair20_idx1)
        try (have pair20_idx2 : _ ∧ _ := s14 idx2; obtain ⟨boundL20_idx2, boundR20_idx2⟩ := pair20_idx2)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown