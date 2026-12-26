import Predicates
open WholeReference Pilot ModelJudge
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
noncomputable section
def guard0 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p.drivers)), (((d.decline) idx0) + (∑ idx5 : Fin (p.orders), (((d.attractiveness) idx0 idx5) * (if (((x) idx0 idx5) = true) then (1 : ℝ) else (0 : ℝ))))) ≠ 0) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd idx0
      rw [cover_input p d] at hd
      have pos : gold4 p d := hd.2.2.2.2.1
      have nn : gold5 p d := hd.2.2.2.2.2
      refine ne_of_gt (add_pos_of_pos_of_nonneg (pos _) ?_)
      apply nativeSumNonnegative
      intro j
      exact mul_nonneg (nn _ _) (by split <;> norm_num)
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, WholeReference.model, WholeReference.displayedUtility, WholeReference.selectionProbability, menuCountCast, Nat.cast_pos] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5⟩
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
        try (have pair5_idx0 : _ ∧ _ := a5 idx0; obtain ⟨boundL5_idx0, boundR5_idx0⟩ := pair5_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard1 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → ∀ (idx0 : Fin (p.drivers)), ∀ (idx3 : Fin (p.orders)), (((d.decline) idx0) + (∑ idx6 : Fin (p.orders), (((d.attractiveness) idx0 idx6) * (if (((x) idx0 idx6) = true) then (1 : ℝ) else (0 : ℝ))))) ≠ 0) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd idx0 idx3
      rw [cover_input p d] at hd
      have pos : gold4 p d := hd.2.2.2.2.1
      have nn : gold5 p d := hd.2.2.2.2.2
      refine ne_of_gt (add_pos_of_pos_of_nonneg (pos _) ?_)
      apply nativeSumNonnegative
      intro j
      exact mul_nonneg (nn _ _) (by split <;> norm_num)
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted idx0 idx3
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, WholeReference.model, WholeReference.displayedUtility, WholeReference.selectionProbability, menuCountCast, Nat.cast_pos] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair0_idx3 : _ ∧ _ := a0 idx3; obtain ⟨boundL0_idx3, boundR0_idx3⟩ := pair0_idx3)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair1_idx3 : _ ∧ _ := a1 idx3; obtain ⟨boundL1_idx3, boundR1_idx3⟩ := pair1_idx3)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair2_idx3 : _ ∧ _ := a2 idx3; obtain ⟨boundL2_idx3, boundR2_idx3⟩ := pair2_idx3)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair3_idx3 : _ ∧ _ := a3 idx3; obtain ⟨boundL3_idx3, boundR3_idx3⟩ := pair3_idx3)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        try (have pair4_idx3 : _ ∧ _ := a4 idx3; obtain ⟨boundL4_idx3, boundR4_idx3⟩ := pair4_idx3)
        try (have pair5_idx0 : _ ∧ _ := a5 idx0; obtain ⟨boundL5_idx0, boundR5_idx0⟩ := pair5_idx0)
        try (have pair5_idx3 : _ ∧ _ := a5 idx3; obtain ⟨boundL5_idx3, boundR5_idx3⟩ := pair5_idx3)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard2 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → actual_constraint p d x → ∀ (idx0 : Fin (p.orders)), ∀ (idx2 : Fin (p.drivers)), (((d.decline) idx2) + (∑ idx6 : Fin (p.orders), (((d.attractiveness) idx2 idx6) * (if (((x) idx2 idx6) = true) then (1 : ℝ) else (0 : ℝ))))) ≠ 0) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd hx idx0 idx2
      rw [cover_input p d] at hd
      have pos : gold4 p d := hd.2.2.2.2.1
      have nn : gold5 p d := hd.2.2.2.2.2
      refine ne_of_gt (add_pos_of_pos_of_nonneg (pos _) ?_)
      apply nativeSumNonnegative
      intro j
      exact mul_nonneg (nn _ _) (by split <;> norm_num)
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted feasible idx0 idx2
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, WholeReference.model, WholeReference.displayedUtility, WholeReference.selectionProbability, menuCountCast, Nat.cast_pos] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5⟩
    try simp only [actual_constraint, sub0, sub1, sub2, sub3, WholeReference.model, WholeReference.displayedUtility, WholeReference.selectionProbability, menuCountCast, Nat.cast_pos] at feasible
    rcases feasible with ⟨s0, s1, s2, s3⟩
    first
      | solve | norm_num at *
      | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]
      | solve | positivity
      |
        try (have pair0_idx0 : _ ∧ _ := a0 idx0; obtain ⟨boundL0_idx0, boundR0_idx0⟩ := pair0_idx0)
        try (have pair0_idx2 : _ ∧ _ := a0 idx2; obtain ⟨boundL0_idx2, boundR0_idx2⟩ := pair0_idx2)
        try (have pair1_idx0 : _ ∧ _ := a1 idx0; obtain ⟨boundL1_idx0, boundR1_idx0⟩ := pair1_idx0)
        try (have pair1_idx2 : _ ∧ _ := a1 idx2; obtain ⟨boundL1_idx2, boundR1_idx2⟩ := pair1_idx2)
        try (have pair2_idx0 : _ ∧ _ := a2 idx0; obtain ⟨boundL2_idx0, boundR2_idx0⟩ := pair2_idx0)
        try (have pair2_idx2 : _ ∧ _ := a2 idx2; obtain ⟨boundL2_idx2, boundR2_idx2⟩ := pair2_idx2)
        try (have pair3_idx0 : _ ∧ _ := a3 idx0; obtain ⟨boundL3_idx0, boundR3_idx0⟩ := pair3_idx0)
        try (have pair3_idx2 : _ ∧ _ := a3 idx2; obtain ⟨boundL3_idx2, boundR3_idx2⟩ := pair3_idx2)
        try (have pair4_idx0 : _ ∧ _ := a4 idx0; obtain ⟨boundL4_idx0, boundR4_idx0⟩ := pair4_idx0)
        try (have pair4_idx2 : _ ∧ _ := a4 idx2; obtain ⟨boundL4_idx2, boundR4_idx2⟩ := pair4_idx2)
        try (have pair5_idx0 : _ ∧ _ := a5 idx0; obtain ⟨boundL5_idx0, boundR5_idx0⟩ := pair5_idx0)
        try (have pair5_idx2 : _ ∧ _ := a5 idx2; obtain ⟨boundL5_idx2, boundR5_idx2⟩ := pair5_idx2)
        try (have pair6_idx0 : _ ∧ _ := s0 idx0; obtain ⟨boundL6_idx0, boundR6_idx0⟩ := pair6_idx0)
        try (have pair6_idx2 : _ ∧ _ := s0 idx2; obtain ⟨boundL6_idx2, boundR6_idx2⟩ := pair6_idx2)
        try (have pair7_idx0 : _ ∧ _ := s1 idx0; obtain ⟨boundL7_idx0, boundR7_idx0⟩ := pair7_idx0)
        try (have pair7_idx2 : _ ∧ _ := s1 idx2; obtain ⟨boundL7_idx2, boundR7_idx2⟩ := pair7_idx2)
        try (have pair8_idx0 : _ ∧ _ := s2 idx0; obtain ⟨boundL8_idx0, boundR8_idx0⟩ := pair8_idx0)
        try (have pair8_idx2 : _ ∧ _ := s2 idx2; obtain ⟨boundL8_idx2, boundR8_idx2⟩ := pair8_idx2)
        try (have pair9_idx0 : _ ∧ _ := s3 idx0; obtain ⟨boundL9_idx0, boundR9_idx0⟩ := pair9_idx0)
        try (have pair9_idx2 : _ ∧ _ := s3 idx2; obtain ⟨boundL9_idx2, boundR9_idx2⟩ := pair9_idx2)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown