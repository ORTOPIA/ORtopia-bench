import Predicates
open WholeReference Pilot ModelJudge
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
noncomputable section
def guard0 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → actual_constraint p d x → ∀ (idx0 : Fin (p.groups)), (((∑ idx3 : Fin (p.regions), (if ((fun i g => d.regionGroup i = g) idx3 idx0) then (∑ idx5 : Fin (p.kinds), ((d.demand) idx3 idx5)) else (0 : ℝ))) > (0 : ℝ))) → (∑ idx4 : Fin (p.groups), ((d.urgency) idx4)) ≠ 0) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd hx idx0 branch1
      rw [cover_input p d] at hd
      have bounds : gold2 p d := hd.2.2.1
      have nonzero : gold6 p d := hd.2.2.2.2.2.2
      first
      | exact nonzero
      | exact (sub_pos.mpr (bounds idx0).1).ne'
      | exact (sub_pos.mpr (bounds idx0).2).ne'
      | exact ne_of_gt branch1
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted feasible idx0 branch1
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.groupScore] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5, a6⟩
    try simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.groupScore] at feasible
    rcases feasible with ⟨s0, s1, s2, s3, s4⟩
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
        try (have pair6_idx0 : _ ∧ _ := a6 idx0; obtain ⟨boundL6_idx0, boundR6_idx0⟩ := pair6_idx0)
        try (have pair7_idx0 : _ ∧ _ := s0 idx0; obtain ⟨boundL7_idx0, boundR7_idx0⟩ := pair7_idx0)
        try (have pair8_idx0 : _ ∧ _ := s1 idx0; obtain ⟨boundL8_idx0, boundR8_idx0⟩ := pair8_idx0)
        try (have pair9_idx0 : _ ∧ _ := s2 idx0; obtain ⟨boundL9_idx0, boundR9_idx0⟩ := pair9_idx0)
        try (have pair10_idx0 : _ ∧ _ := s3 idx0; obtain ⟨boundL10_idx0, boundR10_idx0⟩ := pair10_idx0)
        try (have pair11_idx0 : _ ∧ _ := s4 idx0; obtain ⟨boundL11_idx0, boundR11_idx0⟩ := pair11_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard1 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → actual_constraint p d x → ∀ (idx0 : Fin (p.groups)), (((∑ idx3 : Fin (p.regions), (if ((fun i g => d.regionGroup i = g) idx3 idx0) then (∑ idx5 : Fin (p.kinds), ((d.demand) idx3 idx5)) else (0 : ℝ))) > (0 : ℝ))) → (((d.highCoverage) idx0) - ((d.lowCoverage) idx0)) ≠ 0) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd hx idx0 branch1
      rw [cover_input p d] at hd
      have bounds : gold2 p d := hd.2.2.1
      have nonzero : gold6 p d := hd.2.2.2.2.2.2
      first
      | exact nonzero
      | exact (sub_pos.mpr (bounds idx0).1).ne'
      | exact (sub_pos.mpr (bounds idx0).2).ne'
      | exact ne_of_gt branch1
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted feasible idx0 branch1
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.groupScore] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5, a6⟩
    try simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.groupScore] at feasible
    rcases feasible with ⟨s0, s1, s2, s3, s4⟩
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
        try (have pair6_idx0 : _ ∧ _ := a6 idx0; obtain ⟨boundL6_idx0, boundR6_idx0⟩ := pair6_idx0)
        try (have pair7_idx0 : _ ∧ _ := s0 idx0; obtain ⟨boundL7_idx0, boundR7_idx0⟩ := pair7_idx0)
        try (have pair8_idx0 : _ ∧ _ := s1 idx0; obtain ⟨boundL8_idx0, boundR8_idx0⟩ := pair8_idx0)
        try (have pair9_idx0 : _ ∧ _ := s2 idx0; obtain ⟨boundL9_idx0, boundR9_idx0⟩ := pair9_idx0)
        try (have pair10_idx0 : _ ∧ _ := s3 idx0; obtain ⟨boundL10_idx0, boundR10_idx0⟩ := pair10_idx0)
        try (have pair11_idx0 : _ ∧ _ := s4 idx0; obtain ⟨boundL11_idx0, boundR11_idx0⟩ := pair11_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard2 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → actual_constraint p d x → ∀ (idx0 : Fin (p.groups)), (((∑ idx3 : Fin (p.regions), (if ((fun i g => d.regionGroup i = g) idx3 idx0) then (∑ idx5 : Fin (p.kinds), ((d.demand) idx3 idx5)) else (0 : ℝ))) > (0 : ℝ))) → (∑ idx8 : Fin (p.regions), (if ((fun i g => d.regionGroup i = g) idx8 idx0) then (∑ idx10 : Fin (p.kinds), ((d.demand) idx8 idx10)) else (0 : ℝ))) ≠ 0) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd hx idx0 branch1
      rw [cover_input p d] at hd
      have bounds : gold2 p d := hd.2.2.1
      have nonzero : gold6 p d := hd.2.2.2.2.2.2
      first
      | exact nonzero
      | exact (sub_pos.mpr (bounds idx0).1).ne'
      | exact (sub_pos.mpr (bounds idx0).2).ne'
      | exact ne_of_gt branch1
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted feasible idx0 branch1
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.groupScore] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5, a6⟩
    try simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.groupScore] at feasible
    rcases feasible with ⟨s0, s1, s2, s3, s4⟩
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
        try (have pair6_idx0 : _ ∧ _ := a6 idx0; obtain ⟨boundL6_idx0, boundR6_idx0⟩ := pair6_idx0)
        try (have pair7_idx0 : _ ∧ _ := s0 idx0; obtain ⟨boundL7_idx0, boundR7_idx0⟩ := pair7_idx0)
        try (have pair8_idx0 : _ ∧ _ := s1 idx0; obtain ⟨boundL8_idx0, boundR8_idx0⟩ := pair8_idx0)
        try (have pair9_idx0 : _ ∧ _ := s2 idx0; obtain ⟨boundL9_idx0, boundR9_idx0⟩ := pair9_idx0)
        try (have pair10_idx0 : _ ∧ _ := s3 idx0; obtain ⟨boundL10_idx0, boundR10_idx0⟩ := pair10_idx0)
        try (have pair11_idx0 : _ ∧ _ := s4 idx0; obtain ⟨boundL11_idx0, boundR11_idx0⟩ := pair11_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown
def guard3 : Finding (∀ (p : Parameter) (d : Input p) (x : (gradingModel p).Raw d), (gradingModel p).accepts d → actual_constraint p d x → ∀ (idx0 : Fin (p.groups)), (((∑ idx3 : Fin (p.regions), (if ((fun i g => d.regionGroup i = g) idx3 idx0) then (∑ idx5 : Fin (p.kinds), ((d.demand) idx3 idx5)) else (0 : ℝ))) > (0 : ℝ))) → (((d.highCost) idx0) - ((d.lowCost) idx0)) ≠ 0) := by
  classical
  first
  | solve
    | apply Finding.equivalent
      intro p d x hd hx idx0 branch1
      rw [cover_input p d] at hd
      have bounds : gold2 p d := hd.2.2.1
      have nonzero : gold6 p d := hd.2.2.2.2.2.2
      first
      | exact nonzero
      | exact (sub_pos.mpr (bounds idx0).1).ne'
      | exact (sub_pos.mpr (bounds idx0).2).ne'
      | exact ne_of_gt branch1
  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]
  | apply Finding.equivalent
    intro p d x accepted feasible idx0 branch1
    rw [cover_input p d] at accepted
    try simp only [gold0, gold1, gold2, gold3, gold4, gold5, gold6, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.groupScore] at accepted
    rcases accepted with ⟨a0, a1, a2, a3, a4, a5, a6⟩
    try simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, WholeReference.model, WholeReference.legal, WholeReference.feasible, WholeReference.groupScore] at feasible
    rcases feasible with ⟨s0, s1, s2, s3, s4⟩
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
        try (have pair6_idx0 : _ ∧ _ := a6 idx0; obtain ⟨boundL6_idx0, boundR6_idx0⟩ := pair6_idx0)
        try (have pair7_idx0 : _ ∧ _ := s0 idx0; obtain ⟨boundL7_idx0, boundR7_idx0⟩ := pair7_idx0)
        try (have pair8_idx0 : _ ∧ _ := s1 idx0; obtain ⟨boundL8_idx0, boundR8_idx0⟩ := pair8_idx0)
        try (have pair9_idx0 : _ ∧ _ := s2 idx0; obtain ⟨boundL9_idx0, boundR9_idx0⟩ := pair9_idx0)
        try (have pair10_idx0 : _ ∧ _ := s3 idx0; obtain ⟨boundL10_idx0, boundR10_idx0⟩ := pair10_idx0)
        try (have pair11_idx0 : _ ∧ _ := s4 idx0; obtain ⟨boundL11_idx0, boundR11_idx0⟩ := pair11_idx0)
        first
          | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]
          | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | (apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)
          | solve | linarith
          | solve | positivity
          | solve | norm_num at *
  | exact .unknown