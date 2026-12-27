namespace Transfer39
open BrownianQueue NonJoint MeasureTheory Filter
open scoped NNReal ENNReal BigOperators
-- A joint, deterministic replacement attains the nonnegative lower
-- bound on the very input exhibiting the non-Borel control. Thus that
-- witness cannot disprove cost recovery in the submitted-to-reference direction.
theorem replacement :
    (WholeReference.model q).accepts d ∧
    (WholeReference.model q).sense = .min ∧ (submitted q).sense = .min ∧
    ∃ x, (WholeReference.model q).feasible d x ∧ (WholeReference.model q).value d x = 0 ∧
      ∀ y, (submitted q).feasible d y →
        (WholeReference.model q).value d x ≤ (submitted q).value d y := by
  let x : Decision q := ⟨fun _ _ _ => 1 / 2, z⟩
  have legal : dynamics d x := by
    refine ⟨fun _ => measurable_const,measurable_const,?_,?_,?_⟩
    · intro t w
      constructor
      · intro _
        change (0:ℝ) ≤ 1 / 2
        norm_num
      · change (∑ _i : Fin 2, (1:ℝ) / 2) = 1
        norm_num [Fin.sum_univ_two]
    · intro s t _ e _ v _
      dsimp only [d]
      by_cases a : (fun _ : I q => (0:ℝ)) ∈ v <;> simp [a]
    · apply ae_of_all
      intro w
      refine ⟨continuous_const,?_⟩
      intro t i
      simp [x,z,drift,avg,queue,d]
  have zero : (WholeReference.model q).value d x = 0 := by
    change performance d x = 0
    simp [performance,running,x,z,queue,d,Filter.limsup_const]
  refine ⟨ok,rfl,rfl,x,legal,zero,?_⟩
  intro y _
  rw [zero]
  exact zero_le _
end Transfer39
#print axioms Transfer39.replacement
