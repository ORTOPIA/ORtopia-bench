/-- The reference attains -1, whereas every submitted feasible plan has
    cost at least zero. Both models minimize. No decision map is involved. -/
theorem effective :
    (gold RootCost.size).accepts RootCost.d ∧
    (gold RootCost.size).sense = .min ∧ (submitted RootCost.size).sense = .min ∧
    (gold RootCost.size).feasible RootCost.d RootCost.x ∧
    (gold RootCost.size).value RootCost.d RootCost.x = -1 ∧
    ∀ y, (submitted RootCost.size).feasible RootCost.d y →
      0 ≤ (submitted RootCost.size).value RootCost.d y := by
  refine ⟨RootCost.valid, rfl, rfl, RootCost.feasible, RootCost.value, ?_⟩
  intro y hy
  have nonneg := hy.1.2.2.2 (0 : Fin 1)
  change (0 : ℝ) ≤ y.2 (0 : Fin 1) at nonneg
  simpa [submitted,RootCost.d,RootCost.size] using nonneg
end
#print axioms effective
