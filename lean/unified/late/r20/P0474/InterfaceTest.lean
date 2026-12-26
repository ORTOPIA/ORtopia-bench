import WholeReference

noncomputable section
open SignedIntegral
theorem unboundedLoss : difference 0 ⊤ = ⊥ := by simp [difference]
theorem unboundedGain : difference ⊤ 0 = ⊤ := by simp [difference]
theorem undefinedBoth {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : α → ℝ)
    (h : pos μ f = ⊤) (g : neg μ f = ⊤) : ¬ defined μ f := by simp [defined, h, g]
#print axioms unboundedLoss
#print axioms unboundedGain
#print axioms undefinedBoth
end
