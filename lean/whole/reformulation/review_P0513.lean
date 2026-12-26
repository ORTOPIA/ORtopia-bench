namespace EffortRates
variable {p : GParam}
/-- The arrival law uses intensities, while work is charged on the indicator
    of full effort. No normalization of either intensity is needed. -/
theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold, WholeReference.model, submitted]
  constructor
  · rintro ⟨ad, dec, stop, pos, ic⟩
    exact ⟨stop, ⟨dec, ad, fun i => ⟨(pos i).2, (pos i).1⟩⟩, ic⟩
  · rintro ⟨stop, ⟨dec, ad, pos⟩, ic⟩
    exact ⟨ad, dec, stop, fun i => ⟨(pos i).2, (pos i).1⟩, ic⟩
end EffortRates

theorem effective (p : GParam) : PlanGraph.Equivalent
    (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (EffortRates.feas d x).mp hx, rfl, rfl⟩
  · exact fun d h x hx => ⟨x, (EffortRates.feas d x).mpr hx, rfl, rfl⟩
end
#print axioms effective
