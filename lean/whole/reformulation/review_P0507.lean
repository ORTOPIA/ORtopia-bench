namespace TimeIntegral
variable {p : GParam}
theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold, WholeReference.model, submitted, min_comm]
  <;> rfl

theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold, WholeReference.model, submitted, neg_mul]
  <;> rfl
end TimeIntegral

theorem effective (p : GParam) : PlanGraph.Equivalent
    (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (TimeIntegral.feas d x).mp hx, rfl, (TimeIntegral.cost d x).symm⟩
  · exact fun d h x hx => ⟨x, (TimeIntegral.feas d x).mpr hx, rfl, (TimeIntegral.cost d x)⟩
end
#print axioms effective
