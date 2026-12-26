namespace UnitSquare
variable {p : GParam}
/-- Unpack the square and its unit mass as an explicit pair.
    All marginal and tail events live on the stated product domain. -/
theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨law, mass, marg⟩
    exact ⟨⟨law, mass⟩, marg⟩
  · rintro ⟨⟨law, mass⟩, marg⟩
    exact ⟨law, mass, marg⟩
end UnitSquare

theorem effective (p : GParam) : PlanGraph.Equivalent
    (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (UnitSquare.feas d x).mp hx, rfl, rfl⟩
  · exact fun d h x hx => ⟨x, (UnitSquare.feas d x).mpr hx, rfl, rfl⟩
end
#print axioms effective
