namespace TimeIntegral
variable {p : GParam}
/-- The discounted holding cost uses integration on nonnegative time. -/
def Supported (d : GInput p) : Prop :=
  ∀ f g, (∀ t, 0 ≤ t → f t = g t) → d.integral f = d.integral g

theorem feasible (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold, WholeReference.model, submitted, min_comm]
  <;> rfl

theorem cost (d : GInput p) (h : Supported d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold, WholeReference.model, submitted, neg_mul]
  apply congrArg d.expect
  funext w
  apply h
  intro t ht
  exact (if_pos ht).symm
end TimeIntegral

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ TimeIntegral.Supported d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(TimeIntegral.feasible d x).mp hx,rfl,(TimeIntegral.cost d h.2 x).symm⟩
  · exact fun d h x hx => ⟨x,(TimeIntegral.feasible d x).mpr hx,rfl,TimeIntegral.cost d h.2 x⟩
end
#print axioms effective
