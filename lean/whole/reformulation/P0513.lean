namespace ContractLaws
variable {p : GParam}
/-- Paid is the cumulative nonnegative flow and impulses. Predictable
    controls are binary arrival intensities. Normalized rates make the
    intensity and the effort indicator coincide. -/
structure Normalized (d : GInput p) : Prop where
  base : d.baseRate = 0
  full : d.fullRate = 1
  binary : ∀ a, d.predictable a → ∀ h, a h = d.baseRate ∨ a h = d.fullRate
  payments : ∀ paid, d.decomposes paid →
    (∀ h, d.impulse paid h ≥ 0 ∧ d.flow paid h ≥ 0) → ∀ h, paid h ≥ 0

theorem indicator (d : GInput p) (law : Normalized d) (a : p.Hist → ℝ)
    (h : ∀ i, a i = d.baseRate ∨ a i = d.fullRate) :
    (fun i => if a i = d.fullRate then (1:ℝ) else 0) = a := by
  funext i
  rcases h i with ha|ha <;> simp [ha,law.base,law.full]

theorem feas (d : GInput p) (hd : (gold p).accepts d) (law : Normalized d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  have full := indicator d law d.full (fun i => .inr (hd.2.2.2.2.2.2 i))
  simp only [gold,submitted,WholeReference.model,full]
  constructor
  · rintro ⟨ad,dec,stop,pos,ic⟩
    refine ⟨stop,⟨dec,ad,fun i => ⟨⟨(pos i).2,(pos i).1⟩,law.payments _ dec pos i⟩⟩,?_⟩
    intro a ha
    have h := ic a ⟨ha,law.binary _ ha⟩
    rw [indicator d law _ (law.binary _ ha)] at h
    exact h
  · rintro ⟨stop,⟨dec,ad,pos⟩,ic⟩
    refine ⟨ad,dec,stop,fun i => ⟨(pos i).1.2,(pos i).1.1⟩,?_⟩
    rintro a ⟨ha,hb⟩
    rw [indicator d law _ hb]
    exact ic a ha
end ContractLaws

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ ContractLaws.Normalized d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (ContractLaws.feas d h.1 h.2 x).mp hx,rfl,rfl⟩
  · exact fun d h x hx => ⟨x, (ContractLaws.feas d h.1 h.2 x).mpr hx,rfl,rfl⟩
end
#print axioms effective

