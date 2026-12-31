namespace DemandDomain
open WholeReference PlanGraph Set MeasureTheory
noncomputable section
variable {p : Parameter}
def clippedSales (d : Input p) (r price q : ℝ) :=
  ∫ e, min (max (d.nominal (price-r) + e) 0) q ∂d.noise

theorem clippingInactive (d : Input p) (ok : A1 d) (r price q : ℝ) (hz : price-r ∈ d.netDomain) :
    clippedSales d r price q = sales d r price q := by
  unfold clippedSales sales
  apply integral_congr_ae
  filter_upwards [ok _ hz] with e he
  simp [max_eq_left he,min_comm]

def noNegative (p : Parameter) :=
  {model p with accepts := fun d => (model p).accepts d ∧ A1 d}

theorem underA1 (p : Parameter) : Equivalent (noNegative p) (submitted p) :=
  ⟨rfl,fun d h y v => full d h.1 h.2 y v⟩
end
end DemandDomain
#print axioms DemandDomain.clippingInactive
#print axioms DemandDomain.underA1
