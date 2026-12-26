namespace Discount
variable {p : GParam}
def PowerLaw (d : GInput p) := ∀ t, 0 < t → d.powReal 0 t = 0

theorem zeroConvention (d : GInput p) (h : PowerLaw d) (b t : ℝ) :
    (if b = 0 ∧ t > 0 then 0 else d.powReal b t) = d.powReal b t := by
  split
  · rename_i e
    rw [e.1,h t e.2]
  · rfl

theorem cost (d : GInput p) (h : PowerLaw d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,mul_ite,mul_one,mul_zero,zeroConvention d h]
  <;> rfl

theorem count {n : Nat} (f : Fin n → Nat) (b : Prop) [Decidable b] :
    ((∑ i, f i) = (if b then 1 else 0)) ↔
      ((∑ i, (f i : ℝ)) = (if b then 1 else 0)) := by
  rw [← Nat.cast_sum]
  have cast : (↑(if b then (1 : Nat) else 0) : ℝ) = (if b then 1 else 0) := by
    by_cases h : b <;> simp [h]
  rw [← cast]
  exact Nat.cast_inj.symm

theorem feasible (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · intro hx
    refine ⟨fun s i j => ?_, fun s i => (count (x.route s i) (d.finishHospital s i)).mp (hx s i).2⟩
    have h := (hx s i).1 j
    omega
  · rintro ⟨h,k⟩ s i
    refine ⟨fun j => ?_,(count (x.route s i) (d.finishHospital s i)).mpr (k s i)⟩
    have a := h s i j
    omega
end Discount

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Discount.PowerLaw d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(Discount.feasible d x).mp hx,rfl,(Discount.cost d h.2 x).symm⟩
  · exact fun d h x hx => ⟨x,(Discount.feasible d x).mpr hx,rfl,Discount.cost d h.2 x⟩
end
#print axioms effective
