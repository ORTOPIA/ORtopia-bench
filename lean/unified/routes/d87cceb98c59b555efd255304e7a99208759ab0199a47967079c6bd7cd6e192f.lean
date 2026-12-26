import Proof
set_option autoImplicit false
noncomputable section
namespace Exact456
open Share GeneralShare ProfitSharing PlanGraph Set

-- moments gives f ≥ 0. The direct row explicitly requires strict positivity
-- of the radicand at each price 0 ≤ w ≤ U, including U.
def direct (d : Input) : Prop :=
  0 ≤ d.cost ∧ ∀ w, 0 ≤ w → w ≤ threshold d →
    0 < d.priceSq / 4 - (d.meanPrice / 2 - w)^2

theorem domain (d : Input) (h : direct d) : Defined d := by
  intro w hw
  exact h.2 w (h.1.trans hw.1) hw.2

-- The zero, price, ends, interval and sharing rows. No assumption of a
-- unique wholesale response, positive standard deviation or positive
-- capacity across the wholesale menu is introduced.
def rows (d : Input) (x : ℝ × ℝ) : Prop :=
  (d.cost < x.2 ∧ x.2 ≤ threshold d) ∧
  (∀ w, d.cost ≤ w ∧ w ≤ threshold d →
    wholesaleProfit d w ≤ wholesaleProfit d x.2) ∧
  (∀ a, alpha d x.2 ≤ a ∧ a ≤ alpha d d.cost →
    capacity d a * (gap d a * Real.sqrt (gap d a)) ≠ 0) ∧
  alpha d x.2 ≤ x.1 ∧ x.1 ≤ alpha d d.cost

theorem rowIff (p : GParam) (d : Input) (x : ℝ × ℝ) :
    rows d x ↔ (paper p).feasible d x := by
  constructor
  · rintro ⟨⟨h,l⟩,b,c,r⟩
    exact ⟨⟨h,⟨⟨h.le,l⟩,b⟩,c⟩,r⟩
  · rintro ⟨⟨h,⟨⟨_,l⟩,b⟩,c⟩,r⟩
    exact ⟨⟨h,l⟩,b,c,r⟩

theorem result (p : GParam) (d : Input) (h : direct d) (plan : Result) (value : ℝ) :
    (∃ x : ℝ × ℝ, rows d x ∧ (paper p).observe d x = plan ∧ retailValue d x.1 = value) ↔
      Reachable (submitted p) d plan value := by
  rw [← (publicEffective p).2 d (domain d h) plan value]
  constructor
  · rintro ⟨x,r,o,v⟩
    exact ⟨x,(rowIff p d x).mp r,o,v⟩
  · rintro ⟨x,r,o,v⟩
    exact ⟨x,(rowIff p d x).mpr r,o,v⟩

end Exact456
end
#check Exact456.domain
#check Exact456.rowIff
#check Exact456.result
#print axioms Exact456.domain
#print axioms Exact456.rowIff
#print axioms Exact456.result
