import ModelJudge
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

namespace ProfitSharing
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Input where
  meanPrice : ℝ
  meanDemand : ℝ
  priceSq : ℝ
  demandSq : ℝ
  crossMoment : ℝ
  cost : ℝ
def realizable (d : Input) : Prop := ∃ n : Nat, ∃ mass price dem : Fin n → ℝ,
  (∀ i, 0 ≤ mass i ∧ 0 ≤ price i ∧ 0 ≤ dem i) ∧ (∑ i, mass i)=1 ∧
    (∑ i, mass i*price i)=d.meanPrice ∧ (∑ i, mass i*dem i)=d.meanDemand ∧
    (∑ i, mass i*(price i)^2)=d.priceSq ∧ (∑ i, mass i*(dem i)^2)=d.demandSq ∧
    (∑ i, mass i*price i*dem i)=d.crossMoment
def sigma (d : Input) := Real.sqrt (d.demandSq-d.meanDemand^2)
def beta (d : Input) := d.priceSq/4
def alpha (d : Input) (w : ℝ) := d.meanPrice/2-w
def threshold (d : Input) := (d.meanPrice+
  (d.crossMoment*d.meanDemand-sigma d*Real.sqrt (d.priceSq*d.demandSq-d.crossMoment^2))/d.demandSq)/2
def gap (d : Input) (a : ℝ) := beta d-a^2
def capacity (d : Input) (a : ℝ) := d.meanDemand+a/Real.sqrt (gap d a)*sigma d
def wholesaleProfit (d : Input) (w : ℝ) := (w-d.cost)*capacity d (alpha d w)
def wholesaleRange (d : Input) (w : ℝ) := d.cost ≤ w ∧ w ≤ threshold d
def uniqueResponse (d : Input) (w : ℝ) := wholesaleRange d w ∧
  ∀ z, wholesaleRange d z → z ≠ w → wholesaleProfit d z < wholesaleProfit d w
theorem wholesaleEndpointIsUnique {d : Input} {w v : ℝ} (hw : uniqueResponse d w) (hv : uniqueResponse d v) : w=v := by
  by_contra ne
  exact (lt_asymm (hw.2 v hv.1 (Ne.symm ne))) (hv.2 w hw.1 ne)
def retained (d : Input) (a : ℝ) :=
  (d.meanPrice/2-d.cost-a)*sigma d*beta d/(capacity d a*(gap d a*Real.sqrt (gap d a)))
def retailValue (d : Input) (a : ℝ) := retained d a*(a*d.meanDemand-sigma d*Real.sqrt (gap d a)+d.crossMoment/2)
structure Result where
  alpha : ℝ
  price : ℝ
  quantity : ℝ
  recovered : ℝ -- printed (22), also evaluated at endpoints
  endpointConvention : Option ℝ -- Theorem 4 separately assigns the endpoint shares
def model : ModelJudge.Model Input Result ℝ where
  Raw := fun _ => ℝ × ℝ -- transformed price and certified no-sharing price
  accepts := fun d => realizable d ∧ 0 ≤ d.cost ∧ 0 < d.demandSq ∧ 0 < sigma d ∧ d.cost < threshold d ∧
    (∀ w, wholesaleRange d w → 0<gap d (alpha d w) ∧ 0<capacity d (alpha d w)) ∧
    ∃ w, uniqueResponse d w ∧ d.cost<w
  feasible := fun d a => uniqueResponse d a.2 ∧ alpha d a.2 ≤ a.1 ∧ a.1 ≤ alpha d d.cost
  observe := fun d a => ⟨a.1,d.meanPrice/2-a.1,capacity d a.1,1-retained d a.1,
    if a.1=alpha d a.2 then some 0 else if a.1=alpha d d.cost then some 1 else none⟩
  value := fun d a => retailValue d a.1
  sense := .max

end
end ProfitSharing
