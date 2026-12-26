import Repair
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
open MeasureTheory Censor

-- payoff, profit。单位售价、单位持有和缺货成本，需求最多 2.5。
-- 若目标库存支配不可积的可测非负随机量，则平台两侧的有限性门槛均拒绝。
-- 不把此条件式当作存在可行历史策略或所选分布的独立构造。
theorem result {p : GParam} [MeasurableSpace p.Omega] (a : R15.Input p)
    (x : GPlan p) (i : Fin p.nPeriod) (Z : p.Omega → ℝ)
    (hm : AEStronglyMeasurable Z a.law) (hz : ¬ Integrable Z a.law)
    (hp : (R15.data a).penalty = 1) (hh : (R15.data a).holding = 1)
    (hrow : ∀ᵐ w ∂a.law,
      let k := hist (R15.data a) x w i.val
      x.post k = 1 ∧ (R15.data a).curve (x.post k) + (R15.data a).shock w i ≤ 5/2 ∧
      0 ≤ Z w ∧ Z w ≤ x.target k) :
    ∀ b : Bool, ¬ (R15.read p b).feasible a x := by
  intro b hf
  letI := a.prob
  have hi : Integrable (gain (R15.data a) x i) a.law := hf.2 i
  apply hz
  apply ((integrable_const (5 : ℝ)).add hi.norm).mono' hm
  apply Filter.Eventually.mono hrow
  intro w hw
  obtain ⟨he,hd,hn,ht⟩ := hw
  let k := hist (R15.data a) x w i.val
  let q := (R15.data a).curve (x.post k) + (R15.data a).shock w i
  change q ≤ 5/2 at hd
  change Z w ≤ x.target k at ht
  change x.post k = 1 at he
  change ‖Z w‖ ≤ 5 + ‖gain (R15.data a) x i w‖
  rw [Real.norm_eq_abs, abs_of_nonneg hn, Real.norm_eq_abs]
  have h := neg_le_abs (gain (R15.data a) x i w)
  change -(x.post k * min q (x.target k) - (R15.data a).penalty * max (q-x.target k) 0 -
    (R15.data a).holding * max (x.target k-q) 0) ≤ |gain (R15.data a) x i w| at h
  rw [he, hp, hh, one_mul, one_mul, one_mul] at h
  have hm1 : min q (x.target k) - max (q - x.target k) 0 ≤ q :=
    (sub_le_self _ (le_max_right _ _)).trans (min_le_left _ _)
  have hm2 := sub_le_sub hm1 (le_max_left (x.target k - q) 0)
  have hm3 := (neg_le_neg hm2).trans h
  have hsum : q + q ≤ (5 : ℝ) := by
    exact (add_le_add hd hd).trans (by norm_num : (5 : ℝ)/2 + 5/2 ≤ 5)
  rw [neg_sub, sub_sub] at hm3
  rw [add_comm (5 : ℝ)]
  exact ht.trans ((sub_le_iff_le_add.mp hm3).trans (add_le_add le_rfl hsum))
end R17
end
#check R17.result
#print axioms R17.result
