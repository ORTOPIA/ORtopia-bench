import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false

namespace P0456

open ProfitSharing

-- Take constant price 2, equally likely demands 0 and 2, and cost 1/2.
noncomputable def trialData : ProfitSharing.Input :=
  ⟨2, 1, 4, 2, 2, 1 / 2⟩

theorem trialRealizable : realizable trialData := by
  have hone : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨2, fun _ => 1 / 2, fun _ => 2,
    fun i => if i = 0 then 0 else 2, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> norm_num [hi]
  · norm_num [Fin.sum_univ_two, trialData, hone]

theorem trialSigma : sigma trialData = 1 := by
  change Real.sqrt ((2 : ℝ) - 1 ^ 2) = 1
  rw [show (2 : ℝ) - 1 ^ 2 = 1 by norm_num, Real.sqrt_one]

theorem trialThreshold : threshold trialData = 1 := by
  unfold threshold
  rw [trialSigma]
  change ((2 : ℝ) + (2 * 1 - 1 * Real.sqrt (4 * 2 - 2 ^ 2)) / 2) / 2 = 1
  rw [show (4 : ℝ) * 2 - 2 ^ 2 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem trialAlpha (w : ℝ) : alpha trialData w = 1 - w := by
  norm_num [alpha, trialData]

theorem trialGap (a : ℝ) : gap trialData a = 1 - a ^ 2 := by
  norm_num [gap, beta, trialData]

theorem trialCapacity (a : ℝ) :
    capacity trialData a = 1 + a / Real.sqrt (gap trialData a) := by
  unfold capacity
  rw [trialSigma, mul_one, show trialData.meanDemand = 1 from rfl]

theorem trialBounds {w : ℝ} (hw : wholesaleRange trialData w) :
    1 / 2 ≤ w ∧ w ≤ 1 := by
  exact ⟨hw.1, hw.2.trans (le_of_eq trialThreshold)⟩

theorem trialGapBound {w : ℝ} (hw : wholesaleRange trialData w) :
    (1 / 2 : ℝ) ^ 2 < gap trialData (alpha trialData w) := by
  obtain ⟨hlo, hhi⟩ := trialBounds hw
  have ha : 0 ≤ 1 - w := sub_nonneg.mpr hhi
  have hb : 1 - w ≤ 1 / 2 := by linarith only [hlo]
  have hs := mul_self_le_mul_self ha hb
  rw [trialGap, trialAlpha]
  nlinarith only [hs]

theorem trialRegular (w : ℝ) (hw : wholesaleRange trialData w) :
    0 < gap trialData (alpha trialData w) ∧
    0 < capacity trialData (alpha trialData w) := by
  have hg := trialGapBound hw
  have ha : 0 ≤ alpha trialData w := by
    rw [trialAlpha]
    exact sub_nonneg.mpr (trialBounds hw).2
  refine ⟨lt_of_le_of_lt (sq_nonneg _) hg, ?_⟩
  rw [trialCapacity]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg ha (Real.sqrt_nonneg _))

theorem trialProfit (w : ℝ) :
    wholesaleProfit trialData w =
      (w - 1 / 2) * (1 + (1 - w) /
        Real.sqrt (gap trialData (alpha trialData w))) := by
  unfold wholesaleProfit
  rw [trialCapacity, trialAlpha, show trialData.cost = (1 : ℝ) / 2 from rfl]

theorem profitStrictBound (z s : ℝ) (hz : z < 1) (hs : 1 / 2 < s) :
    (z - 1 / 2) * (1 + (1 - z) / s) < 1 / 2 := by
  have hpos : 0 < s := by linarith only [hs]
  have hlt : (z - 1 / 2) * ((1 - z) / s) < 1 - z := by
    rw [← mul_div_assoc, div_lt_iff hpos, mul_comm (1 - z) s]
    exact mul_lt_mul_of_pos_right (by linarith only [hz, hs]) (sub_pos.mpr hz)
  rw [mul_add, mul_one]
  linarith only [hlt]

theorem trialResponse : uniqueResponse trialData 1 := by
  refine ⟨⟨?_, le_of_eq trialThreshold.symm⟩, ?_⟩
  · norm_num [trialData]
  · intro z hz hne
    have hzlt : z < 1 := lt_of_le_of_ne (trialBounds hz).2 hne
    have hs := Real.sqrt_lt_sqrt (sq_nonneg ((1 : ℝ) / 2)) (trialGapBound hz)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
    have he : wholesaleProfit trialData 1 = 1 / 2 := by
      rw [trialProfit, sub_self, zero_div, add_zero, mul_one]
      norm_num
    rw [he, trialProfit]
    exact profitStrictBound z _ hzlt hs

theorem trialAccepted : ProfitSharing.model.accepts trialData := by
  have hc : trialData.cost < 1 := by norm_num [trialData]
  refine ⟨trialRealizable, ?_, ?_, ?_, ?_, trialRegular, 1, trialResponse, hc⟩
  · norm_num [trialData]
  · norm_num [trialData]
  · rw [trialSigma]
    exact zero_lt_one
  · rw [trialThreshold]
    exact hc

theorem trialFeasible :
    ProfitSharing.model.feasible trialData ((0, 1) : ℝ × ℝ) := by
  refine ⟨trialResponse, ?_, ?_⟩
  · change alpha trialData 1 ≤ 0
    rw [trialAlpha]
    exact sub_nonpos.mpr le_rfl
  · change 0 ≤ alpha trialData trialData.cost
    rw [trialAlpha]
    exact sub_nonneg.mpr trialResponse.1.1

-- Every submitted lift requires the affine map on nonnegative prices to attain every real.
theorem noSubmittedLift (d : ProfitSharing.Input) (x : (submitted ()).Raw d)
    (hx : (submitted ()).feasible d x) : False := by
  have hs : ∀ t : ℝ, ∃ w : ℝ, w ≥ 0 ∧ d.meanPrice / 2 - w = t :=
    hx.1.2.1
  obtain ⟨w, hw, he⟩ := hs (d.meanPrice / 2 + 1)
  linarith only [hw, he]

end P0456

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  refine PlanGraph.refOnly (a := ProfitSharing.model) (b := submitted ())
    P0456.trialData ((0, 1) : ℝ × ℝ) P0456.trialAccepted
    P0456.trialFeasible ?_ (h ())
  rintro ⟨x, hx, _, _⟩
  exact P0456.noSubmittedLift P0456.trialData x hx

#print axioms verified
