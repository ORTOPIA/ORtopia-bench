import Repair
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
open MeasureTheory Transfers
open scoped BigOperators

-- total, bellman。沿用已定义的单线路确定性数据，取外供续值恒为零。
abbrev cfg := BusLoad.par
def d : GInput cfg := {BusLoad.d with continuation := fun _ _ _ _ => 0}
def a : R15.Input cfg where
  raw := d
  law := Measure.dirac ()
  prob := by infer_instance
  passenger := by
    intro _n
    exact integrable_const (1 : ℝ)
  retiring := by
    intro _m _n
    exact integrable_const ((1 : ℝ) * (2/(2*1) + 1*1) + 1)

def v := (R15.model cfg true).value a BusLoad.idle
-- 本定理只核对给定单期接口与重复相同费用的无折现和的区别。
-- 没有把这种重复序列说成原题给定高斯路径的推导结果。
theorem result :
    (R15.model cfg true).accepts a ∧
    (R15.model cfg true).feasible a BusLoad.idle ∧
    v = 1 ∧
    (∀ b : ℝ, ∃ n : ℕ, b < ∑ _i ∈ Finset.range n, v) := by
  have hv : v = 1 := by
    change stage (R15.data a) BusLoad.idle +
      (R15.data a).expectation (cont (R15.data a) BusLoad.idle (fun _ _ => 0)) = (1:ℝ)
    norm_num [R15.data, a, d, cfg, BusLoad.d, BusLoad.idle, BusLoad.par, stage, cont,
      Fin.sum_univ_one]
  refine ⟨BusLoad.accepted, ⟨?_, ?_⟩, hv, ?_⟩
  · exact ⟨BusLoad.both.2.2.1, by
      intro m n h
      norm_num [BusLoad.idle] at h⟩
  · letI := a.prob
    exact integrable_const (0 : ℝ)
  · intro b
    obtain ⟨n,hn⟩ := exists_nat_gt b
    exact ⟨n, by simpa [hv] using hn⟩
end R17
end
#check R17.result
#print axioms R17.result
