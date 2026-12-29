import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 两期输入取 p516Data，售价区间为[1,3]，初存为零，需求为4-p+ε；p516Plan 恒价3、目标为10和11，按截尾销量及两项成本计算累计利润，精确积分为 p516Score 即负13。
-- ROWS: f_hist_space,f_record,f_actions,f_indep,f_demand,f_sales,f_inv,f_profit,f_J,f_obj,f_mu2pt,f_g_theta
-- CAVEAT: 记录销量按原式取非负实数，负需求照原式保留；具体两点见证仅属有限近似，另证覆盖独立均匀种子的分层族，不把任意种子认作连续均匀分布。

open MeasureTheory Set

abbrev P516Residual :=
  ModelJudge.Model (Input p516Parameter)
    (Plan p516Parameter) (Value p516Parameter)

abbrev P516WrittenEntry (d : Input p516Parameter) :=
  ↥(Icc d.low d.high) × ℝ × ↥(Ici (0 : ℝ))

-- 首期共同边缘律由公开输入指定，隐藏空间可以任意更换。
-- H₀ 为空，H₁ 只有一条记录，故以该条记录本身表示 H₁。
def p516WrittenRows (d : Input p516Parameter)
    (a : Plan p516Parameter) (_v : Value p516Parameter) : Prop :=
  ∃ (s : P516Source) (μ : Measure ℝ)
    (p y D o : s.space → ℝ)
    (H : s.space → P516WrittenEntry d),
    (∀ B : Set ℝ, MeasurableSet B →
      s.law {z | s.noise z ∈ B} = μ B) ∧
    (∀ B : Set ℝ, MeasurableSet B →
      d.law {w | d.shock w 0 ∈ B} = μ B) ∧
    ∀ᵐ z ∂s.law,
      p z = a.post d.firstInfo ∧
      y z = a.target d.firstInfo ∧
      D z = d.curve (p z) + s.noise z ∧
      o z = min (D z) (y z) ∧
      (H z).1.val = p z ∧
      (H z).2.1 = y z ∧
      (H z).2.2.val = o z

def p516WrittenModel (m : P516Residual) : P516Residual :=
  Bound.restrict m p516WrittenRows

-- 消去共同律 μ，再把逐坐标的追加等式合成为原稿记录三元组。
theorem p516WrittenNecessary (ρ : Measure P516Omega)
    (a : Plan p516Parameter) (v : Value p516Parameter)
    (h : p516WrittenRows (p516Data ρ) a v) :
    p516Fragment ρ a := by
  obtain ⟨s, μ, p, y, D, o, H, hs, hd, hr⟩ := h
  refine ⟨s, ?_, ?_⟩
  · intro B hB
    exact (hs B hB).trans (hd B hB).symm
  · apply hr.mono
    intro z hz
    obtain ⟨hp, hy, hD, ho, h₁, h₂, h₃⟩ := hz
    refine ⟨p z, y z, D z, o z, H z, hp, hy, hD, ho, ?_⟩
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem p516WrittenExclusion (m : P516Residual)
    (ρ : Measure P516Omega) [IsProbabilityMeasure ρ]
    (hn : p516Law ρ (p516Below 3) ≠ 0) :
    (∀ v : Value p516Parameter,
      ¬ PlanGraph.Reachable (p516WrittenModel m)
        (p516Data ρ) p516Plan v) ∧
    ¬ PlanGraph.Equivalent (WholeReference.model p516Parameter)
      (p516WrittenModel m) := by
  apply p516ExcludeAll ρ hn (p516WrittenModel m)
  intro r hr
  exact p516WrittenNecessary ρ (m.observe (p516Data ρ) r)
    (m.value (p516Data ρ) r) hr.2

-- 分层族的外层权重为三分之一，对称变号再乘二分之一。
-- 首期 ε < -1 时，D₁ = 1 + ε < 0，故 min D₁ y₁ 无法写入 H₁。
theorem p516WrittenMixture (m : P516Residual)
    (ν : Measure P516Seed) [IsProbabilityMeasure ν] :
    ¬ PlanGraph.Equivalent (WholeReference.model p516Parameter)
      (p516WrittenModel m) := by
  have hn : p516Law (p516Mixture ν) (p516Below 3) ≠ 0 := by
    rw [p516NegativeProbability ν]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))
  exact (p516WrittenExclusion m (p516Mixture ν) hn).2

-- 在实际参考接受的四条等概率路径上，首期负需求概率为二分之一。
-- 参考收益逐路径为 -13 + 4ε₁ + 4ε₂，正部为零，负部积分为13。
-- 比较同一公开策略和精确值，剩余模型的任何私有提升均受首条记录约束。
theorem strictResult : ∀ m : P516Residual,
    ¬ PlanGraph.Strict.AllFeasible
      (WholeReference.model p516Parameter) (p516WrittenModel m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  have hn : p516Law p516TwoBase (p516Below 3) ≠ 0 := by
    rw [p516TwoNegativeProbability]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))
  exact (p516WrittenExclusion m p516TwoBase hn).2

end
#print axioms strictResult
