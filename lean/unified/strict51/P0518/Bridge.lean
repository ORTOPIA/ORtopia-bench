import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: μ 对应输入的 link，原稿补充 l₁、L₁、L₂；π 对应 menu，单期单商品 dat 上 pln 报零价，点期望计算 0·μ(0)=0，目标为最大化。
-- ROWS: mucon,revdef,obj
-- CAVEAT: 按原稿全实轴解释导数界；原稿未给出缩小该域的规则。dat 仅为合法参考输入，证书要求原稿提升携带合法连接函数输入，不对仅修改 accepts 的模型作结论。

structure SourceLinkInput where
  μ : ℝ → ℝ
  lower : ℝ
  upper : ℝ
  second : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  second_pos : 0 < second
  range_bound : ∀ v : ℝ, 0 ≤ μ v ∧ μ v ≤ 1
  smooth_one : Differentiable ℝ μ
  smooth_two : Differentiable ℝ (deriv μ)
  continuous_two : Continuous (deriv (deriv μ))
  derivative_bounds : ∀ v : ℝ, lower ≤ deriv μ v ∧ deriv μ v ≤ upper
  curvature_bound : ∀ v : ℝ, |deriv (deriv μ) v| ≤ second

-- 原稿输入到参考输入的公共连接函数坐标必须一致。
-- 其余原稿输入及条件由剩余模型保留；这里只要求输入映射的必要部分。
def SourceInputLift (d : Input prm) :=
  {s : SourceLinkInput // s.μ = d.link}

abbrev PricingResidual :=
  ModelJudge.Model (Input prm) (Plan prm) (Value prm)

-- 将原稿输入提升放在原始见证的类型中，与经营决策分开。
-- 保留剩余模型的全部决策、可行条件、公开策略及精确目标值。
def pricingCandidate (m : PricingResidual) : PricingResidual where
  Raw := fun d => SourceInputLift d × m.Raw d
  accepts := fun d => m.accepts d ∧ Nonempty (SourceInputLift d)
  feasible := fun d x => m.feasible d x.2
  observe := fun d x => m.observe d x.2
  value := fun d x => m.value d x.2
  sense := indexedSheet.sense

-- C² 给出一阶可微；在每个实数指标处提取双边斜率界的下半边。
theorem sourceLinkNecessary (s : SourceLinkInput) : PossibleLink := by
  refine ⟨s.μ, s.lower, s.lower_pos, s.smooth_one, s.range_bound, ?_⟩
  intro v
  exact (s.derivative_bounds v).1

-- 即使完全不检查剩余条件，任何公开方案及收益的提升也须给出原稿输入。
theorem pricingLiftNecessary (m : PricingResidual) (d : Input prm)
    (plan : Plan prm) (v : Value prm)
    (h : PlanGraph.Reachable (pricingCandidate m) d plan v) :
    PossibleLink := by
  obtain ⟨x, _, _, _⟩ := h
  exact sourceLinkNecessary x.1.val

theorem strictResult : ∀ m : PricingResidual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model prm) (pricingCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  intro eq
  -- 参考端唯一情境与查看结果的期望为点取值，零价策略的总收入恰为零。
  have h := (eq.2 dat accepted pln 0).mp attainable
  -- 原稿提升提供全域正斜率下界；在 [0,2/l₁] 上中值定理迫使增量至少为二。
  exact noLink (pricingLiftNecessary m dat pln 0 h)

end
#print axioms strictResult
