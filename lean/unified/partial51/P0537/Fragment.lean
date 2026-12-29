import WholeReference
import PlanGraph
import Mathlib.MeasureTheory.Integral.Bochner

-- TYPE: necessary
-- IDS: dim_domain, projection, allowance, records, gp_prior, kernel_psd,
--      K_operator, joint_prior, admissible_policies, recommendation, objective
-- CLAIM: 取 d=1，A={0}，n=0，N=1，q=1，先验均值为零，核恒为一，
--        真实实现的函数值为一。参考模型接受该输入并达到 (零设计,1)。
--        对任何满足原稿先验均值、可行推荐及贝叶斯风险公式的模型，
--        每个可行提升的目标值均为零，故其公开联合图与参考模型不等价。
-- LINK: 单点域上的先验由一个标准正态变量给出，取其实现为一，
--       任意有限元组的响应均为该变量的重复，允许协方差奇异。
--       这是原公开输入域内的实例，真实最小值存在，空历史也合法。
--       下面保留 gp_prior 的有限维一阶矩条件、任意隐藏的停止历史、
--       推荐规则和 objective 显示的先验积分，不要求公开设计编码策略。
--       放宽其余策略约束及高斯分布的其他性质仍能排除全部目标值为一的提升。
--       因而结论不依赖某个特定策略，也不依赖遗漏的候选族或搜索分支。

open scoped BigOperators
open MeasureTheory

noncomputable section

def p537Param : WholeReference.Parameter :=
  ⟨1, 0⟩

abbrev P537Vec := Fin p537Param.nDim → ℝ

def p537Zero : P537Vec :=
  fun _ => 0

-- 用任意有限元组上的实二次型定义核的半正定性。
def p537Gram (A : P537Vec → Prop)
    (k : P537Vec → P537Vec → ℝ) : Prop :=
  ∀ (m : ℕ) (z : Fin m → P537Vec),
    (∀ i, A (z i)) →
    ∀ c : Fin m → ℝ,
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * k (z i) (z j) * c j

def p537Data : WholeReference.Input p537Param where
  inDomain := fun x => x = p537Zero
  response := fun _ => 1
  priorMean := fun _ => 0
  covariance := fun _ _ => 1
  observed := fun _ => p537Zero
  measured := fun _ => 1
  budget := 1
  batchSize := 1
  project := fun _ => p537Zero
  positiveSemidefinite := p537Gram

def p537Plan : WholeReference.Plan p537Param :=
  ⟨p537Zero⟩

-- 恒一核的二次型恰为所有系数之和的平方。
theorem p537GramProof :
    p537Gram p537Data.inDomain p537Data.covariance := by
  intro m z _ c
  change (0 : ℝ) ≤
    ∑ i : Fin m, ∑ j : Fin m, c i * 1 * c j
  have h := mul_self_nonneg (∑ i : Fin m, c i)
  rw [Finset.sum_mul] at h
  simpa only [mul_one, Finset.mul_sum] using h

theorem p537Accepted :
    (WholeReference.model p537Param).accepts p537Data := by
  refine ⟨⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩,
    ?_, p537GramProof, ?_, ?_, ?_⟩
  · intro z
    refine ⟨rfl, ?_⟩
    intro y hy
    change y = p537Zero at hy
    subst y
    exact le_rfl
  · intro x y _
    rfl
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i

theorem p537ReferencePoint :
    (WholeReference.model p537Param).feasible p537Data p537Plan ∧
    (WholeReference.model p537Param).observe p537Data p537Plan = p537Plan ∧
    (WholeReference.model p537Param).value p537Data p537Plan = (1 : ℝ) := by
  exact ⟨rfl, rfl, rfl⟩

theorem p537ReferenceReachable :
    PlanGraph.Reachable (WholeReference.model p537Param)
      p537Data p537Plan 1 := by
  exact ⟨p537Plan, p537ReferencePoint.1,
    p537ReferencePoint.2.1, p537ReferencePoint.2.2⟩

-- 可行设计及 HistSp 中等长的两组有序元组。
abbrev P537Site (d : WholeReference.Input p537Param) :=
  {x : P537Vec // d.inDomain x}

abbrev P537History (d : WholeReference.Input p537Param) :=
  Σ m : ℕ, (Fin m → P537Site d) × (Fin m → ℝ)

-- F 是一次抽取的随机函数，所有设计共用同一个样本。
-- 第一项积分条件是有限维高斯先验的指定均值，独立于推荐规则。
-- terminal 表示隐藏的 H_τ，ρ 表示可行推荐规则，chosen 表示 x̂。
-- 最后一项严格使用原稿 objective 的先验期望。
def p537RiskOn (d : WholeReference.Input p537Param) (v : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
  ∃ (F : Ω → P537Site d → ℝ)
    (terminal : Ω → P537History d)
    (ρ : P537History d → P537Site d)
    (chosen : Ω → P537Site d),
    (∀ (m : ℕ), 0 < m →
      ∀ (Z : Fin m → P537Site d) (i : Fin m),
        Integrable (fun ω => F ω (Z i)) P ∧
        (∫ ω, F ω (Z i) ∂P) = d.priorMean (Z i).val) ∧
    (∀ ω, chosen ω = ρ (terminal ω)) ∧
    v = ∫ ω, F ω (chosen ω) ∂P

-- 概率空间、先验随机函数、停止历史及推荐规则均允许作为私有见证。
def p537RiskFragment (d : WholeReference.Input p537Param) (v : ℝ) : Prop :=
  ∃ (Ω : Type) (s : MeasurableSpace Ω) (P : @Measure Ω s),
    @p537RiskOn d v Ω s P

-- 单点域中，即使停止历史随观测任意变化，推荐的设计也逐样本恒定。
-- 因而原稿风险等于该设计的先验均值。
theorem p537SingletonRisk
    (d : WholeReference.Input p537Param) (v : ℝ)
    (a : P537Site d) (ha : ∀ b : P537Site d, b = a)
    (hv : p537RiskFragment d v) :
    v = d.priorMean a.val := by
  obtain ⟨Ω, s, P, h⟩ := hv
  obtain ⟨_, F, terminal, ρ, chosen, hmean, hchoice, hrisk⟩ := h
  have hconstant : chosen = fun _ => a := by
    funext ω
    exact (hchoice ω).trans (ha (ρ (terminal ω)))
  have hm := (hmean 1 (Nat.zero_lt_succ 0)
    (fun _ : Fin 1 => a) (0 : Fin 1)).2
  rw [hconstant] at hrisk
  exact hrisk.trans hm

def p537OnlySite : P537Site p537Data :=
  ⟨p537Zero, rfl⟩

theorem p537SiteUnique (b : P537Site p537Data) :
    b = p537OnlySite := by
  apply Subtype.ext
  exact b.property

theorem p537RiskZero (v : ℝ) (hv : p537RiskFragment p537Data v) :
    v = 0 := by
  exact p537SingletonRisk p537Data v p537OnlySite p537SiteUnique hv

-- 只要求每个可行原稿提升保留上述必要片段。
-- 对 Raw 的类型、其他私有决策以及 observe 的实现均不加限制。
theorem verified :
    (WholeReference.model p537Param).accepts p537Data ∧
    PlanGraph.Reachable (WholeReference.model p537Param)
      p537Data p537Plan 1 ∧
    ∀ M : ModelJudge.Model (WholeReference.Input p537Param)
        (WholeReference.Plan p537Param) (WholeReference.Value p537Param),
      (∀ r : M.Raw p537Data, M.feasible p537Data r →
        p537RiskFragment p537Data (M.value p537Data r)) →
      (∀ r : M.Raw p537Data, M.feasible p537Data r →
        M.value p537Data r = 0) ∧
      (∀ plan : WholeReference.Plan p537Param,
        ¬ PlanGraph.Reachable M p537Data plan 1) ∧
      ¬ PlanGraph.Equivalent (WholeReference.model p537Param) M := by
  refine ⟨p537Accepted, p537ReferenceReachable, ?_⟩
  intro M hM
  have hz : ∀ r : M.Raw p537Data, M.feasible p537Data r →
      M.value p537Data r = 0 := by
    intro r hr
    exact p537RiskZero (M.value p537Data r) (hM r hr)
  have hn : ∀ plan : WholeReference.Plan p537Param,
      ¬ PlanGraph.Reachable M p537Data plan 1 := by
    intro plan
    rintro ⟨r, hr, _, hv⟩
    exact one_ne_zero (hv.symm.trans (hz r hr))
  refine ⟨hz, hn, ?_⟩
  intro heq
  exact hn p537Plan
    ((heq.2 p537Data p537Accepted p537Plan 1).mp p537ReferenceReachable)

end
#check _root_.verified
#print axioms verified
