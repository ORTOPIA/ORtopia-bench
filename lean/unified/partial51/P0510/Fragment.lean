import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: discount, manager_utility, ic_truthful, cont_truthful, value_recycling, menu_Ds, fallback, objective
-- CLAIM: 取贴现率 2、波动率 1、两类系数 2 和 1、保留效用 1、工资上限 1、
-- 非零努力及其成本均为 1、两类占比各半、平方根效用。双合同永久支付 1，
-- 建议零努力，参考模型接受该输入且该计划可行，精确目标为 -1。
-- 任意忠实满足下述原式必要片段的模型均不能与参考模型图等价。
-- LINK: value_recycling 取 t=τ=0，空区间积分为零，保留原式作用于整个
-- 条件期望的外乘 r。由条件期望保持常数、cont_truthful 的确定初值、
-- ic_truthful 的承诺兑现和 menu_Ds 的参与约束，推出 r=1 或 R≤0。
-- 证明量化隐藏承诺、状态、几乎处处滤子和条件期望算子，不固定任何敏感度。
-- 数值参数属于原公开经济参数域。一般定理适用于任意历史空间以及满足永久
-- 常数归一化和二值努力流上界的实际折现期望，因而无需离散化布朗运动。
-- 最后的 Unit 实例是参考接口上的无条件具体见证，仅表示常值流的评价，
-- 不声称单点概率空间本身承载布朗运动。结论只要求双雇用分支满足原式片段，
-- 不对单独雇用分支另加约束，也不依赖边界方程或最优控制方程。

open Filter

noncomputable section

def p510BadUtility (p : WholeReference.Parameter)
    (d : WholeReference.Input p) (s : WholeReference.Plan p) : ℝ :=
  d.normalized d.discount d.volatility s.badEffort
    (fun h => d.thetaBad * d.utility (s.badWage h) -
      d.effortCost (s.badEffort h))

-- μ 表示坏经理实际努力测度的几乎处处滤子。
-- C 表示在初始公开信息下的条件期望。这里只提取其保持几乎处处常数的性质。
-- 最后一式直接保留原稿的零长度停时等式，包括终值外面的贴现率。
def p510StoppedFragment (p : WholeReference.Parameter)
    (d : WholeReference.Input p) (s : WholeReference.Plan p) : Prop :=
  ∃ (wb : ℝ) (Ω : Type) (μ : Filter Ω)
    (W : ℝ → Ω → ℝ) (C : (Ω → ℝ) → Ω → ℝ),
    wb = p510BadUtility p d s ∧
    d.reservation ≤ wb ∧
    μ.NeBot ∧
    (∀ (f : Ω → ℝ) (z : ℝ),
      (∀ᶠ ω in μ, f ω = z) → (∀ᶠ ω in μ, C f ω = z)) ∧
    (∀ᶠ ω in μ, W 0 ω = wb) ∧
    (∀ᶠ ω in μ, W 0 ω =
      d.discount * C
        (fun η => 0 + Real.exp (-d.discount * ((0 : ℝ) - 0)) * W 0 η) ω)

theorem p510StoppedRestriction (p : WholeReference.Parameter)
    (d : WholeReference.Input p) (s : WholeReference.Plan p)
    (hs : p510StoppedFragment p d s) :
    d.discount = 1 ∨
      (d.reservation ≤ 0 ∧ p510BadUtility p d s = 0) := by
  obtain ⟨wb, Ω, μ, W, C, hpromise, hpart, hμ, hconst, hinit, hrec⟩ := hs
  letI : μ.NeBot := hμ
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, zero_add] at hrec
  have hc : ∀ᶠ ω in μ, C (W 0) ω = wb :=
    hconst (W 0) wb hinit
  obtain ⟨ω, hw, hr, he⟩ := (hinit.and (hrec.and hc)).exists
  rw [hw, he] at hr
  have hz : (d.discount - 1) * wb = 0 := by
    rw [sub_mul, one_mul, ← hr, sub_self]
  rcases mul_eq_zero.mp hz with hd | hb
  · exact Or.inl (sub_eq_zero.mp hd)
  · exact Or.inr ⟨hpart.trans (le_of_eq hb), hpromise.symm.trans hb⟩

-- 只要求候选模型的每个双雇用可行提升都实现上述原式片段。
-- 各提升可以具有完全不同的原始变量类型及隐藏过程。
def p510RespectsFragment (p : WholeReference.Parameter)
    (d : WholeReference.Input p)
    (m : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p)) : Prop :=
  ∀ x : m.Raw d, m.feasible d x →
    (m.observe d x).hireBoth →
    p510StoppedFragment p d (m.observe d x)

-- 下面仅使用实际折现评价在常值流及二值努力函数上的基本性质。
-- bounded 的流量函数可以任意选取，并且始终按备选努力自身的测度评价。
structure P510Environment (p : WholeReference.Parameter) where
  observed : (p.History → ℝ) → Prop
  progressive : (p.History → ℝ) → Prop
  normalized : ℝ → ℝ → (p.History → ℝ) → (p.History → ℝ) → ℝ
  observedOne : observed (fun _ => 1)
  observedZero : observed (fun _ => 0)
  progressiveZero : progressive (fun _ => 0)
  permanent : ∀ z : ℝ,
    normalized 2 1 (fun _ => 0) (fun _ => z) = z
  bounded : ∀ a : p.History → ℝ,
    progressive a →
    (∀ h, a h = 0 ∨ a h = 1) →
    ∀ (f : ℝ → ℝ) (z : ℝ),
      (∀ h, f (a h) ≤ z) →
      normalized 2 1 a (fun h => f (a h)) ≤ z

def p510Data (p : WholeReference.Parameter) (e : P510Environment p) :
    WholeReference.Input p where
  thetaGood := 2
  thetaBad := 1
  probGood := 1 / 2
  probBad := 1 / 2
  reservation := 1
  discount := 2
  volatility := 1
  wageCap := 1
  effortMax := 1
  utility := Real.sqrt
  effortCost := fun a => a
  observed := e.observed
  progressive := e.progressive
  normalized := e.normalized

def p510Both (p : WholeReference.Parameter) : WholeReference.Plan p where
  hireBoth := True
  goodWage := fun _ => 1
  goodEffort := fun _ => 0
  badWage := fun _ => 1
  badEffort := fun _ => 0

-- 固定工资下逐点扣除非负努力成本，再使用对应努力测度下的流量上界。
theorem p510Deviation (p : WholeReference.Parameter) (e : P510Environment p)
    (a : p.History → ℝ) (ha : e.progressive a)
    (hb : ∀ h, a h = 0 ∨ a h = 1) (z : ℝ) :
    e.normalized 2 1 a (fun h => z - a h) ≤
      e.normalized 2 1 (fun _ => 0) (fun _ => z - 0) := by
  rw [e.permanent, sub_zero]
  apply e.bounded a ha hb (fun t => z - t) z
  intro h
  apply sub_le_self
  rcases hb h with h0 | h1
  · exact le_of_eq h0.symm
  · rw [h1]
    exact zero_le_one

theorem p510ReferenceFacts (p : WholeReference.Parameter)
    (e : P510Environment p) :
    (WholeReference.model p).accepts (p510Data p e) ∧
    (WholeReference.model p).feasible (p510Data p e) (p510Both p) ∧
    (WholeReference.model p).value (p510Data p e) (p510Both p) = (-1 : ℝ) ∧
    PlanGraph.Reachable (WholeReference.model p) (p510Data p e)
      (p510Both p) (-1 : ℝ) := by
  have haccept : (WholeReference.model p).accepts (p510Data p e) := by
    norm_num [WholeReference.model, p510Data, Real.sqrt_zero]
  have hprocess :
      e.observed (fun _ => 1) ∧
      e.observed (fun _ => 0) ∧
      (e.progressive (fun _ => 0) ∧
        ∀ _ : p.History, (0 : ℝ) = 0 ∨ (0 : ℝ) = 1) ∧
      (∀ _ : p.History, (1 : ℝ) ≥ 0 ∧ (1 : ℝ) ≤ 1) :=
    ⟨e.observedOne, e.observedZero,
      ⟨e.progressiveZero, fun _ => Or.inl rfl⟩,
      fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have hfeas :
      (WholeReference.model p).feasible (p510Data p e) (p510Both p) := by
    refine ⟨⟨hprocess, ?_⟩, fun _ => ⟨hprocess, ?_⟩,
      fun hn => False.elim (hn True.intro), ?_⟩
    · change e.normalized 2 1 (fun _ => 0)
        (fun _ => 2 * Real.sqrt 1 - 0) ≥ 1
      norm_num [e.permanent, Real.sqrt_one]
    · change e.normalized 2 1 (fun _ => 0)
        (fun _ => 1 * Real.sqrt 1 - 0) ≥ 1
      norm_num [e.permanent, Real.sqrt_one]
    · intro a ha
      have hg := p510Deviation p e a ha.1 ha.2 (2 * Real.sqrt 1)
      have hb := p510Deviation p e a ha.1 ha.2 (1 * Real.sqrt 1)
      exact ⟨hg, fun _ => ⟨hg, hb, hb⟩,
        fun hn => False.elim (hn True.intro)⟩
  have hvalue :
      (WholeReference.model p).value (p510Data p e) (p510Both p) =
        (-1 : ℝ) := by
    let profit : ℝ :=
      e.normalized 2 1 (fun _ => 0) (fun _ => 0 - 1)
    have hprofit : profit = (0 : ℝ) - 1 :=
      e.permanent (0 - 1)
    have hbranch (b : Prop) [Decidable b] (hb : b) :
        (if b then
          (1 / 2 : ℝ) * profit + (1 / 2 : ℝ) * profit
        else profit) = (-1 : ℝ) := by
      rw [if_pos hb, hprofit]
      norm_num
    exact @hbranch True (Classical.propDecidable True) True.intro
  exact ⟨haccept, hfeas, hvalue, p510Both p, hfeas, rfl, hvalue⟩

-- 对整个公开计划的所有可能提升同时排除，目标值甚至可以任意选取。
theorem p510NoLift (p : WholeReference.Parameter) (e : P510Environment p)
    (m : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p))
    (hm : p510RespectsFragment p (p510Data p e) m)
    (v : ℝ) :
    ¬ PlanGraph.Reachable m (p510Data p e) (p510Both p) v := by
  rintro ⟨x, hx, hobs, _⟩
  have hh : (m.observe (p510Data p e) x).hireBoth := by
    rw [hobs]
    exact True.intro
  have hs := hm x hx hh
  rcases p510StoppedRestriction p (p510Data p e)
      (m.observe (p510Data p e) x) hs with hd | ⟨hr, _⟩
  · norm_num [p510Data] at hd
  · norm_num [p510Data] at hr

-- 一般结论保留任意历史空间和任意满足上述基本性质的外部评价算子。
theorem p510Separates (p : WholeReference.Parameter) (e : P510Environment p)
    (m : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p))
    (hm : p510RespectsFragment p (p510Data p e) m) :
    ¬ PlanGraph.Equivalent (WholeReference.model p) m := by
  obtain ⟨ha, _, _, hreach⟩ := p510ReferenceFacts p e
  intro heq
  exact p510NoLift p e m hm (-1)
    ((heq.2 (p510Data p e) ha (p510Both p) (-1)).mp hreach)

-- 完全指定参考接口的常值过程实例，不留下任何外部算子假设。
def p510Parameter : WholeReference.Parameter where
  History := Unit

def p510Environment : P510Environment p510Parameter where
  observed := fun _ => True
  progressive := fun _ => True
  normalized := fun _ _ _ f => f ()
  observedOne := True.intro
  observedZero := True.intro
  progressiveZero := True.intro
  permanent := fun _ => rfl
  bounded := fun _ _ _ _ _ hf => hf ()

def p510Input : WholeReference.Input p510Parameter :=
  p510Data p510Parameter p510Environment

theorem verified :
    (WholeReference.model p510Parameter).accepts p510Input ∧
    (WholeReference.model p510Parameter).feasible p510Input
      (p510Both p510Parameter) ∧
    (WholeReference.model p510Parameter).value p510Input
      (p510Both p510Parameter) = (-1 : ℝ) ∧
    PlanGraph.Reachable (WholeReference.model p510Parameter)
      p510Input (p510Both p510Parameter) (-1 : ℝ) ∧
    (∀ m : ModelJudge.Model (WholeReference.Input p510Parameter)
        (WholeReference.Plan p510Parameter)
        (WholeReference.Value p510Parameter),
      p510RespectsFragment p510Parameter p510Input m →
      (∀ v : ℝ, ¬ PlanGraph.Reachable m p510Input
        (p510Both p510Parameter) v) ∧
      ¬ PlanGraph.Equivalent (WholeReference.model p510Parameter) m) := by
  obtain ⟨ha, hf, hv, hr⟩ := p510ReferenceFacts p510Parameter p510Environment
  refine ⟨ha, hf, hv, hr, ?_⟩
  intro m hm
  exact ⟨p510NoLift p510Parameter p510Environment m hm,
    p510Separates p510Parameter p510Environment m hm⟩

end
#check _root_.verified
#print axioms verified
