import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: F01–F08，F17，F19，F21，F24，F25，F27，F38，F50，F51
-- CLAIM: 取 n=1，ρ=1，Rp=2，Ra=1，C=1，b=0，λ̄=Δλ=1，w̄=1。
-- 参考模型接受此输入，恒定份额一、累计支付零、承诺一、扣减零可行，利润为二。
-- 任意忠实保留下述原稿必要片段的模型均不能与参考模型的公开计划及价值图等价。
-- LINK: F17、F19 使每份有效合同的全努力效用落在承诺盒内，F24、F27
-- 使有效且激励相容合同的该向量属于可实现集合，F38 却规定一人时该集合为空。
-- 一人、零私人收益及零努力强度均在 F01–F08、F51 的公开输入域内。
-- 证明保留 F38 的原始断言，不将其修正为仅在正强度或正私人收益时成立。
-- 不对一般合同强加 F44–F49 的最优策略条款，也不依赖任何活跃下标的缺失定义。
-- 历史以非负实数时间和截至该时刻的有限事件集表示，包含非均衡路径。
-- 全努力强度为零，故折现期望沿无事件路径计算，支付采用累计支付的分部积分表达式。

open WholeReference
open MeasureTheory
open Classical
open scoped BigOperators Topology

noncomputable section

set_option maxHeartbeats 1200000

structure P508History where
  time : ℝ
  nonneg : 0 ≤ time
  events : Finset ℝ
  bounds : ∀ s ∈ events, 0 < s ∧ s ≤ time

def p508Start : P508History where
  time := 0
  nonneg := le_rfl
  events := ∅
  bounds := by simp

def p508Cut (h : P508History) (s : ℝ) : P508History where
  time := max 0 s
  nonneg := le_max_left _ _
  events := h.events.filter (fun t => t ≤ max 0 s)
  bounds := by
    intro t ht
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp ht
    exact ⟨(h.bounds t hm).1, he⟩

def p508Predictable (f : P508History → ℝ) : Prop :=
  ∀ a b : P508History, a.time = b.time →
    a.events.filter (fun t => t < a.time) =
      b.events.filter (fun t => t < b.time) →
    f a = f b

def p508Adapted (f : P508History → ℝ) : Prop :=
  ∀ a b : P508History, a.time = b.time → a.events = b.events →
    f a = f b

def p508RightContinuous (f : P508History → ℝ) : Prop :=
  ∀ h : P508History,
    ContinuousWithinAt (fun s : ℝ => f (p508Cut h s))
      (Set.Ici h.time) h.time

def p508Pre (f : P508History → ℝ) (h : P508History) : ℝ :=
  if h.time = 0 ∨ (∀ k, f k = f h) then f h
  else Classical.epsilon (fun z : ℝ =>
    Filter.Tendsto (fun s : ℝ => f (p508Cut h s))
      (nhdsWithin h.time (Set.Iio h.time)) (𝓝 z))

def p508Decomposition (f : P508History → ℝ) : Prop :=
  ∃ I l : P508History → ℝ,
    p508Predictable I ∧ p508Predictable l ∧
    (∀ h, 0 ≤ I h ∧ 0 ≤ l h) ∧
    ∀ h : P508History, ∃ a : ℝ,
      HasSum (fun s : Set.Icc (0 : ℝ) h.time =>
        I (p508Cut h s.val)) a ∧
      IntegrableOn (fun s : ℝ => l (p508Cut h s))
        (Set.Ioc 0 h.time) ∧
      f h = a + (∫ s in Set.Ioc 0 h.time, l (p508Cut h s))

theorem p508PredictableConst (c : ℝ) :
    p508Predictable (fun _ => c) := by
  intro a b _ _
  rfl

theorem p508ZeroDecomposition :
    p508Decomposition (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, p508PredictableConst 0,
    p508PredictableConst 0, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  intro h
  refine ⟨0, hasSum_zero, ?_, ?_⟩
  · simp [IntegrableOn]
  · simp

theorem p508PreConst (c : ℝ) (h : P508History) :
    p508Pre (fun _ => c) h = c := by
  simp [p508Pre]

-- 无事件路径上的折现流量积分，分离常数项以直接表示其精确现值。
def p508DiscountedFlow (r : ℝ) (f : P508History → ℝ) : ℝ :=
  f p508Start / r +
    (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-r * t) * (f (p508Cut p508Start t) - f p508Start))

-- 对非负累计支付 L，折现支付现值为 ∫₀^∞ ρ exp(-ρt)L(t)dt，包括初始付款。
def p508DiscountedPayment (r : ℝ) (f : P508History → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (r * Real.exp (-r * t)) * f (p508Cut p508Start t)

theorem p508FlowOne :
    p508DiscountedFlow 1 (fun _ => 1) = 1 := by
  simp [p508DiscountedFlow]

theorem p508PaymentZero :
    p508DiscountedPayment 1 (fun _ => 0) = 0 := by
  simp [p508DiscountedPayment]

abbrev p508Param : Parameter := ⟨1, P508History⟩

def p508Data : Input p508Param where
  discount := 1
  platformRevenue := 2
  agentRevenue := 1
  lowRate := 0
  highRate := 1
  loss := 1
  benefit := 0
  upper := 1
  start := p508Start
  precedes := fun (a b : P508History) =>
    a.time ≤ b.time ∧ a = p508Cut b a.time
  predictable := p508Predictable
  adapted := p508Adapted
  rightContinuous := p508RightContinuous
  jumpsAndDensity := p508Decomposition
  pre := p508Pre
  integrateTo := fun (h : P508History) f =>
    ∫ s in Set.Ioc 0 h.time, f (p508Cut h s)
  countIntegralTo := fun _ (h : P508History) f =>
    ∑ s in h.events, f (p508Cut h s)
  discountedPayment := fun _ r f => p508DiscountedPayment r f
  discountedFlow := fun _ r f => p508DiscountedFlow r f

def p508Plan : Plan p508Param where
  share := fun _ _ => 1
  pay := fun _ _ => 0

theorem p508Accepted :
    (model p508Param).accepts p508Data := by
  norm_num [model, p508Param, p508Data]

theorem p508Feasible :
    (model p508Param).feasible p508Data p508Plan := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨p508PredictableConst 1, p508PredictableConst 0,
      p508ZeroDecomposition⟩
  · intro h
    refine ⟨?_, ?_⟩
    · change (∑ _i : Fin 1, (1 : ℝ)) = 1
      simp
    · intro i
      exact ⟨zero_le_one, le_rfl, fun _ _ => le_rfl⟩
  · refine ⟨fun _ _ => 1, fun _ _ _ => 0, ?_⟩
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b _ _
      rfl
    · intro h
      exact continuous_const.continuousWithinAt
    · exact (p508PreConst 1 p508Start).symm
    · change (1 : ℝ) =
        p508DiscountedPayment 1 (fun _ => 0) +
        1 * p508DiscountedFlow 1 (fun _ => 1)
      rw [p508PaymentZero, p508FlowOne]
      norm_num
    · intro j
      exact p508PredictableConst 0
    · intro h
      refine ⟨zero_le_one, le_rfl, ?_, ?_, ?_⟩
      · change (0 : ℝ) ≥ (0 / (1 - 0)) * 1
        norm_num
      · intro j
        change (0 : ℝ) ≤ p508Pre (fun _ => 1) h
        rw [p508PreConst]
        exact zero_le_one
      · simp [p508Data, p508Plan, p508PreConst, p508Param]

theorem p508Value :
    (model p508Param).value p508Data p508Plan = 2 := by
  change ((2 : ℝ) - 0 * 1) / 1 -
    (∑ _i : Fin 1, p508DiscountedPayment 1 (fun _ => 0)) = 2
  simp [p508PaymentZero]

theorem p508ReferencePoint :
    (model p508Param).accepts p508Data ∧
    PlanGraph.Reachable (model p508Param) p508Data p508Plan 2 := by
  exact ⟨p508Accepted, p508Plan, p508Feasible, rfl, p508Value⟩

-- 原稿必要片段。G 为合同空间，valid、ic 分别为有效性和激励相容性。
-- 对每个可行原始决策要求存在同一公开计划的合同，允许任意私有提升。
-- 承诺过程和可实现集合均显式量化，未预设任何计划不可实现。
def p508FrozenFragment (p : Parameter) (d : Input p)
    (m : ModelJudge.Model (Input p) (Plan p) (Value p)) : Prop :=
  ∃ (G : Type) (valid ic : G → Prop)
    (publicPlan : G → Plan p)
    (u : G → Fin p.nAgent → ℝ)
    (U : Set (Fin p.nAgent → ℝ)),
    (∀ x : m.Raw d, m.feasible d x →
      ∃ g : G, valid g ∧ ic g ∧ publicPlan g = m.observe d x) ∧
    (∀ g : G, valid g →
      ∃ W : Fin p.nAgent → p.History → ℝ,
        ∀ i : Fin p.nAgent,
          d.adapted (W i) ∧ d.rightContinuous (W i) ∧
          (∀ h : p.History, 0 ≤ W i h ∧ W i h ≤ d.upper) ∧
          W i d.start = d.pre (W i) d.start ∧
          d.pre (W i) d.start = u g i) ∧
    (∀ w : Fin p.nAgent → ℝ,
      w ∈ U ↔
        (∀ i, 0 ≤ w i ∧ w i ≤ d.upper) ∧
        ∃ g : G, valid g ∧ ic g ∧ u g = w) ∧
    (p.nAgent = 1 → U = ∅)

-- 由 F17、F19 逐分量推出盒约束，再用 F27 的存在量给出共同兑现见证。
-- 最后才调用 F38，故排除的是所有可能的合同及私有提升。
theorem p508SingletonExclusion
    (p : Parameter) (d : Input p)
    (m : ModelJudge.Model (Input p) (Plan p) (Value p))
    (hn : p.nAgent = 1)
    (hf : p508FrozenFragment p d m) :
    ∀ x : m.Raw d, ¬ m.feasible d x := by
  obtain ⟨G, valid, ic, publicPlan, u, U,
    hcover, hpromise, hrealize, hempty⟩ := hf
  intro x hx
  obtain ⟨g, hv, hi, _⟩ := hcover x hx
  obtain ⟨W, hW⟩ := hpromise g hv
  have hbox : ∀ i, 0 ≤ u g i ∧ u g i ≤ d.upper := by
    intro i
    obtain ⟨_, _, hb, hstart, hu⟩ := hW i
    rw [← hu, ← hstart]
    exact hb d.start
  have hmem : u g ∈ U :=
    (hrealize (u g)).mpr ⟨hbox, g, hv, hi, rfl⟩
  rw [hempty hn] at hmem
  exact hmem

theorem p508NoSubmittedPoint
    (m : ModelJudge.Model (Input p508Param) (Plan p508Param)
      (Value p508Param))
    (hf : p508FrozenFragment p508Param p508Data m) :
    ∀ q : Plan p508Param, ∀ v : Value p508Param,
      ¬ PlanGraph.Reachable m p508Data q v := by
  intro q v hr
  obtain ⟨x, hx, _, _⟩ := hr
  exact p508SingletonExclusion p508Param p508Data m rfl hf x hx

theorem verified :
    ∀ m : ModelJudge.Model (Input p508Param) (Plan p508Param)
      (Value p508Param),
      p508FrozenFragment p508Param p508Data m →
      ¬ PlanGraph.Equivalent (model p508Param) m := by
  intro m hf he
  obtain ⟨hd, hr⟩ := p508ReferencePoint
  have hm : PlanGraph.Reachable m p508Data p508Plan 2 :=
    (he.2 p508Data hd p508Plan 2).mp hr
  exact p508NoSubmittedPoint m hf p508Plan 2 hm

end
#check _root_.verified
#print axioms verified
