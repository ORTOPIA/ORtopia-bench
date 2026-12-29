import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 单人输入取 p508Data，另取仅将成本改为负一的合法原输入。公开坐标为份额 X 和累计支付 L，零努力强度下沿无事件路径计算 F20 与 F25，恒定合同的效用为一、利润为二。
-- ROWS: F01,F02,F03,F04,F05,F06,F07,F08,F09,F10,F11,F12,F13,F14,F15,F16,F17,F18,F19,F20,F21,F22,F24,F25,F27,F38,F50,F51,F53
-- CAVEAT: F24、F50 主问题在原单人见证处双方均可行。负成本分离接受域，但 Equivalent 只比较参考接受输入上的图。最终整模反证保留冻结的全局 F38，另证它与合同定义矛盾，不声称删除 F38 后主问题的图在共同输入域上分离。

abbrev P508Model :=
  ModelJudge.Model (Input p508Param) (Plan p508Param) (Value p508Param)

def p508Case (c : ℝ) : Input p508Param :=
  { p508Data with loss := c }

-- F51 的标量输入提升。对称性在单人情形自动满足。
-- C、b、承诺上限均为有限实数，不加入参考独有的非负限制。
structure P508Tuple (d : Input p508Param) where
  dl : ℝ
  agents : 1 ≤ p508Param.nAgent
  discount : 0 < d.discount
  platform : 0 ≤ d.platformRevenue
  agent : 0 ≤ d.agentRevenue
  high : 0 < d.highRate
  decrease : 0 < dl
  bounded : dl ≤ d.highRate
  low : d.lowRate = d.highRate - dl
  nonnegative : 0 ≤ d.lowRate

def p508TupleAt (c : ℝ) : P508Tuple (p508Case c) where
  dl := 1
  agents := by decide
  discount := by norm_num [p508Case, p508Data]
  platform := by norm_num [p508Case, p508Data]
  agent := by norm_num [p508Case, p508Data]
  high := by norm_num [p508Case, p508Data]
  decrease := by norm_num
  bounded := by norm_num [p508Case, p508Data]
  low := by norm_num [p508Case, p508Data]
  nonnegative := by norm_num [p508Case, p508Data]

theorem p508RecoverDecrease (d : Input p508Param) (t : P508Tuple d) :
    d.highRate - d.lowRate = t.dl := by
  rw [t.low, sub_sub_cancel]

structure P508Contract where
  plan : Plan p508Param
  instant : Fin 1 → P508History → ℝ
  rate : Fin 1 → P508History → ℝ
  response : Fin 1 → Fin 1 → P508History → ℝ
  promise : Fin 1 → P508History → ℝ

-- F20、F21 的全努力效用。零强度使全努力路径无事件。
def p508Utility (g : P508Contract) (i : Fin 1) : ℝ :=
  p508DiscountedPayment 1 (g.plan.pay i) +
    1 * p508DiscountedFlow 1 (g.plan.share i)

-- F25 第一式，保留经营收入、事件损失和逐人支付现值。
def p508Profit (c : ℝ) (q : Plan p508Param) : ℝ :=
  ((2 : ℝ) - 0 * c) / 1 -
    Finset.sum Finset.univ
      (fun i : Fin 1 => p508DiscountedPayment 1 (q.pay i))

-- F13 至 F15。即时支付的和包含零时刻，连续支付按时间积分。
def p508Payments (g : P508Contract) : Prop :=
  (∀ i, p508Predictable (g.plan.share i) ∧
    p508Predictable (g.instant i) ∧ p508Predictable (g.rate i) ∧
    ∀ j, p508Predictable (g.response i j)) ∧
  (∀ h : P508History,
    Finset.sum Finset.univ (fun i : Fin 1 => g.plan.share i h) = 1 ∧
    ∀ i : Fin 1, 0 ≤ g.plan.share i h ∧ g.plan.share i h ≤ 1 ∧
      0 ≤ g.instant i h ∧ 0 ≤ g.rate i h ∧
      0 ≤ g.plan.pay i h ∧
      (∀ a : P508History, p508Data.precedes a h →
        g.plan.pay i a ≤ g.plan.pay i h) ∧
      ∃ z : ℝ,
        HasSum (fun s : Set.Icc (0 : ℝ) h.time =>
          g.instant i (p508Cut h s.val)) z ∧
        MeasureTheory.IntegrableOn
          (fun s : ℝ => g.rate i (p508Cut h s))
          (Set.Ioc 0 h.time) ∧
        g.plan.pay i h = z + p508Data.integrateTo h (g.rate i))

-- F07、F16。自身扣减下界和每个事后承诺的双侧界分别保留。
def p508Responses (g : P508Contract) : Prop :=
  ∀ (i j : Fin 1) (h : P508History),
    g.response i i h ≥ (0 / (1 - 0)) * g.plan.share i h ∧
    0 ≤ p508Pre (g.promise i) h - g.response i j h ∧
    p508Pre (g.promise i) h - g.response i j h ≤ 1

def p508Promises (g : P508Contract) : Prop :=
  ∀ i : Fin 1,
    p508Adapted (g.promise i) ∧
    p508RightContinuous (g.promise i) ∧
    (∀ h, 0 ≤ g.promise i h ∧ g.promise i h ≤ p508Data.upper) ∧
    g.promise i p508Start = p508Pre (g.promise i) p508Start ∧
    p508Pre (g.promise i) p508Start = p508Utility g i

-- F18 的支付前漂移仍保留全部事件响应项。
def p508Drift (g : P508Contract) (i : Fin 1) (h : P508History) : ℝ :=
  1 * p508Pre (g.promise i) h - 1 * g.plan.share i h +
    0 * Finset.sum Finset.univ (fun j : Fin 1 => g.response i j h)

-- 两个前缀积分之差对应左开右闭区间，支付增量另扣。
def p508Dynamics (g : P508Contract) : Prop :=
  ∀ (i : Fin 1) (h : P508History) (a : ℝ), 0 ≤ a → a < h.time →
    g.promise i h =
      g.promise i (p508Cut h a) +
      (p508Data.integrateTo h (p508Drift g i) -
        p508Data.integrateTo (p508Cut h a) (p508Drift g i)) -
      Finset.sum Finset.univ (fun j : Fin 1 =>
        p508Data.countIntegralTo j h (g.response i j) -
        p508Data.countIntegralTo j (p508Cut h a) (g.response i j)) -
      (g.plan.pay i h - g.plan.pay i (p508Cut h a))

def p508Valid (g : P508Contract) : Prop :=
  p508Payments g ∧ p508Responses g ∧ p508Promises g ∧ p508Dynamics g

abbrev P508Path := ℝ → P508History
abbrev P508Intensity := P508History → ℝ

-- F11 的概率期望保常数。以下常量合同证明适用于每种这样的期望，
-- 因而不需要补入独立性或指定偏离下的联合依赖结构。
structure P508Expectation where
  average : P508Intensity → (P508Path → ℝ) → ℝ
  preservesConstants :
    ∀ (r : P508Intensity) (z : ℝ), average r (fun _ => z) = z

def p508Deviation (r : P508Intensity) : Prop :=
  p508Predictable r ∧ ∀ h, r h = 0 ∨ r h = 1

-- F20 的支付积分采用累计支付分部积分式。
-- b 为零，故两种努力状态的流量收入率均为一。
def p508PathUtility (g : P508Contract) (i : Fin 1)
    (k : P508Path) : ℝ :=
  MeasureTheory.integral
    (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    (fun t : ℝ => (1 * Real.exp (-1 * t)) * g.plan.pay i (k t)) +
  (g.plan.share i p508Start / 1 +
    MeasureTheory.integral
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      (fun t : ℝ => Real.exp (-1 * t) *
        (g.plan.share i (k t) * 1 - g.plan.share i p508Start)))

def p508IC (e : P508Expectation) (g : P508Contract) : Prop :=
  ∀ (i : Fin 1) (r : P508Intensity), p508Deviation r →
    p508Utility g i ≥ e.average r (p508PathUtility g i)

def p508Box (w : Fin 1 → ℝ) : Prop :=
  ∀ i, 0 ≤ w i ∧ w i ≤ p508Data.upper

-- F24、F27 的合同定义同时给出必要性与充分性。
def p508Attainable (e : P508Expectation) : Set (Fin 1 → ℝ) :=
  {w | p508Box w ∧
    ∃ g : P508Contract, p508Valid g ∧ p508IC e g ∧ p508Utility g = w}

def p508ConstantContract : P508Contract where
  plan := p508Plan
  instant := fun _ _ => 0
  rate := fun _ _ => 0
  response := fun _ _ _ => 0
  promise := fun _ _ => 1

theorem p508ConstantUtility (i : Fin 1) :
    p508Utility p508ConstantContract i = 1 := by
  change p508DiscountedPayment 1 (fun _ => 0) +
    1 * p508DiscountedFlow 1 (fun _ => 1) = 1
  rw [p508PaymentZero, p508FlowOne]
  norm_num

theorem p508ConstantProfit (c : ℝ) :
    p508Profit c p508ConstantContract.plan = 2 := by
  simp [p508Profit, p508ConstantContract, p508Plan, p508PaymentZero]

theorem p508ConstantValid : p508Valid p508ConstantContract := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    exact ⟨p508PredictableConst 1, p508PredictableConst 0,
      p508PredictableConst 0, fun _ => p508PredictableConst 0⟩
  · intro h
    refine ⟨?_, ?_⟩
    · change Finset.sum Finset.univ (fun _i : Fin 1 => (1 : ℝ)) = 1
      simp
    · intro i
      refine ⟨zero_le_one, le_rfl, le_rfl, le_rfl, le_rfl,
        fun _ _ => le_rfl, 0, hasSum_zero, ?_, ?_⟩
      · simp [p508ConstantContract, MeasureTheory.IntegrableOn]
      · simp [p508ConstantContract, p508Plan, p508Data]
  · intro i j h
    norm_num [p508ConstantContract, p508Plan, p508PreConst]
  · intro i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _ _
      rfl
    · intro h
      exact continuous_const.continuousWithinAt
    · intro h
      exact ⟨zero_le_one, le_rfl⟩
    · exact (p508PreConst 1 p508Start).symm
    · rw [p508ConstantUtility]
      exact p508PreConst 1 p508Start
  · intro i h a _ _
    simp [p508ConstantContract, p508Plan, p508Data, p508Drift,
      p508PreConst, p508Param]

-- 沿每条路径，零支付与恒一份额使偏离效用也恰为一。
theorem p508ConstantIC (e : P508Expectation) :
    p508IC e p508ConstantContract := by
  intro i r _
  have hp : p508PathUtility p508ConstantContract i =
      (fun _ : P508Path => (1 : ℝ)) := by
    funext k
    simp [p508PathUtility, p508ConstantContract, p508Plan]
  rw [p508ConstantUtility, hp, e.preservesConstants]

theorem p508OneAttainable (e : P508Expectation) :
    (fun _ : Fin 1 => (1 : ℝ)) ∈ p508Attainable e := by
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, p508ConstantContract,
    p508ConstantValid, p508ConstantIC e, ?_⟩
  funext i
  exact p508ConstantUtility i

-- F38 作为辅助命题时，由合同定义直接反驳其单人分支。
theorem p508RefuteAuxiliary (e : P508Expectation) :
    ¬ (p508Param.nAgent = 1 → p508Attainable e = ∅) := by
  intro h
  have hw := p508OneAttainable e
  rw [h rfl] at hw
  exact hw

-- 主问题在整个成本族使用具体合同，其他输入保留任意补全。
abbrev P508BusinessRaw (m : P508Model) (d : Input p508Param) :=
  {g : P508Contract // d = p508Case d.loss} ⊕
  {x : m.Raw d // d ≠ p508Case d.loss}

-- 输入提升同时进入 Raw 与 accepts，不把原输入条件添作方案限制。
def p508Main (m : P508Model) (e : P508Expectation) :
    P508Model where
  Raw := fun d => P508Tuple d × P508BusinessRaw m d
  accepts := fun d => Nonempty (P508Tuple d)
  feasible := fun d x =>
    Sum.elim
      (fun g => p508Valid g.val ∧ p508IC e g.val)
      (fun y => m.feasible d y.val) x.2
  observe := fun d x =>
    Sum.elim
      (fun g => g.val.plan)
      (fun y => m.observe d y.val) x.2
  value := fun d x =>
    Sum.elim
      (fun g => p508Profit d.loss g.val.plan)
      (fun y => m.value d y.val) x.2
  sense := (Bound.restrict m (fun _ _ _ => True)).sense

theorem p508SourcePoint (m : P508Model) (e : P508Expectation) (c : ℝ) :
    (p508Main m e).accepts (p508Case c) ∧
    PlanGraph.Reachable (p508Main m e) (p508Case c) p508Plan 2 := by
  refine ⟨⟨p508TupleAt c⟩, ?_⟩
  refine ⟨⟨p508TupleAt c, Sum.inl ⟨p508ConstantContract, rfl⟩⟩,
    ?_, ?_, ?_⟩
  · exact ⟨p508ConstantValid, p508ConstantIC e⟩
  · rfl
  · exact p508ConstantProfit c

-- 原单人公开计划与利润在两个主问题中均可实现。
theorem p508MainAgreement (m : P508Model) (e : P508Expectation) :
    PlanGraph.Reachable (model p508Param) p508Data p508Plan 2 ∧
    PlanGraph.Reachable (p508Main m e) p508Data p508Plan 2 := by
  exact ⟨p508ReferencePoint.2, (p508SourcePoint m e 1).2⟩

-- F04、F53 允许负成本，参考接受谓词另要求成本非负。
theorem p508NegativeReference :
    ¬ (model p508Param).accepts (p508Case (-1)) := by
  intro h
  have hc : (0 : ℝ) ≤ -1 := h.2.2.2.1
  norm_num at hc

-- 这是接受域差异及原稿可行点，不能用它冒充参考接受域内的图反例。
theorem p508DomainDifference (m : P508Model) (e : P508Expectation) :
    (p508Main m e).accepts (p508Case (-1)) ∧
    ¬ (model p508Param).accepts (p508Case (-1)) ∧
    PlanGraph.Reachable (p508Main m e) (p508Case (-1)) p508Plan 2 := by
  exact ⟨(p508SourcePoint m e (-1)).1, p508NegativeReference,
    (p508SourcePoint m e (-1)).2⟩

-- 以下单独审核把 F38 保留为全局断言的冻结整模。
-- 逐项保留 F27 的双向定义和 F38 的单人分支。
-- 可实现集合是全局派生对象，其定义遍历全部合同。
def p508GlobalRows (e : P508Expectation)
    (q : Plan p508Param) (v : Value p508Param) : Prop :=
  ∃ (U : Set (Fin 1 → ℝ)) (g : P508Contract),
    (∀ w : Fin 1 → ℝ,
      w ∈ U ↔ p508Box w ∧
        ∃ k : P508Contract, p508Valid k ∧ p508IC e k ∧
          p508Utility k = w) ∧
    (p508Param.nAgent = 1 → U = ∅) ∧
    p508Valid g ∧ p508IC e g ∧
    g.plan = q ∧ v = p508Profit p508Data.loss g.plan

def p508Candidate (m : P508Model) (e : P508Expectation) : P508Model :=
  Bound.atInput (p508Main m e) p508Data (p508GlobalRows e)

-- 任何全局解释所给的集合都由 F27 唯一确定。
theorem p508RealizationUnique (e : P508Expectation)
    (U : Set (Fin 1 → ℝ))
    (hr : ∀ w : Fin 1 → ℝ,
      w ∈ U ↔ p508Box w ∧
        ∃ k : P508Contract, p508Valid k ∧ p508IC e k ∧
          p508Utility k = w) :
    U = p508Attainable e := by
  apply Set.ext
  intro w
  exact hr w

-- 若有冻结整模的任一提升，其全局集合和单人断言便可用于
-- 全部提升。每个提升的合同仍由自己的公开投影与精确利润见证。
theorem p508GlobalBridge (m : P508Model) (e : P508Expectation)
    (U : Set (Fin 1 → ℝ))
    (hr : ∀ w : Fin 1 → ℝ,
      w ∈ U ↔ p508Box w ∧
        ∃ k : P508Contract, p508Valid k ∧ p508IC e k ∧
          p508Utility k = w)
    (hn : p508Param.nAgent = 1 → U = ∅) :
    p508FrozenFragment p508Param p508Data (p508Candidate m e) := by
  refine ⟨P508Contract, p508Valid, p508IC e, P508Contract.plan,
    p508Utility, U, ?_, ?_, hr, hn⟩
  · intro x hx
    obtain ⟨_, g, _, _, hv, hi, hp, _⟩ :=
      Bound.rowHolds (p508Main m e) p508Data (p508GlobalRows e) x hx
    exact ⟨g, hv, hi, hp⟩
  · intro g hg
    exact ⟨g.promise, hg.2.2.1⟩

-- 完整的 F27 与 F38 在此输入不能同时成立。
-- 该结论使用 F24 的充分方向及真实合同，不依赖参考模型。
theorem p508GlobalInconsistency (e : P508Expectation)
    (U : Set (Fin 1 → ℝ))
    (hr : ∀ w : Fin 1 → ℝ,
      w ∈ U ↔ p508Box w ∧
        ∃ k : P508Contract, p508Valid k ∧ p508IC e k ∧
          p508Utility k = w) :
    ¬ (p508Param.nAgent = 1 → U = ∅) := by
  rw [p508RealizationUnique e U hr]
  exact p508RefuteAuxiliary e

-- 参考接受的原单人实例提供公开图点。假定图等价就必须存在
-- 同计划同利润的冻结提升，由该提升提取 F27、F38 的全局见证，
-- 再由 Fragment 的盒约束与共同兑现推导排除全部提升。
theorem p508FrozenSeparation (m : P508Model) (e : P508Expectation) :
    ¬ PlanGraph.Equivalent (model p508Param) (p508Candidate m e) := by
  intro he
  obtain ⟨hd, hp⟩ := p508ReferencePoint
  have hs : PlanGraph.Reachable (p508Candidate m e)
      p508Data p508Plan 2 :=
    (he.2 p508Data hd p508Plan 2).mp hp
  obtain ⟨x, hx, _, _⟩ := hs
  obtain ⟨U, _, hr, hn, _, _, _, _⟩ :=
    Bound.rowHolds (p508Main m e) p508Data (p508GlobalRows e) x hx
  exact verified (p508Candidate m e)
    (p508GlobalBridge m e U hr hn) he

theorem strictResult : ∀ m : P508Model, ∀ e : P508Expectation,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p508Param)
      (p508Candidate m e) := by
  intro m e
  exact PlanGraph.Strict.refuted_iff.mpr (p508FrozenSeparation m e)

end
#print axioms strictResult
