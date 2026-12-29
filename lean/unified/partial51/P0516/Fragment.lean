import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- TYPE: necessary
-- IDS: f_hist_space, f_record, f_actions, f_demand, f_sales, f_indep, f_inv, f_profit, f_J, f_obj, f_mu2pt, f_g_theta
-- CLAIM: 两期，售价区间 [1,3]，初始库存 0，需求曲线 4-p，流失和持有成本均为 1。
-- CLAIM: 参考方案售价恒为 3，两期目标库存分别为 10 和 11，精确期望累计利润为 -13。
-- CLAIM: 给出独立对称两点扰动的具体输入，负需求概率为 1/2，原稿首期售价必须不超过 5/2。
-- CLAIM: 另对任意概率种子构造分层对称扰动族，负需求概率恒为 1/6，精确利润仍为 -13。
-- CLAIM: 对所有保留原稿首期必要片段的模型，排除该公开方案的全部提升并证明联合图不等价。
-- LINK: f_hist_space 的销量坐标按原式取非负实数，f_record 必须追加实际销量，不修正负需求。
-- LINK: 隐藏样本空间、扰动、行动、需求、销量和记录均可另选，只要求首期边缘律相同和记录几乎处处成立。
-- LINK: 具体两点输入属于题述有限近似，四条路径等概率。连续族使用 (0,1] 与 [-3/2,3/2] 上的种子。
-- LINK: 种子两坐标取独立均匀分布时，分层构造对应 θ=0 的连续环境。族定理只需种子为概率测度。
-- LINK: Lean 无条件构造并验证具体两点输入。连续族定理不另行构造勒贝格测度或证明其存在。
-- LINK: 比较依据为实际 WholeReference.model 的接受条件，未将原稿其余基准分析条款当作证明假设。

open WholeReference MeasureTheory Set
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

abbrev P516Shock := ↥(Icc (-(3 / 2) : ℝ) (3 / 2))

abbrev P516Omega := P516Shock × P516Shock

abbrev P516History := ℝ × List (ℝ × ℝ × ℝ)

abbrev p516Parameter : Parameter :=
  ⟨2, P516History, P516Omega, inferInstance⟩

def p516Reverse (u : P516Shock) : P516Shock :=
  ⟨-u.val, by
    constructor
    · linarith [u.property.2]
    · linarith [u.property.1]⟩

def p516Flip (w : P516Omega) : P516Omega :=
  (p516Reverse w.1, p516Reverse w.2)

theorem p516ReverseMeasurable :
    Measurable p516Reverse := by
  unfold p516Reverse
  apply Measurable.subtype_mk
  exact measurable_subtype_coe.neg

theorem p516FlipMeasurable :
    Measurable p516Flip := by
  exact (p516ReverseMeasurable.comp measurable_fst).prod_mk
    (p516ReverseMeasurable.comp measurable_snd)

def p516Half : ENNReal := ENNReal.ofReal (1 / 2 : ℝ)

theorem p516HalfNe : p516Half ≠ 0 := by
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))

theorem p516HalfDouble :
    p516Half * (1 + 1) = 1 := by
  unfold p516Half
  rw [mul_add, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def p516Law (ρ : Measure P516Omega) : Measure P516Omega :=
  p516Half • (ρ + Measure.map p516Flip ρ)

theorem p516LawApply (ρ : Measure P516Omega)
    (s : Set P516Omega) (hs : MeasurableSet s) :
    p516Law ρ s =
      p516Half * (ρ s + ρ (p516Flip ⁻¹' s)) := by
  rw [p516Law, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply p516FlipMeasurable hs]
  rfl

theorem p516LawProb (ρ : Measure P516Omega)
    [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (p516Law ρ) := by
  constructor
  change p516Law ρ univ = 1
  rw [p516LawApply ρ univ MeasurableSet.univ,
    Set.preimage_univ, measure_univ]
  exact p516HalfDouble

def p516Noise (w : P516Omega) (n : ℕ) : ℝ :=
  if n = 0 then w.1.val else w.2.val

def p516Curve (p : ℝ) : ℝ := 4 - p

def p516Step (h : P516History) (p y o : ℝ) : P516History :=
  (y - o, h.2 ++ [(p, y, o)])

def p516Trace (P Y : P516History → ℝ) (w : P516Omega) :
    ℕ → P516History
  | 0 => (0, [])
  | n + 1 =>
    let h := p516Trace P Y w n
    p516Step h (P h) (Y h)
      (min (p516Curve (P h) + p516Noise w n) (Y h))

def p516Data (ρ : Measure P516Omega) : Input p516Parameter where
  low := 1
  high := 3
  initial := 0
  penalty := 1
  holding := 1
  curve := p516Curve
  shock := fun w i => p516Noise w i.val
  firstInfo := (0, [])
  advance := p516Step
  inventory := fun P Y w n => (p516Trace P Y w n).1
  history := p516Trace
  law := p516Law ρ

def p516Plan : Plan p516Parameter where
  post := fun _ => 3
  target := fun h => max (10 + (h.2.length : ℝ)) h.1

theorem p516Accepted (ρ : Measure P516Omega)
    [IsProbabilityMeasure ρ] :
    (model p516Parameter).accepts (p516Data ρ) := by
  exact ⟨p516LawProb ρ, by decide,
    by norm_num [p516Data], by norm_num [p516Data]⟩

theorem p516StockIdentity (y v : ℝ) :
    y - min v y = max (y - v) 0 := by
  rcases le_total v y with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]

def p516Stock (w : P516Omega) (n : ℕ) : ℝ :=
  p516Plan.target
    (p516Trace p516Plan.post p516Plan.target w n)

theorem p516FirstStock (w : P516Omega) :
    p516Stock w 0 = 10 := by
  change max (10 + ((0 : ℕ) : ℝ)) 0 = 10
  rw [Nat.cast_zero, add_zero,
    max_eq_left (by norm_num : (0 : ℝ) ≤ 10)]

theorem p516SecondStock (w : P516Omega) :
    p516Stock w 1 = 11 := by
  have hd : p516Curve 3 + p516Noise w 0 ≤ 10 := by
    change 4 - (3 : ℝ) + w.1.val ≤ 10
    linarith [w.1.property.2]
  change max (10 + ((1 : ℕ) : ℝ))
    (p516Stock w 0 -
      min (p516Curve 3 + p516Noise w 0) (p516Stock w 0)) = 11
  rw [p516FirstStock, min_eq_left hd, Nat.cast_one]
  have hs : 10 - (p516Curve 3 + p516Noise w 0) ≤ 10 + 1 := by
    change 10 - (4 - 3 + w.1.val) ≤ 10 + 1
    linarith [w.1.property.1]
  rw [max_eq_left hs]
  norm_num

def p516Receipt (y e : ℝ) : ℝ :=
  3 * min (p516Curve 3 + e) y -
    1 * max (p516Curve 3 + e - y) 0 -
    1 * max (y - (p516Curve 3 + e)) 0

def p516Flow (w : P516Omega) : ℝ :=
  ∑ i : Fin 2, p516Receipt (p516Stock w i.val) (p516Noise w i.val)

theorem p516ReceiptEq (y e : ℝ)
    (hy : 10 ≤ y) (he : e ≤ 3 / 2) :
    p516Receipt y e = 4 + 4 * e - y := by
  have hd : p516Curve 3 + e ≤ y := by
    unfold p516Curve
    linarith
  unfold p516Receipt
  rw [min_eq_left hd, max_eq_right (sub_nonpos.mpr hd),
    max_eq_left (sub_nonneg.mpr hd)]
  unfold p516Curve
  ring

theorem p516FlowEq (w : P516Omega) :
    p516Flow w = -(13 - 4 * w.1.val - 4 * w.2.val) := by
  rw [p516Flow, Fin.sum_univ_two]
  change p516Receipt (p516Stock w 0) w.1.val +
    p516Receipt (p516Stock w 1) w.2.val = _
  rw [p516FirstStock, p516SecondStock,
    p516ReceiptEq 10 w.1.val le_rfl w.1.property.2,
    p516ReceiptEq 11 w.2.val (by norm_num) w.2.property.2]
  ring

theorem p516LossNonneg (w : P516Omega) :
    0 ≤ 13 - 4 * w.1.val - 4 * w.2.val := by
  linarith [w.1.property.2, w.2.property.2]

theorem p516PositivePart (ρ : Measure P516Omega) :
    SignedIntegral.pos (p516Law ρ) p516Flow = 0 := by
  have he :
      (fun w : P516Omega => ENNReal.ofReal (p516Flow w)) =
        (fun _ : P516Omega => (0 : ENNReal)) := by
    funext w
    apply ENNReal.ofReal_of_nonpos
    rw [p516FlowEq]
    exact neg_nonpos.mpr (p516LossNonneg w)
  unfold SignedIntegral.pos
  rw [he, lintegral_zero]

theorem p516Feasible (ρ : Measure P516Omega) :
    (model p516Parameter).feasible (p516Data ρ) p516Plan := by
  constructor
  · change SignedIntegral.pos (p516Law ρ) p516Flow ≠ ⊤
    rw [p516PositivePart]
    exact ENNReal.zero_ne_top
  · apply Filter.eventually_of_forall
    intro w
    refine ⟨rfl, rfl, ?_⟩
    intro i
    refine ⟨?_, le_rfl, le_max_right _ _, ?_, ?_⟩
    · change (3 : ℝ) ≥ 1
      norm_num
    · change (p516Trace p516Plan.post p516Plan.target w
          (i.val + 1)).1 =
        max (p516Stock w i.val -
          (p516Curve 3 + p516Noise w i.val)) 0
      rw [p516Trace]
      exact p516StockIdentity (p516Stock w i.val)
        (p516Curve 3 + p516Noise w i.val)
    · change p516Trace p516Plan.post p516Plan.target w
          (i.val + 1) =
        p516Step (p516Trace p516Plan.post p516Plan.target w i.val)
          3 (p516Stock w i.val)
          (min (p516Curve 3 + p516Noise w i.val)
            (p516Stock w i.val))
      rw [p516Trace]
      rfl

-- 利用对称配对直接计算负部积分，无需依赖乘积积分定理。
def p516Loss (w : P516Omega) : ENNReal :=
  ENNReal.ofReal (13 - 4 * w.1.val - 4 * w.2.val)

theorem p516FirstMeasurable :
    Measurable (fun w : P516Omega => w.1.val) :=
  measurable_subtype_coe.comp measurable_fst

theorem p516SecondMeasurable :
    Measurable (fun w : P516Omega => w.2.val) :=
  measurable_subtype_coe.comp measurable_snd

theorem p516LossMeasurable :
    Measurable p516Loss := by
  unfold p516Loss
  apply Measurable.ennreal_ofReal
  exact (measurable_const.sub
    (measurable_const.mul p516FirstMeasurable)).sub
      (measurable_const.mul p516SecondMeasurable)

theorem p516PairedLoss (w : P516Omega) :
    p516Loss w + p516Loss (p516Flip w) = ENNReal.ofReal 26 := by
  unfold p516Loss
  rw [← ENNReal.ofReal_add (p516LossNonneg w)
    (p516LossNonneg (p516Flip w))]
  apply congrArg ENNReal.ofReal
  change 13 - 4 * w.1.val - 4 * w.2.val +
    (13 - 4 * (-w.1.val) - 4 * (-w.2.val)) = 26
  ring

theorem p516NegativePart (ρ : Measure P516Omega)
    [IsProbabilityMeasure ρ] :
    SignedIntegral.neg (p516Law ρ) p516Flow =
      ENNReal.ofReal 13 := by
  have he :
      (fun w : P516Omega => ENNReal.ofReal (-p516Flow w)) =
        p516Loss := by
    funext w
    change ENNReal.ofReal (-p516Flow w) =
      ENNReal.ofReal (13 - 4 * w.1.val - 4 * w.2.val)
    rw [p516FlowEq, neg_neg]
  have hm :
      (∫⁻ w, p516Loss w ∂Measure.map p516Flip ρ) =
        ∫⁻ w, p516Loss (p516Flip w) ∂ρ := by
    exact lintegral_map p516LossMeasurable p516FlipMeasurable
  have ha :
      (∫⁻ w, p516Loss w + p516Loss (p516Flip w) ∂ρ) =
        (∫⁻ w, p516Loss w ∂ρ) +
          ∫⁻ w, p516Loss (p516Flip w) ∂ρ := by
    rw [lintegral_add_left p516LossMeasurable]
  have hc :
      (fun w : P516Omega => p516Loss w + p516Loss (p516Flip w)) =
        (fun _ : P516Omega => ENNReal.ofReal 26) := by
    funext w
    exact p516PairedLoss w
  unfold SignedIntegral.neg
  rw [he, p516Law, lintegral_smul_measure,
    lintegral_add_measure, hm, ← ha, hc,
    lintegral_const, measure_univ, mul_one]
  change ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal 26 =
    ENNReal.ofReal 13
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

-- 直接采用参考文件的扩展实数差值表示数值 0-13。
def p516Score : Value p516Parameter :=
  SignedIntegral.difference 0 (ENNReal.ofReal 13)

theorem p516Value (ρ : Measure P516Omega)
    [IsProbabilityMeasure ρ] :
    (model p516Parameter).value (p516Data ρ) p516Plan =
      p516Score := by
  change SignedIntegral.integral (p516Law ρ) p516Flow = p516Score
  unfold SignedIntegral.integral p516Score
  rw [p516PositivePart, p516NegativePart]

theorem p516ReferenceReachable (ρ : Measure P516Omega)
    [IsProbabilityMeasure ρ] :
    PlanGraph.Reachable (model p516Parameter)
      (p516Data ρ) p516Plan p516Score := by
  exact ⟨p516Plan, p516Feasible ρ, rfl, p516Value ρ⟩

-- 首期负需求事件，以及对称变换下的对应事件。
def p516Below (p : ℝ) : Set P516Omega :=
  {w | w.1.val < -p516Curve p}

def p516Above (p : ℝ) : Set P516Omega :=
  {w | p516Curve p < w.1.val}

theorem p516BelowMeasurable (p : ℝ) :
    MeasurableSet (p516Below p) := by
  exact measurableSet_lt p516FirstMeasurable measurable_const

theorem p516AboveMeasurable (p : ℝ) :
    MeasurableSet (p516Above p) := by
  exact measurableSet_lt measurable_const p516FirstMeasurable

theorem p516FlipBelow (p : ℝ) :
    p516Flip ⁻¹' p516Below p = p516Above p := by
  ext w
  change -w.1.val < -p516Curve p ↔ p516Curve p < w.1.val
  exact neg_lt_neg_iff

theorem p516Tail (ρ : Measure P516Omega) (p : ℝ) :
    p516Law ρ (p516Below p) =
      p516Half * (ρ (p516Below p) + ρ (p516Above p)) := by
  rw [p516LawApply ρ _ (p516BelowMeasurable p), p516FlipBelow]

-- 允许原稿提升使用自己的任意样本空间。
structure P516Source where
  space : Type
  measurable : MeasurableSpace space
  law : @Measure space measurable
  noise : space → ℝ

instance p516SourceMeasurable (s : P516Source) :
    MeasurableSpace s.space := s.measurable

-- 第二期决策之前的单条记录，严格保留原稿销量坐标的非负域。
abbrev P516Record :=
  (Icc (1 : ℝ) 3) × ℝ × (Ici (0 : ℝ))

def p516FirstRecord (ρ : Measure P516Omega)
    (a : Plan p516Parameter) (e : ℝ) : Prop :=
  ∃ (p y D o : ℝ) (r : P516Record),
    p = a.post (p516Data ρ).firstInfo ∧
    y = a.target (p516Data ρ).firstInfo ∧
    D = (p516Data ρ).curve p + e ∧
    o = min D y ∧
    (r.1.val, r.2.1, r.2.2.val) = (p, y, o)

-- f_indep 的首期边缘律和 f_actions、f_demand、f_sales、f_record 的联合片段。
def p516Fragment (ρ : Measure P516Omega)
    (a : Plan p516Parameter) : Prop :=
  ∃ s : P516Source,
    (∀ B : Set ℝ, MeasurableSet B →
      s.law {z | s.noise z ∈ B} =
        (p516Data ρ).law {w | (p516Data ρ).shock w 0 ∈ B}) ∧
    ∀ᵐ z ∂s.law, p516FirstRecord ρ a (s.noise z)

theorem p516RecordForcesDemand (ρ : Measure P516Omega)
    (a : Plan p516Parameter) (e : ℝ)
    (hr : p516FirstRecord ρ a e) :
    0 ≤ (p516Data ρ).curve (a.post (p516Data ρ).firstInfo) + e := by
  obtain ⟨p, y, D, o, r, hp, _hy, hD, ho, he⟩ := hr
  have hlast : r.2.2.val = o :=
    congrArg (fun t : ℝ × ℝ × ℝ => t.2.2) he
  have hnonneg : 0 ≤ o := by
    rw [← hlast]
    exact r.2.2.property
  have hd : 0 ≤ D := by
    rw [ho] at hnonneg
    exact hnonneg.trans (min_le_left _ _)
  rw [hD, hp] at hd
  exact hd

theorem p516NoNegativeMass (ρ : Measure P516Omega)
    (a : Plan p516Parameter) (ha : p516Fragment ρ a) :
    p516Law ρ (p516Below (a.post (p516Data ρ).firstInfo)) = 0 := by
  obtain ⟨s, hlaw, hrecord⟩ := ha
  let c := (p516Data ρ).curve (a.post (p516Data ρ).firstInfo)
  change (p516Data ρ).law
    {w | (p516Data ρ).shock w 0 ∈ Iio (-c)} = 0
  rw [← hlaw (Iio (-c)) measurableSet_Iio]
  rw [ae_iff] at hrecord
  refine measure_mono_null ?_ hrecord
  intro z hz hr
  have hd := p516RecordForcesDemand ρ a (s.noise z) hr
  change s.noise z < -c at hz
  change 0 ≤ c + s.noise z at hd
  linarith

theorem p516AddRightNe {x y : ENNReal} (hy : y ≠ 0) :
    x + y ≠ 0 := by
  intro h
  apply hy
  apply le_antisymm
  · calc
      y ≤ x + y := le_add_of_nonneg_left (zero_le x)
      _ = 0 := h
  · exact zero_le _

-- 上端点附近的每个开尾部都有正质量时，首期合法报价至多为 5/2。
def p516UpperSupport (ρ : Measure P516Omega) : Prop :=
  ∀ t : ℝ, t < 3 / 2 → ρ {w | t < w.1.val} ≠ 0

theorem p516PriceRestriction (ρ : Measure P516Omega)
    (hs : p516UpperSupport ρ)
    (a : Plan p516Parameter) (ha : p516Fragment ρ a) :
    a.post (p516Data ρ).firstInfo ≤ 5 / 2 := by
  have hz := p516NoNegativeMass ρ a ha
  rw [p516Tail] at hz
  by_contra h
  have hp : 5 / 2 < a.post (p516Data ρ).firstInfo :=
    lt_of_not_ge h
  have hc : p516Curve (a.post (p516Data ρ).firstInfo) < 3 / 2 := by
    unfold p516Curve
    linarith
  have hn : ρ (p516Above (a.post (p516Data ρ).firstInfo)) ≠ 0 :=
    hs _ hc
  exact (mul_ne_zero p516HalfNe (p516AddRightNe hn)) hz

theorem p516FragmentImpossible (ρ : Measure P516Omega)
    (hn : p516Law ρ (p516Below 3) ≠ 0) :
    ¬ p516Fragment ρ p516Plan := by
  intro h
  exact hn (p516NoNegativeMass ρ p516Plan h)

-- 对所有原稿模型的私有提升量词化，避免把单个原始决策的不匹配当成图差异。
def p516Exclusion (ρ : Measure P516Omega) : Prop :=
  ∀ m : ModelJudge.Model (Input p516Parameter)
      (Plan p516Parameter) (Value p516Parameter),
    (∀ r : m.Raw (p516Data ρ), m.feasible (p516Data ρ) r →
      p516Fragment ρ (m.observe (p516Data ρ) r)) →
    (∀ v : Value p516Parameter,
      ¬ PlanGraph.Reachable m (p516Data ρ) p516Plan v) ∧
    ¬ PlanGraph.Equivalent (model p516Parameter) m

theorem p516ExcludeAll (ρ : Measure P516Omega)
    [IsProbabilityMeasure ρ]
    (hn : p516Law ρ (p516Below 3) ≠ 0) :
    p516Exclusion ρ := by
  intro m hfaithful
  have excluded : ∀ v : Value p516Parameter,
      ¬ PlanGraph.Reachable m (p516Data ρ) p516Plan v := by
    intro v hv
    obtain ⟨r, hr, hplan, _hvalue⟩ := hv
    have hfrag := hfaithful r hr
    rw [hplan] at hfrag
    exact p516FragmentImpossible ρ hn hfrag
  refine ⟨excluded, ?_⟩
  intro hequiv
  exact excluded p516Score
    ((hequiv.2 (p516Data ρ) (p516Accepted ρ)
      p516Plan p516Score).mp (p516ReferenceReachable ρ))

-- 具体的两点近似。对称化前首期扰动固定为 3/2，第二期两种结果等概率。
-- 对称化后得到四个等概率点，两期扰动独立且共同均值为零。
def p516Plus : P516Shock :=
  ⟨3 / 2, by constructor <;> norm_num⟩

def p516Minus : P516Shock :=
  ⟨-(3 / 2), by constructor <;> norm_num⟩

def p516AtomA : P516Omega := (p516Plus, p516Plus)

def p516AtomB : P516Omega := (p516Plus, p516Minus)

def p516TwoBase : Measure P516Omega :=
  p516Half • (Measure.dirac p516AtomA + Measure.dirac p516AtomB)

theorem p516TwoApply (s : Set P516Omega) :
    p516TwoBase s =
      p516Half *
        (s.indicator (fun _ => (1 : ENNReal)) p516AtomA +
          s.indicator (fun _ => (1 : ENNReal)) p516AtomB) := by
  rw [p516TwoBase, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  rfl

theorem p516TwoFull (s : Set P516Omega)
    (ha : p516AtomA ∈ s) (hb : p516AtomB ∈ s) :
    p516TwoBase s = 1 := by
  rw [p516TwoApply, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
  exact p516HalfDouble

theorem p516TwoEmpty (s : Set P516Omega)
    (ha : p516AtomA ∉ s) (hb : p516AtomB ∉ s) :
    p516TwoBase s = 0 := by
  rw [p516TwoApply, Set.indicator_of_not_mem ha,
    Set.indicator_of_not_mem hb, add_zero, mul_zero]

instance p516TwoProb : IsProbabilityMeasure p516TwoBase := by
  constructor
  exact p516TwoFull univ (mem_univ _) (mem_univ _)

theorem p516TwoSupport : p516UpperSupport p516TwoBase := by
  intro t ht
  have he : p516TwoBase {w | t < w.1.val} = 1 := by
    apply p516TwoFull
    · exact ht
    · exact ht
  rw [he]
  exact one_ne_zero

theorem p516TwoNegativeProbability :
    p516Law p516TwoBase (p516Below 3) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  have hl : p516TwoBase (p516Below 3) = 0 := by
    apply p516TwoEmpty
    · change ¬ (3 / 2 : ℝ) < -(4 - 3)
      norm_num
    · change ¬ (3 / 2 : ℝ) < -(4 - 3)
      norm_num
  have hu : p516TwoBase (p516Above 3) = 1 := by
    apply p516TwoFull
    · change (4 - 3 : ℝ) < 3 / 2
      norm_num
    · change (4 - 3 : ℝ) < 3 / 2
      norm_num
  rw [p516Tail, hl, hu, zero_add, mul_one]
  rfl

theorem p516FourPaths (s : Set P516Omega)
    (hs : MeasurableSet s) :
    p516Law p516TwoBase s =
      p516Half *
        (p516Half *
          (s.indicator (fun _ => (1 : ENNReal)) p516AtomA +
            s.indicator (fun _ => (1 : ENNReal)) p516AtomB) +
         p516Half *
          ((p516Flip ⁻¹' s).indicator
              (fun _ => (1 : ENNReal)) p516AtomA +
            (p516Flip ⁻¹' s).indicator
              (fun _ => (1 : ENNReal)) p516AtomB)) := by
  rw [p516LawApply _ _ hs, p516TwoApply, p516TwoApply]

-- 连续环境的分层构造。首坐标 u 位于 (0,1]。
-- 以 2/3 权重取 u，以 1/3 权重取 1+u/2，再对两个坐标同时随机变号。
-- 对任意种子概率律均可精确求出首期负需求概率，且无需乘积积分模块。
abbrev P516Seed := ↥(Ioc (0 : ℝ) 1) × P516Shock

def p516Inner (z : P516Seed) : P516Omega :=
  (⟨z.1.val, by
    constructor
    · linarith [z.1.property.1]
    · linarith [z.1.property.2]⟩, z.2)

def p516Outer (z : P516Seed) : P516Omega :=
  (⟨1 + (1 / 2 : ℝ) * z.1.val, by
    constructor
    · linarith [z.1.property.1]
    · linarith [z.1.property.2]⟩, z.2)

theorem p516SeedFirst :
    Measurable (fun z : P516Seed => z.1.val) :=
  measurable_subtype_coe.comp measurable_fst

theorem p516InnerMeasurable :
    Measurable p516Inner := by
  unfold p516Inner
  apply Measurable.prod_mk
  · apply Measurable.subtype_mk
    exact p516SeedFirst
  · exact measurable_snd

theorem p516OuterMeasurable :
    Measurable p516Outer := by
  unfold p516Outer
  apply Measurable.prod_mk
  · apply Measurable.subtype_mk
    exact measurable_const.add (measurable_const.mul p516SeedFirst)
  · exact measurable_snd

def p516Mixture (ν : Measure P516Seed) : Measure P516Omega :=
  ENNReal.ofReal (2 / 3 : ℝ) • Measure.map p516Inner ν +
    ENNReal.ofReal (1 / 3 : ℝ) • Measure.map p516Outer ν

theorem p516MixtureApply (ν : Measure P516Seed)
    (s : Set P516Omega) (hs : MeasurableSet s) :
    p516Mixture ν s =
      ENNReal.ofReal (2 / 3 : ℝ) * ν (p516Inner ⁻¹' s) +
      ENNReal.ofReal (1 / 3 : ℝ) * ν (p516Outer ⁻¹' s) := by
  rw [p516Mixture, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.map_apply p516InnerMeasurable hs,
    Measure.map_apply p516OuterMeasurable hs]
  rfl

instance p516MixtureProb (ν : Measure P516Seed)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (p516Mixture ν) := by
  constructor
  change p516Mixture ν univ = 1
  rw [p516MixtureApply ν univ MeasurableSet.univ,
    Set.preimage_univ, Set.preimage_univ, measure_univ,
    mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem p516InnerBelow :
    p516Inner ⁻¹' p516Below 3 = ∅ := by
  ext z
  change z.1.val < -(4 - 3) ↔ False
  constructor
  · intro h
    linarith [z.1.property.1]
  · intro h
    exact False.elim h

theorem p516OuterBelow :
    p516Outer ⁻¹' p516Below 3 = ∅ := by
  ext z
  change 1 + (1 / 2 : ℝ) * z.1.val < -(4 - 3) ↔ False
  constructor
  · intro h
    linarith [z.1.property.1]
  · intro h
    exact False.elim h

theorem p516InnerAbove :
    p516Inner ⁻¹' p516Above 3 = ∅ := by
  ext z
  change 4 - 3 < z.1.val ↔ False
  constructor
  · intro h
    linarith [z.1.property.2]
  · intro h
    exact False.elim h

theorem p516OuterAbove :
    p516Outer ⁻¹' p516Above 3 = univ := by
  ext z
  change 4 - 3 < 1 + (1 / 2 : ℝ) * z.1.val ↔ True
  constructor
  · intro _
    exact True.intro
  · intro _
    linarith [z.1.property.1]

theorem p516NegativeProbability (ν : Measure P516Seed)
    [IsProbabilityMeasure ν] :
    p516Law (p516Mixture ν) (p516Below 3) =
      ENNReal.ofReal (1 / 6 : ℝ) := by
  rw [p516Tail,
    p516MixtureApply ν _ (p516BelowMeasurable 3),
    p516MixtureApply ν _ (p516AboveMeasurable 3),
    p516InnerBelow, p516OuterBelow,
    p516InnerAbove, p516OuterAbove]
  simp only [measure_empty, measure_univ, mul_zero, zero_add, mul_one]
  unfold p516Half
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

-- 若种子第一坐标的上端点为 1，则分层扰动的上端点为 3/2。
theorem p516MixtureSupport (ν : Measure P516Seed)
    (hs : ∀ t : ℝ, t < 1 → ν {z | t < z.1.val} ≠ 0) :
    p516UpperSupport (p516Mixture ν) := by
  intro t ht
  have hm : MeasurableSet {w : P516Omega | t < w.1.val} :=
    measurableSet_lt measurable_const p516FirstMeasurable
  rw [p516MixtureApply ν _ hm]
  apply p516AddRightNe
  apply mul_ne_zero
  · exact ne_of_gt
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3))
  · have hn := hs (2 * (t - 1)) (by linarith)
    have he :
        p516Outer ⁻¹' {w : P516Omega | t < w.1.val} =
          {z : P516Seed | 2 * (t - 1) < z.1.val} := by
      ext z
      change t < 1 + (1 / 2 : ℝ) * z.1.val ↔
        2 * (t - 1) < z.1.val
      constructor <;> intro h <;> linarith
    rw [he]
    exact hn

-- 汇总参考接受、逐期可行、完整积分值、联合图见证和原稿的全提升排除。
def p516Decision (ρ : Measure P516Omega) (q : ℝ) : Prop :=
  (model p516Parameter).accepts (p516Data ρ) ∧
  (model p516Parameter).feasible (p516Data ρ) p516Plan ∧
  (model p516Parameter).value (p516Data ρ) p516Plan = p516Score ∧
  PlanGraph.Reachable (model p516Parameter)
    (p516Data ρ) p516Plan p516Score ∧
  p516Law ρ (p516Below 3) = ENNReal.ofReal q ∧
  ¬ p516Fragment ρ p516Plan ∧
  p516Exclusion ρ

theorem p516DecisionOfMass (ρ : Measure P516Omega)
    [IsProbabilityMeasure ρ] (q : ℝ) (hq : 0 < q)
    (hm : p516Law ρ (p516Below 3) = ENNReal.ofReal q) :
    p516Decision ρ q := by
  have hn : p516Law ρ (p516Below 3) ≠ 0 := by
    rw [hm]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hq)
  exact ⟨p516Accepted ρ, p516Feasible ρ, p516Value ρ,
    p516ReferenceReachable ρ, hm,
    p516FragmentImpossible ρ hn, p516ExcludeAll ρ hn⟩

theorem verified :
    p516Decision p516TwoBase (1 / 2) ∧
    (∀ a : Plan p516Parameter,
      p516Fragment p516TwoBase a →
      a.post (p516Data p516TwoBase).firstInfo ≤ 5 / 2) ∧
    (∀ m : ModelJudge.Model (Input p516Parameter)
        (Plan p516Parameter) (Value p516Parameter),
      (∀ r : m.Raw (p516Data p516TwoBase),
        m.feasible (p516Data p516TwoBase) r →
        p516Fragment p516TwoBase
          (m.observe (p516Data p516TwoBase) r)) →
      (∀ v : Value p516Parameter,
        ¬ PlanGraph.Reachable m (p516Data p516TwoBase) p516Plan v) ∧
      ¬ PlanGraph.Equivalent (model p516Parameter) m) ∧
    (∀ (ν : Measure P516Seed) [IsProbabilityMeasure ν],
      p516Decision (p516Mixture ν) (1 / 6) ∧
      ((∀ t : ℝ, t < 1 → ν {z | t < z.1.val} ≠ 0) →
        ∀ a : Plan p516Parameter,
          p516Fragment (p516Mixture ν) a →
          a.post (p516Data (p516Mixture ν)).firstInfo ≤ 5 / 2)) := by
  have htwo : p516Decision p516TwoBase (1 / 2) :=
    p516DecisionOfMass p516TwoBase (1 / 2)
      (by norm_num) p516TwoNegativeProbability
  refine ⟨htwo, p516PriceRestriction p516TwoBase p516TwoSupport,
    htwo.2.2.2.2.2.2, ?_⟩
  intro ν hν
  constructor
  · exact p516DecisionOfMass (p516Mixture ν) (1 / 6)
      (by norm_num) (p516NegativeProbability ν)
  · intro hs
    exact p516PriceRestriction (p516Mixture ν)
      (p516MixtureSupport ν hs)

end
#check _root_.verified
#print axioms verified
