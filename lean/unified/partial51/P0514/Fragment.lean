import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: public_data, density_class, cdf, demand_law, initial_state, history,
-- policy_information, target_level, sales, inventory_transition,
-- warehouse_transition, feasibility, feasible_set, adjusted_costs, cost
-- CLAIM: 一店两期，初始店存为 2，仓存为 1，独立均匀需求取自 [1,2]。
-- 参考模型接受一个期望成本为 3/2 的策略。它在第二期一个合法的零概率
-- 历史上发货 -1/2。所有保留原策略值域及其公开历史对应关系的模型均不等价。
-- LINK: 原式 policy_information 明列规则的值域为非负实数向量。
-- 下文保留隐藏的两期规则、第二期历史空间及生成合法历史的库存和销量变量。
-- 只要求规则在真实可生成的历史上与公开计划相同，不限制无效历史上的延拓。
-- 参考模型只在几乎处处要求发货非负。见证历史由区间内部需求 3/2 生成，
-- 属于原公开输入域。比较的是完整公开规则，未将规则按几乎处处相等取商。
-- 联合期望用逐次积分实现，第二个均匀变量与其关于区间中点的反射各占一半。
-- 下文直接验证全部联合分布函数等式及对应的几乎处处条件。
-- 不依赖探测、DBS、对偶或评价环境等附加公式的解释。

open MeasureTheory WholeReference
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1600000

structure P514History where
  past : List (ℝ × ℝ × ℝ)
  stock : ℝ
  remaining : ℝ

abbrev p514Parameter : Parameter :=
  ⟨2, 1, P514History, ℝ × ℝ⟩

def p514Marginal : Measure ℝ :=
  volume.restrict (Set.Icc (1 : ℝ) 2)

instance p514MarginalProbability : IsProbabilityMeasure p514Marginal where
  measure_univ := by
    rw [p514Marginal, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc]
    norm_num

def p514Average (f : ℝ → ℝ) : ℝ :=
  ((∫ y, f y ∂p514Marginal) +
    (∫ y, f (3 - y) ∂p514Marginal)) / 2

def p514Expect (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x, p514Average (fun y => f (x, y)) ∂p514Marginal

def p514AS (P : ℝ × ℝ → Prop) : Prop :=
  ∀ᵐ x ∂p514Marginal, ∀ᵐ y ∂p514Marginal,
    P (x, y) ∧ P (x, 3 - y)

def p514Start : P514History :=
  ⟨[], 2, 1⟩

def p514Advance (h : P514History) (q s : Fin 1 → ℝ) : P514History :=
  ⟨(h.stock, q 0, s 0) :: h.past,
    h.stock + q 0 - s 0, h.remaining - q 0⟩

def p514Demand (z : ℝ × ℝ) (t : Fin 2) (_i : Fin 1) : ℝ :=
  if t.val = 0 then z.1 else z.2

def p514Step (u : P514History → Fin 1 → ℝ)
    (h : P514History) (x : ℝ) : P514History :=
  p514Advance h (u h) (fun i => min (h.stock + u h i) x)

def p514HistoryAt (u : P514History → Fin 1 → ℝ)
    (z : ℝ × ℝ) (n : ℕ) : P514History :=
  let h := p514Step u p514Start z.1
  if n = 0 then p514Start else
    if n = 1 then h else p514Step u h z.2

def p514Input : Input p514Parameter where
  demandLow := 1
  demandHigh := 2
  densityLow := 1
  densityHigh := 1
  density := fun _ _ => 1
  warehouse := 1
  disposal := 0
  holding := fun _ => 1
  penalty := fun _ => 1
  shipping := fun _ => 0
  initial := p514Start
  opening := fun h _ => h.stock
  demand := p514Demand
  history := p514HistoryAt
  advance := p514Advance
  almostSure := fun _ => p514AS
  expect := fun _ => p514Expect

def p514Ship (h : P514History) (_i : Fin 1) : ℝ :=
  if h.stock = 1 / 2 then -(1 / 2 : ℝ) else 0

def p514Plan : Plan p514Parameter :=
  ⟨p514Ship⟩

lemma p514TwoCases (t : Fin 2) : t = 0 ∨ t = 1 := by
  have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  exact h t

lemma p514Singleton :
    (Finset.univ : Finset (Fin 1)) = {0} := by
  decide

lemma p514Support :
    ∀ᵐ x ∂p514Marginal, x ∈ Set.Icc (1 : ℝ) 2 := by
  unfold p514Marginal
  exact ae_restrict_mem measurableSet_Icc

lemma p514Avoid :
    ∀ᵐ x ∂p514Marginal, x ≠ (3 / 2 : ℝ) := by
  unfold p514Marginal
  apply ae_restrict_of_ae
  rw [ae_iff]
  have he : {x : ℝ | ¬ x ≠ (3 / 2 : ℝ)} = {(3 / 2 : ℝ)} := by
    ext x
    simp
  rw [he, measure_singleton]

lemma p514OnGood {P : ℝ × ℝ → Prop}
    (hp : ∀ z : ℝ × ℝ,
      z.1 ∈ Set.Icc (1 : ℝ) 2 ∧
      z.2 ∈ Set.Icc (1 : ℝ) 2 ∧ z.1 ≠ 3 / 2 → P z) :
    p514AS P := by
  unfold p514AS
  filter_upwards [p514Support, p514Avoid] with x hx hne
  filter_upwards [p514Support] with y hy
  have hr : 3 - y ∈ Set.Icc (1 : ℝ) 2 := by
    constructor <;> linarith [hy.1, hy.2]
  exact ⟨hp (x, y) ⟨hx, hy, hne⟩,
    hp (x, 3 - y) ⟨hx, hr, hne⟩⟩

lemma p514ExpectCongr {f g : ℝ × ℝ → ℝ}
    (h : p514AS (fun z => f z = g z)) :
    p514Expect f = p514Expect g := by
  unfold p514AS at h
  unfold p514Expect
  apply integral_congr_ae
  filter_upwards [h] with x hx
  have h₁ : (fun y => f (x, y)) =ᵐ[p514Marginal]
      (fun y => g (x, y)) := by
    filter_upwards [hx] with y hy
    exact hy.1
  have h₂ : (fun y => f (x, 3 - y)) =ᵐ[p514Marginal]
      (fun y => g (x, 3 - y)) := by
    filter_upwards [hx] with y hy
    exact hy.2
  change p514Average (fun y => f (x, y)) =
    p514Average (fun y => g (x, y))
  unfold p514Average
  rw [integral_congr_ae h₁, integral_congr_ae h₂]

lemma p514Const (c : ℝ) :
    (∫ _x : ℝ, c ∂p514Marginal) = c := by
  simp [integral_const]

lemma p514AverageConst (c : ℝ) :
    p514Average (fun _ => c) = c := by
  unfold p514Average
  rw [p514Const]
  linarith

lemma p514IntegrableId :
    Integrable (fun x : ℝ => x) p514Marginal := by
  have hc : Integrable (fun _ : ℝ => (2 : ℝ)) p514Marginal :=
    integrable_const _
  have hm : Measurable (fun x : ℝ => x) := measurable_id
  refine hc.mono' hm.aestronglyMeasurable ?_
  filter_upwards [p514Support] with x hx
  change ‖x‖ ≤ (2 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one hx.1)]
  exact hx.2

lemma p514AverageSub (c : ℝ) :
    p514Average (fun y => y - c) = 3 / 2 - c := by
  have hi := p514IntegrableId
  have hc : Integrable (fun _ : ℝ => c) p514Marginal :=
    integrable_const _
  have h3 : Integrable (fun _ : ℝ => (3 : ℝ)) p514Marginal :=
    integrable_const _
  have hr : Integrable (fun y : ℝ => 3 - y) p514Marginal :=
    h3.sub hi
  unfold p514Average
  rw [integral_sub hi hc, integral_sub hr hc, integral_sub h3 hi]
  simp only [p514Const]
  linarith

def p514Cut (a x : ℝ) : ℝ :=
  if x ≤ a then 1 else 0

lemma p514CutIndicator (a : ℝ) :
    p514Cut a =
      (Set.Iic a).indicator (fun _ : ℝ => (1 : ℝ)) := by
  funext x
  by_cases hx : x ≤ a
  · simp [p514Cut, Set.indicator, hx]
  · simp [p514Cut, Set.indicator, hx]

lemma p514CDF (a : ℝ) :
    (∫ x, p514Cut a x ∂p514Marginal) = storeCDF p514Input 0 a := by
  have hi : Set.Iic a ∩ Set.Icc (1 : ℝ) 2 =
      Set.Icc (1 : ℝ) (min a 2) := by
    ext x
    change (x ≤ a ∧ 1 ≤ x ∧ x ≤ 2) ↔
      (1 ≤ x ∧ x ≤ min a 2)
    constructor
    · intro h
      exact ⟨h.2.1, le_min h.1 h.2.2⟩
    · intro h
      exact ⟨le_trans h.2 (min_le_left _ _), h.1,
        le_trans h.2 (min_le_right _ _)⟩
  change (∫ x in Set.Icc (1 : ℝ) 2, p514Cut a x) =
    ∫ _x in Set.Icc (1 : ℝ) (min a 2), (1 : ℝ)
  rw [p514CutIndicator, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hi]

lemma p514ReflectedCDF (a : ℝ) :
    (∫ x, p514Cut a (3 - x) ∂p514Marginal) =
      storeCDF p514Input 0 a := by
  have he : (fun x : ℝ => p514Cut a (3 - x)) =
      (Set.Ici (3 - a)).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext x
    by_cases hx : 3 - x ≤ a
    · have hm : x ∈ Set.Ici (3 - a) := by
        change 3 - a ≤ x
        linarith
      rw [Set.indicator_of_mem hm, p514Cut, if_pos hx]
    · have hm : x ∉ Set.Ici (3 - a) := by
        change ¬ 3 - a ≤ x
        intro h
        apply hx
        linarith
      rw [Set.indicator_of_not_mem hm, p514Cut, if_neg hx]
  have hi : Set.Ici (3 - a) ∩ Set.Icc (1 : ℝ) 2 =
      Set.Icc (max (3 - a) 1) 2 := by
    ext x
    change (3 - a ≤ x ∧ 1 ≤ x ∧ x ≤ 2) ↔
      (max (3 - a) 1 ≤ x ∧ x ≤ 2)
    constructor
    · intro h
      exact ⟨max_le h.1 h.2.1, h.2.2⟩
    · intro h
      exact ⟨le_trans (le_max_left _ _) h.1,
        le_trans (le_max_right _ _) h.1, h.2⟩
  have hw : 2 - max (3 - a) 1 = min a 2 - 1 := by
    rcases le_total a 2 with ha | ha
    · rw [min_eq_left ha, max_eq_left (by linarith : (1 : ℝ) ≤ 3 - a)]
      linarith
    · rw [min_eq_right ha, max_eq_right (by linarith : 3 - a ≤ (1 : ℝ))]
  change (∫ x in Set.Icc (1 : ℝ) 2, p514Cut a (3 - x)) =
    ∫ _x in Set.Icc (1 : ℝ) (min a 2), (1 : ℝ)
  rw [he, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, hi]
  simp only [integral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, hw]

lemma p514AverageCut (a : ℝ) :
    p514Average (p514Cut a) = storeCDF p514Input 0 a := by
  unfold p514Average
  rw [p514CDF, p514ReflectedCDF]
  linarith

lemma p514ScaledCut (a c : ℝ) :
    (∫ x, p514Cut a x * c ∂p514Marginal) =
      (∫ x, p514Cut a x ∂p514Marginal) * c := by
  have he : (fun x : ℝ => p514Cut a x * c) =
      (Set.Iic a).indicator (fun _ : ℝ => c) := by
    funext x
    by_cases hx : x ≤ a
    · simp [p514Cut, Set.indicator, hx]
    · simp [p514Cut, Set.indicator, hx]
  rw [he, p514CutIndicator, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Iic]
  simp only [integral_const, smul_eq_mul, mul_one]

def p514Box (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1 ≤ a ∧ z.2 ≤ b then 1 else 0

lemma p514BoxIntegral (a b : ℝ) :
    p514Expect (p514Box a b) =
      storeCDF p514Input 0 a * storeCDF p514Input 0 b := by
  unfold p514Expect
  rw [← p514CDF a, ← p514ScaledCut]
  apply integral_congr_ae
  filter_upwards [p514Support] with x _hx
  change p514Average (fun y => p514Box a b (x, y)) =
    p514Cut a x * storeCDF p514Input 0 b
  by_cases hx : x ≤ a
  · have he : (fun y => p514Box a b (x, y)) = p514Cut b := by
      funext y
      simp [p514Box, p514Cut, hx]
    rw [he, p514AverageCut]
    simp [p514Cut, hx]
  · have he : (fun y => p514Box a b (x, y)) =
        (fun _ : ℝ => (0 : ℝ)) := by
      funext y
      simp [p514Box, hx]
    rw [he, p514AverageConst]
    simp [p514Cut, hx]

lemma p514Rectangle (a : Fin 2 → Fin 1 → ℝ) (z : ℝ × ℝ) :
    (∀ t i, p514Demand z t i ≤ a t i) ↔
      z.1 ≤ a 0 0 ∧ z.2 ≤ a 1 0 := by
  constructor
  · intro h
    exact ⟨h 0 0, h 1 0⟩
  · intro h t i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rcases p514TwoCases t with rfl | rfl
    · exact h.1
    · exact h.2

lemma p514ProductCDF (a : Fin 2 → Fin 1 → ℝ) :
    (∏ t : Fin 2, ∏ i : Fin 1, storeCDF p514Input i (a t i)) =
      storeCDF p514Input 0 (a 0 0) * storeCDF p514Input 0 (a 1 0) := by
  rw [Fin.prod_univ_two]
  simp only [p514Singleton, Finset.prod_singleton]

lemma p514Bounded : boundedDemand p514Input := by
  refine ⟨?_, ?_, ?_⟩
  · change withinBounds 1 2 1 1
    norm_num [withinBounds]
  · intro i
    change allowedDensity 1 2 1 1 (fun _ : ℝ => (1 : ℝ))
    refine ⟨?_, fun _ _ => ⟨le_rfl, le_rfl⟩, p514Const 1⟩
    change Integrable (fun _ : ℝ => (1 : ℝ)) p514Marginal
    exact integrable_const _
  · intro u
    constructor
    · change p514AS (fun z => ∀ t : Fin 2, ∀ i : Fin 1,
        1 ≤ p514Demand z t i ∧ p514Demand z t i ≤ 2)
      apply p514OnGood
      intro z hz t i
      rcases p514TwoCases t with rfl | rfl
      · exact hz.1
      · exact hz.2.1
    · intro a
      refine Eq.trans ?_
        ((p514BoxIntegral (a 0 0) (a 1 0)).trans (p514ProductCDF a).symm)
      dsimp only [p514Input, p514Parameter]
      apply congrArg p514Expect
      funext z
      have hr := p514Rectangle a z
      unfold p514Box
      by_cases h : z.1 ≤ a 0 0 ∧ z.2 ≤ a 1 0
      · rw [if_pos (hr.mpr h), if_pos h]
      · rw [if_neg (mt hr.mp h), if_neg h]

lemma p514Accepted :
    (model p514Parameter).accepts p514Input := by
  refine ⟨p514Bounded, ?_, ?_, ?_, ?_⟩
  · change 2 > (0 : ℕ)
    decide
  · change 1 > (0 : ℕ)
    decide
  · change (1 : ℝ) ≥ 0
    norm_num
  · intro i
    change (1 : ℝ) > 0 ∧ (1 : ℝ) > 0 ∧ (0 : ℝ) ≥ 0 ∧ (2 : ℝ) ≥ 0
    norm_num

lemma p514FirstShipment : p514Ship p514Start 0 = 0 := by
  norm_num [p514Ship, p514Start]

lemma p514StockStep (h : P514History) (x : ℝ) :
    (p514Step p514Ship h x).stock =
      max (h.stock + p514Ship h 0 - x) 0 := by
  change h.stock + p514Ship h 0 - min (h.stock + p514Ship h 0) x =
    max (h.stock + p514Ship h 0 - x) 0
  rcases le_total (h.stock + p514Ship h 0) x with hx | hx
  · rw [min_eq_left hx, sub_self, max_eq_right (sub_nonpos.mpr hx)]
  · rw [min_eq_right hx, max_eq_left (sub_nonneg.mpr hx)]

lemma p514SecondStock (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    (p514Step p514Ship p514Start x).stock = 2 - x := by
  rw [p514StockStep, p514FirstShipment, add_zero]
  exact max_eq_left (sub_nonneg.mpr hx.2)

lemma p514SecondShipment (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2)
    (hne : x ≠ 3 / 2) :
    p514Ship (p514Step p514Ship p514Start x) 0 = 0 := by
  change (if (p514Step p514Ship p514Start x).stock = 1 / 2
    then -(1 / 2 : ℝ) else 0) = 0
  rw [p514SecondStock x hx]
  apply if_neg
  intro he
  apply hne
  linarith

-- 将参考模型的单条样本路径约束展开，分别验证两期的历史递推和库存结转。

def p514Path (z : ℝ × ℝ) : Prop :=
  p514HistoryAt p514Ship z 0 = p514Start ∧
  (∑ t : Fin 2, ∑ i : Fin 1,
    p514Ship (p514HistoryAt p514Ship z t.val) i) ≤ (1 : ℝ) ∧
  ∀ t : Fin 2,
    p514HistoryAt p514Ship z (t.val + 1) =
      p514Advance (p514HistoryAt p514Ship z t.val)
        (p514Ship (p514HistoryAt p514Ship z t.val))
        (fun i => min
          ((p514HistoryAt p514Ship z t.val).stock +
            p514Ship (p514HistoryAt p514Ship z t.val) i)
          (p514Demand z t i)) ∧
    ∀ i : Fin 1,
      p514Ship (p514HistoryAt p514Ship z t.val) i ≥ 0 ∧
      (p514HistoryAt p514Ship z (t.val + 1)).stock =
        max ((p514HistoryAt p514Ship z t.val).stock +
          p514Ship (p514HistoryAt p514Ship z t.val) i -
          p514Demand z t i) 0

lemma p514PathGood (z : ℝ × ℝ)
    (hz : z.1 ∈ Set.Icc (1 : ℝ) 2 ∧
      z.2 ∈ Set.Icc (1 : ℝ) 2 ∧ z.1 ≠ 3 / 2) :
    p514Path z := by
  have hq := p514SecondShipment z.1 hz.1 hz.2.2
  unfold p514Path
  refine ⟨rfl, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [p514Singleton, Finset.sum_singleton]
    change p514Ship p514Start 0 +
      p514Ship (p514Step p514Ship p514Start z.1) 0 ≤ 1
    rw [p514FirstShipment, hq]
    norm_num
  · intro t
    rcases p514TwoCases t with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      constructor
      · change 0 ≤ p514Ship p514Start 0
        exact le_of_eq p514FirstShipment.symm
      · exact p514StockStep p514Start z.1
    · refine ⟨rfl, ?_⟩
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      constructor
      · change 0 ≤ p514Ship (p514Step p514Ship p514Start z.1) 0
        exact le_of_eq hq.symm
      · exact p514StockStep (p514Step p514Ship p514Start z.1) z.2

lemma p514Feasible :
    (model p514Parameter).feasible p514Input p514Plan := by
  have hp : p514AS p514Path := p514OnGood p514PathGood
  exact hp

def p514PeriodCost (t : Fin 2) (z : ℝ × ℝ) : ℝ :=
  let h := p514HistoryAt p514Ship z t.val
  let y := h.stock + p514Ship h 0
  let d := p514Demand z t 0
  1 * max (d - y) 0 + 1 * max (y - d) 0

lemma p514CostFirst :
    p514Expect (p514PeriodCost 0) =
      ∫ x, 2 - x ∂p514Marginal := by
  calc
    p514Expect (p514PeriodCost 0) =
        p514Expect (fun z => 2 - z.1) := by
      apply p514ExpectCongr
      apply p514OnGood
      intro z hz
      change 1 * max (z.1 - (2 + p514Ship p514Start 0)) 0 +
        1 * max (2 + p514Ship p514Start 0 - z.1) 0 = 2 - z.1
      rw [p514FirstShipment, add_zero,
        max_eq_right (sub_nonpos.mpr hz.1.2),
        max_eq_left (sub_nonneg.mpr hz.1.2)]
      simp
    _ = ∫ x, 2 - x ∂p514Marginal := by
      unfold p514Expect
      apply integral_congr_ae
      filter_upwards [p514Support] with x _hx
      exact p514AverageConst (2 - x)

lemma p514CostSecond :
    p514Expect (p514PeriodCost 1) =
      ∫ x, (3 / 2 : ℝ) - (2 - x) ∂p514Marginal := by
  calc
    p514Expect (p514PeriodCost 1) =
        p514Expect (fun z => z.2 - (2 - z.1)) := by
      apply p514ExpectCongr
      apply p514OnGood
      intro z hz
      have hq := p514SecondShipment z.1 hz.1 hz.2.2
      have hs := p514SecondStock z.1 hz.1
      have ht : 2 - z.1 ≤ z.2 := by
        linarith [hz.1.1, hz.2.1.1]
      change 1 * max (z.2 -
          ((p514Step p514Ship p514Start z.1).stock +
            p514Ship (p514Step p514Ship p514Start z.1) 0)) 0 +
        1 * max ((p514Step p514Ship p514Start z.1).stock +
          p514Ship (p514Step p514Ship p514Start z.1) 0 - z.2) 0 =
          z.2 - (2 - z.1)
      rw [hq, add_zero, hs,
        max_eq_left (sub_nonneg.mpr ht), max_eq_right (sub_nonpos.mpr ht)]
      simp
    _ = ∫ x, (3 / 2 : ℝ) - (2 - x) ∂p514Marginal := by
      unfold p514Expect
      apply integral_congr_ae
      filter_upwards [p514Support] with x _hx
      exact p514AverageSub (2 - x)

lemma p514Value :
    (model p514Parameter).value p514Input p514Plan = (3 / 2 : ℝ) := by
  have hc : Integrable (fun _ : ℝ => (2 : ℝ)) p514Marginal :=
    integrable_const _
  have hi : Integrable (fun x : ℝ => 2 - x) p514Marginal :=
    hc.sub p514IntegrableId
  have hm : Integrable (fun _ : ℝ => (3 / 2 : ℝ)) p514Marginal :=
    integrable_const _
  change (∑ t : Fin 2, ∑ i : Fin 1,
      (p514Expect (p514PeriodCost t) +
        ((0 : ℝ) - 0) *
        p514Expect (fun z => p514Ship (p514HistoryAt p514Ship z t.val) i))) +
        0 * 1 = (3 / 2 : ℝ)
  simp only [sub_self, zero_mul, add_zero, Fin.sum_univ_two,
    p514Singleton, Finset.sum_singleton]
  rw [p514CostFirst, p514CostSecond, integral_sub hm hi,
    p514Const, add_comm, sub_add_cancel]

-- 原式中第一期的历史空间是单点。第二期的合法历史由第一期的
-- 需求、目标库存、截尾销量、期末店存和仓库余量共同确定。

def p514PossibleSecond (q : ℝ) (h : P514History) : Prop :=
  ∃ d y s inventory remainder : ℝ,
    d ∈ Set.Icc (1 : ℝ) 2 ∧
    0 ≤ q ∧ q ≤ 1 ∧
    y = 2 + q ∧
    s = min y d ∧
    inventory = max (y - d) 0 ∧
    remainder = 1 - q ∧
    h = ⟨[(2, q, s)], inventory, remainder⟩

-- 仅截取 policy_information 的函数值域和规则同一性。
-- 可测性及其余约束只会进一步缩小满足该片段的规则集合。

def p514InformationFragment (p : Plan p514Parameter) : Prop :=
  ∃ (domain : Set P514History)
    (first : Unit → Fin 1 → {r : ℝ // 0 ≤ r})
    (second : ↥domain → Fin 1 → {r : ℝ // 0 ≤ r}),
    p.ship p514Start 0 = (first () 0).val ∧
    (∀ h, p514PossibleSecond (first () 0).val h → h ∈ domain) ∧
    ∀ h : ↥domain, p.ship h.val 0 = (second h 0).val

def p514ExceptionalHistory : P514History :=
  ⟨[(2, 0, 3 / 2)], 1 / 2, 1⟩

lemma p514PossibleExceptional :
    p514PossibleSecond 0 p514ExceptionalHistory := by
  refine ⟨3 / 2, 2, 3 / 2, 1 / 2, 1, ?_⟩
  norm_num [p514ExceptionalHistory, Set.mem_Icc, min_def, max_def]

lemma p514ActualHistory :
    p514Input.history p514Plan.ship (3 / 2, 3 / 2) 1 =
      p514ExceptionalHistory := by
  change p514Step p514Ship p514Start (3 / 2) = p514ExceptionalHistory
  norm_num [p514Step, p514Advance, p514Ship, p514Start,
    p514ExceptionalHistory, min_def]

lemma p514ExceptionalShipment :
    p514Plan.ship p514ExceptionalHistory 0 = -(1 / 2 : ℝ) := by
  norm_num [p514Plan, p514Ship, p514ExceptionalHistory]

lemma p514ForcedNonnegative (p : Plan p514Parameter)
    (hp : p514InformationFragment p)
    (hq : p.ship p514Start 0 = 0) :
    0 ≤ p.ship p514ExceptionalHistory 0 := by
  obtain ⟨domain, first, second, hfirst, hdomain, hsecond⟩ := hp
  have he : (first () 0).val = 0 := hfirst.symm.trans hq
  have hm : p514ExceptionalHistory ∈ domain := by
    apply hdomain
    rw [he]
    exact p514PossibleExceptional
  have hs := hsecond ⟨p514ExceptionalHistory, hm⟩
  change p.ship p514ExceptionalHistory 0 =
    (second ⟨p514ExceptionalHistory, hm⟩ 0).val at hs
  rw [hs]
  exact (second ⟨p514ExceptionalHistory, hm⟩ 0).property

lemma p514NoPolicyLift :
    ¬ p514InformationFragment p514Plan := by
  intro hp
  have hn := p514ForcedNonnegative p514Plan hp p514FirstShipment
  rw [p514ExceptionalShipment] at hn
  norm_num at hn

theorem verified :
    (model p514Parameter).accepts p514Input ∧
    (model p514Parameter).feasible p514Input p514Plan ∧
    (model p514Parameter).value p514Input p514Plan = (3 / 2 : ℝ) ∧
    PlanGraph.Reachable (model p514Parameter) p514Input p514Plan (3 / 2 : ℝ) ∧
    p514Input.history p514Plan.ship (3 / 2, 3 / 2) 1 =
      p514ExceptionalHistory ∧
    p514Plan.ship p514ExceptionalHistory 0 = -(1 / 2 : ℝ) ∧
    (∀ m : ModelJudge.Model (Input p514Parameter)
        (Plan p514Parameter) (Value p514Parameter),
      (∀ x : m.Raw p514Input, m.feasible p514Input x →
        p514InformationFragment (m.observe p514Input x)) →
      (¬ PlanGraph.Reachable m p514Input p514Plan (3 / 2 : ℝ)) ∧
      ¬ PlanGraph.Equivalent (model p514Parameter) m) := by
  have hr : PlanGraph.Reachable (model p514Parameter)
      p514Input p514Plan (3 / 2 : ℝ) :=
    ⟨p514Plan, p514Feasible, rfl, p514Value⟩
  refine ⟨p514Accepted, p514Feasible, p514Value, hr,
    p514ActualHistory, p514ExceptionalShipment, ?_⟩
  intro m hm
  have hn : ¬ PlanGraph.Reachable m p514Input p514Plan (3 / 2 : ℝ) := by
    rintro ⟨x, hx, he, _⟩
    have hp := hm x hx
    rw [he] at hp
    exact p514NoPolicyLift hp
  refine ⟨hn, ?_⟩
  intro hequiv
  exact hn ((hequiv.2 p514Input p514Accepted p514Plan (3 / 2 : ℝ)).mp hr)

end
#check _root_.verified
#print axioms verified
