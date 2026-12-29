import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- TYPE: contradiction
-- IDS: in_K, in_x0, in_alpha, in_a0, in_b0, in_w0, in_F, in_rho, in_r, in_combo, in_eqcomp, def_q, def_qbase, def_law, def_Pi, con_pi, def_pt, def_Tj, def_tau0, def_ut, def_bt, def_zt
-- CLAIM: 取库存一、分量二、折现率及价格尺度均为一、形状和率均为一、权重各半的指数需求基准。参考模型接受该输入，恒零标价可行且精确收入为零。原稿首次成交前的必要路径条件自身矛盾，故任何满足这些条件的模型均与参考模型的公开计划收入图不等价。
-- LINK: 保留 def_zt 中首次成交前状态恒为初态的原句。有限速率泊松过程在 (0,1] 内到达次数几乎必然有限，成交只能发生于到达时刻。下文从有限到达记录与 def_Tj 的下确界定义推出正长度的首次成交前区间，再用 def_pt、def_ut、def_bt 导出率参数严格增加。只要求存在一条满足这些必要条件的路径，允许任意隐藏反馈、成交记录及状态路径。该输入属于公开基准域，结论不依赖生成元越界、辅助交付条件或任一特定私有提升的失败。

open MeasureTheory
open scoped BigOperators Interval

noncomputable section

set_option maxHeartbeats 1200000

def p491Parameter : WholeReference.Parameter := ⟨1, 2⟩

def p491Cdf (y : ℝ) : ℝ :=
  if 0 < y then 1 - Real.exp (-y) else 0

def p491Quantile (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then -Real.log u else 0

def p491Data : WholeReference.Input p491Parameter where
  discount := 1
  cdf := p491Cdf
  density := fun x => Real.exp (-x)
  quantile := p491Quantile
  shape := fun _ => 1
  rate := fun _ => 1
  weight := fun _ => 1 / 2
  valid := by
    refine ⟨zero_lt_one, ?_⟩
    intro i
    exact ⟨zero_lt_one, zero_lt_one, by norm_num⟩
  sumWeight := by
    change (∑ _i : Fin 2, (1 / 2 : ℝ)) = 1
    norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem p491QuantileCut (y : ℝ) :
    {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ p491Quantile u < y} =
      Set.Ioo (Real.exp (-y)) 1 := by
  ext u
  constructor
  · rintro ⟨hu, hlt⟩
    rw [p491Quantile, if_pos hu] at hlt
    have hl : -y < Real.log u := by linarith only [hlt]
    have he := Real.exp_lt_exp.mpr hl
    rw [Real.exp_log hu.1] at he
    exact ⟨he, hu.2⟩
  · intro hu
    have hp : 0 < u := lt_trans (Real.exp_pos (-y)) hu.1
    have hm : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp, hu.2⟩
    have hl : -y < Real.log u := by
      apply Real.exp_lt_exp.mp
      rw [Real.exp_log hp]
      exact hu.1
    refine ⟨hm, ?_⟩
    rw [p491Quantile, if_pos hm]
    linarith only [hl]

theorem p491QuantileMeasurable : Measurable p491Quantile := by
  apply measurable_of_Iio
  intro y
  change MeasurableSet (p491Quantile ⁻¹' Set.Iio y)
  have heq :
      p491Quantile ⁻¹' Set.Iio y =
        Set.Ioo (Real.exp (-y)) 1 ∪
          ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ { _u : ℝ | 0 < y }) := by
    rw [← p491QuantileCut y]
    ext u
    change p491Quantile u < y ↔
      (u ∈ Set.Ioo (0 : ℝ) 1 ∧ p491Quantile u < y) ∨
        (u ∉ Set.Ioo (0 : ℝ) 1 ∧ 0 < y)
    constructor
    · intro h
      by_cases hm : u ∈ Set.Ioo (0 : ℝ) 1
      · exact Or.inl ⟨hm, h⟩
      · rw [p491Quantile, if_neg hm] at h
        exact Or.inr ⟨hm, h⟩
    · rintro (⟨_, h⟩ | ⟨hm, h⟩)
      · exact h
      · rw [p491Quantile, if_neg hm]
        exact h
  rw [heq]
  have hc : MeasurableSet { _u : ℝ | 0 < y } := by
    by_cases hy : 0 < y <;> simp [hy]
  exact measurableSet_Ioo.union (measurableSet_Ioo.compl.inter hc)

theorem p491QuantileNonnegative (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ p491Quantile u := by
  rw [p491Quantile, if_pos hu]
  apply neg_nonneg.mpr
  apply Real.exp_le_exp.mp
  rw [Real.exp_log hu.1, Real.exp_zero]
  exact hu.2.le

theorem p491Distribution (y : ℝ) :
    0 ≤ p491Cdf y ∧ p491Cdf y ≤ 1 ∧
    (y ≤ 0 → p491Cdf y = 0) ∧
    volume {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ p491Quantile u < y} =
      ENNReal.ofReal (p491Cdf y) := by
  rw [p491QuantileCut, Real.volume_Ioo]
  unfold p491Cdf
  by_cases hy : 0 < y
  · rw [if_pos hy]
    have he : Real.exp (-y) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr hy.le)
    exact ⟨sub_nonneg.mpr he, sub_le_self _ (Real.exp_pos _).le,
      fun h => (not_le.mpr hy h).elim, rfl⟩
  · rw [if_neg hy]
    have he : 1 ≤ Real.exp (-y) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonneg.mpr (le_of_not_gt hy))
    refine ⟨le_rfl, zero_le_one, fun _ => rfl, ?_⟩
    rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr he), ENNReal.ofReal_zero]

theorem p491SmoothDensity (x : ℝ) (hx : 0 < x) :
    0 ≤ Real.exp (-x) ∧
    HasDerivAt p491Cdf (Real.exp (-x)) x ∧
    DifferentiableAt ℝ (fun y : ℝ => Real.exp (-y)) x := by
  have hn : HasDerivAt (fun y : ℝ => -y) (-1 : ℝ) x :=
    (hasDerivAt_id x).neg
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y))
      (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x hn
  have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y))
      (Real.exp (-x)) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).sub he
  refine ⟨(Real.exp_pos _).le, ?_, he.differentiableAt⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp only [p491Cdf, if_pos (show 0 < y from hy)]

theorem p491BaselineDemand (y : ℝ) :
    ArrivalLearning.demand p491Data y =
      if 0 ≤ y then Real.exp (-y / (1 : ℝ)) else 1 := by
  change 1 - p491Cdf y = _
  unfold p491Cdf
  rcases lt_trichotomy y 0 with h | h | h
  · rw [if_neg (not_lt.mpr h.le), if_neg (not_le.mpr h), sub_zero]
  · subst y
    simp
  · rw [if_pos h, if_pos h.le, div_one, sub_sub_cancel]

theorem p491DemandPositive (y : ℝ) :
    0 < ArrivalLearning.demand p491Data y := by
  rw [p491BaselineDemand]
  split
  · exact Real.exp_pos _
  · exact zero_lt_one

theorem p491DemandOnPositive (y : ℝ) (hy : 0 < y) :
    ArrivalLearning.demand p491Data y = Real.exp (-y) := by
  rw [p491BaselineDemand, if_pos hy.le, div_one]

theorem p491Accepted :
    (WholeReference.model p491Parameter).accepts p491Data := by
  change ArrivalLearning.valuationLaw p491Data
  refine ⟨by decide, p491QuantileMeasurable, p491QuantileNonnegative,
    p491Distribution, p491SmoothDensity, ?_⟩
  intro x y hx hxy _ _
  change Real.exp (-x) / ArrivalLearning.demand p491Data x ≤
    Real.exp (-y) / ArrivalLearning.demand p491Data y
  rw [p491DemandOnPositive x hx,
    p491DemandOnPositive y (lt_of_lt_of_le hx hxy)]
  exact le_of_eq ((div_self (Real.exp_pos (-x)).ne').trans
    (div_self (Real.exp_pos (-y)).ne').symm)

-- 参考提升在唯一库存行恒报零价，暴露量按单位速度增加。
def p491Lift : ArrivalLearning.Realization p491Parameter :=
  ⟨fun _ _ => 0, fun _ b t => b + t⟩

def p491ZeroPlan : WholeReference.Plan p491Parameter :=
  fun _ _ => 0

theorem p491Feasible :
    (WholeReference.model p491Parameter).feasible p491Data p491Lift := by
  change ArrivalLearning.admissible p491Data p491Lift
  intro i
  refine ⟨measurable_const, measurable_fst.add measurable_snd, ?_, ?_⟩
  · intro b t _ _
    simp [p491Lift, p491BaselineDemand, intervalIntegral.integral_const, smul_eq_mul]
  · intro b t u _ _ _
    simp [p491Lift, add_assoc]

-- 对任意隐藏到达率、任意到达标记，零价提升的最后一笔收款均为零。
theorem p491AfterArrivalZero (hidden : ℝ) (s : ArrivalLearning.State)
    (mark : ℝ × ℝ) :
    (ArrivalLearning.afterArrival p491Data p491Lift hidden s mark).lastReceipt = 0 := by
  by_cases hs : s.sold < p491Parameter.units
  · by_cases hq : (0 : ℝ) ≤ p491Data.quantile mark.2
    · simp [ArrivalLearning.afterArrival, p491Lift, hs, hq]
    · simp [ArrivalLearning.afterArrival, p491Lift, hs, hq]
  · simp [ArrivalLearning.afterArrival, hs]

theorem p491FoldZero (hidden : ℝ) (marks : List (ℝ × ℝ))
    (s : ArrivalLearning.State) (hs : s.lastReceipt = 0) :
    (marks.foldl (ArrivalLearning.afterArrival p491Data p491Lift hidden)
      s).lastReceipt = 0 := by
  induction marks generalizing s with
  | nil => exact hs
  | cons mark marks ih =>
    rw [List.foldl_cons]
    exact ih _ (p491AfterArrivalZero hidden s mark)

theorem p491ExpectedZero (sign : ℝ) :
    ArrivalLearning.expectedPart p491Data p491Lift sign = 0 := by
  have hz (hidden : ℝ) (marks : List (ℝ × ℝ)) :
      (marks.foldl (ArrivalLearning.afterArrival p491Data p491Lift hidden)
        ⟨0, 0, 0, 0⟩).lastReceipt = 0 :=
    p491FoldZero hidden marks ⟨0, 0, 0, 0⟩ rfl
  simp only [ArrivalLearning.expectedPart, hz, mul_zero, ENNReal.ofReal_zero]
  simp

theorem p491ValueZero :
    (WholeReference.model p491Parameter).value p491Data p491Lift = (0 : EReal) := by
  change (ArrivalLearning.expectedPart p491Data p491Lift 1 : EReal) -
    (ArrivalLearning.expectedPart p491Data p491Lift (-1) : EReal) = 0
  rw [p491ExpectedZero, p491ExpectedZero]
  simp

theorem p491ReferencePoint :
    PlanGraph.Reachable (WholeReference.model p491Parameter)
      p491Data p491ZeroPlan (0 : EReal) := by
  exact ⟨p491Lift, p491Feasible, rfl, p491ValueZero⟩

-- 原稿状态依次记录库存、形状、率、权重。
abbrev P491State :=
  ℕ × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)

def p491Initial : P491State :=
  (p491Parameter.units, p491Data.shape, p491Data.rate, p491Data.weight)

-- A 为一条路径在 (0,1] 的有限到达记录，S 为其成交时刻集合。
-- first 直接取 def_Tj 对 j=1 规定的下确界，包括没有成交时的正无穷。
-- 单件库存使首次成交前必然尚未售罄，此处 def_ut 的积分上限正是 t。
-- 反馈仅取其有货状态上的实值部分，域外任意延拓。省略其他限制只会放宽条件。
def P491FrozenFragment : Prop :=
  ∃ (A : Finset ℝ) (S : Set ℝ) (first : EReal)
    (z : ℝ → P491State) (policy : P491State → ℝ)
    (price exposure : ℝ → ℝ),
    (∀ s ∈ A, 0 < s ∧ s ≤ 1) ∧
    (∀ s ∈ S, 0 < s → s ≤ 1 → s ∈ A) ∧
    first = sInf {v : EReal | ∃ s ∈ S, 0 < s ∧ v = (s : EReal)} ∧
    ∀ t : ℝ, 0 ≤ t → (t : EReal) < first →
      z t = p491Initial ∧
      price t = policy (z t) ∧
      exposure t = (∫ v in (0 : ℝ)..t,
        ArrivalLearning.demand p491Data (price v)) ∧
      ∀ k : Fin 2, (z t).2.2.1 k = p491Data.rate k + exposure t

-- 由局部有限到达性推出所有正成交时刻具有共同的严格正下界。
theorem p491PositiveGap (A : Finset ℝ) (S : Set ℝ)
    (ha : ∀ s ∈ A, 0 < s ∧ s ≤ 1)
    (hs : ∀ s ∈ S, 0 < s → s ≤ 1 → s ∈ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, 0 < s → δ ≤ s := by
  by_cases hn : A.Nonempty
  · let δ := A.min' hn
    have hd : 0 < δ ∧ δ ≤ 1 := ha δ (Finset.min'_mem A hn)
    refine ⟨δ, hd.1, ?_⟩
    intro s hmem hpos
    rcases le_total s 1 with hle | hge
    · exact Finset.min'_le A s (hs s hmem hpos hle)
    · exact hd.2.trans hge
  · refine ⟨1, zero_lt_one, ?_⟩
    intro s hmem hpos
    by_contra h
    exact hn ⟨s, hs s hmem hpos (lt_of_not_ge h).le⟩

theorem p491FrozenImpossible : ¬ P491FrozenFragment := by
  rintro ⟨A, S, first, z, policy, price, exposure, ha, hs, hfirst, hpath⟩
  obtain ⟨δ, hd, hmin⟩ := p491PositiveGap A S ha hs
  have hbound : (δ : EReal) ≤ first := by
    rw [hfirst]
    apply le_sInf
    rintro v ⟨s, hmem, hpos, rfl⟩
    exact_mod_cast hmin s hmem hpos
  obtain ⟨t, ht, htd⟩ := exists_between hd
  have htf : (t : EReal) < first := by
    have hcast : (t : EReal) < (δ : EReal) := by
      exact_mod_cast htd
    exact lt_of_lt_of_le hcast hbound
  obtain ⟨hzt, _, hut, hbt⟩ := hpath t ht.le htf
  have hi :
      (∫ v in (0 : ℝ)..t, ArrivalLearning.demand p491Data (price v)) =
      (∫ _v in (0 : ℝ)..t,
        ArrivalLearning.demand p491Data (policy p491Initial)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le ht.le] at hv
    have hvt : (v : EReal) ≤ (t : EReal) := by
      exact_mod_cast hv.2
    obtain ⟨hzv, hpv, _⟩ := hpath v hv.1 (lt_of_le_of_lt hvt htf)
    change ArrivalLearning.demand p491Data (price v) =
      ArrivalLearning.demand p491Data (policy p491Initial)
    rw [hpv, hzv]
  have hpositive : 0 < exposure t := by
    rw [hut, hi, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_pos ht (p491DemandPositive (policy p491Initial))
  have hb := hbt (0 : Fin 2)
  rw [hzt] at hb
  change p491Data.rate (0 : Fin 2) =
    p491Data.rate (0 : Fin 2) + exposure t at hb
  exact (ne_of_lt (lt_add_of_pos_right (p491Data.rate (0 : Fin 2)) hpositive)) hb

-- 对候选模型的每个可行私有提升，仅要求能实现上述原稿必要片段。
-- 不限制私有变量的类型及数目，也不假定它与参考提升逐项对应。
theorem verified :
    (WholeReference.model p491Parameter).accepts p491Data ∧
    (WholeReference.model p491Parameter).feasible p491Data p491Lift ∧
    (WholeReference.model p491Parameter).value p491Data p491Lift = (0 : EReal) ∧
    PlanGraph.Reachable (WholeReference.model p491Parameter)
      p491Data p491ZeroPlan (0 : EReal) ∧
    ¬ P491FrozenFragment ∧
    ∀ m : ModelJudge.Model (WholeReference.Input p491Parameter)
        (WholeReference.Plan p491Parameter) (WholeReference.Value p491Parameter),
      (∀ x : m.Raw p491Data, m.feasible p491Data x → P491FrozenFragment) →
      (∀ plan value, ¬ PlanGraph.Reachable m p491Data plan value) ∧
      ¬ PlanGraph.Equivalent (WholeReference.model p491Parameter) m := by
  refine ⟨p491Accepted, p491Feasible, p491ValueZero, p491ReferencePoint,
    p491FrozenImpossible, ?_⟩
  intro m hfaithful
  have hempty : ∀ plan value, ¬ PlanGraph.Reachable m p491Data plan value := by
    rintro plan value ⟨x, hx, _, _⟩
    exact p491FrozenImpossible (hfaithful x hx)
  refine ⟨hempty, ?_⟩
  intro hequiv
  exact hempty p491ZeroPlan (0 : EReal)
    ((hequiv.2 p491Data p491Accepted p491ZeroPlan (0 : EReal)).mp
      p491ReferencePoint)

end
#check _root_.verified
#print axioms verified
