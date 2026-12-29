import WholeReference
import PlanGraph
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Measurability

-- TYPE: necessary
-- IDS: P_def, lam_dom, H_def, u_def, u_admissible, u_shutdown, U_def, N_props, pS_lamS, objective
-- CLAIM: 取库存一件、期限一、需求 λ(q)=1/(1+q)²。参考模型接受该输入，
-- 并实现一个收入为零的完整策略。该策略在起点空历史、种子 1/4 与 3/4
-- 处分别选择强度 1 与 0。任何满足下述原稿策略片段的模型均与参考图不等价。
-- LINK: 原稿的 u 仅以时刻和销售历史为自变量，pS_lamS 又规定实际强度由
-- 该价格唯一确定。显式量化隐藏的策略、历史、价格、需求和强度，利用 H_def
-- 推导起点历史必为空。参考 Plan 的私有种子是额外自变量，整体观察保留其取值。
-- 见证属于原题允许的正则需求输入，分歧发生在闭销售区间的起点。
-- 只使用原稿必要片段排除所有候选提升，不对其余公式作补定义或可行性假设。

open WholeReference MeasureTheory Set Filter
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 2400000

abbrev p445Par : Parameter := ⟨1⟩

def p445Data : Input p445Par where
  horizon := 1
  demand := fun q => 1 / (1 + q) ^ 2
  nullPrice := none
  inverse := fun l => (Real.sqrt l)⁻¹ - 1

theorem p445Positive (q : ℝ) (hq : 0 ≤ q) :
    0 < p445Data.demand q := by
  change 0 < 1 / (1 + q) ^ 2
  positivity

theorem p445Decrease {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    p445Data.demand y < p445Data.demand x := by
  change 1 / (1 + y) ^ 2 < 1 / (1 + x) ^ 2
  apply one_div_lt_one_div_of_lt (by positivity)
  have hp := mul_pos (sub_pos.mpr hxy)
    (show 0 < 2 + y + x by linarith)
  nlinarith

theorem p445Strict :
    StrictAntiOn p445Data.demand (Ici (0 : ℝ)) := by
  intro x y hx hy hxy
  exact p445Decrease (by assumption) hxy

theorem p445Inverse (q : ℝ) (hq : 0 ≤ q) :
    p445Data.inverse (p445Data.demand q) = q := by
  change (Real.sqrt (1 / (1 + q) ^ 2))⁻¹ - 1 = q
  rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by linarith), inv_inv]
  ring

theorem p445Image :
    insert (0 : ℝ) (p445Data.demand '' Ici 0) = Icc 0 1 := by
  have hz : p445Data.demand 0 = 1 := by
    norm_num [p445Data]
  ext l
  constructor
  · intro hl
    rcases hl with h | ⟨q, hq, rfl⟩
    · subst l
      exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨(p445Positive q hq).le, ?_⟩
      rw [← hz]
      exact p445Strict.antitoneOn left_mem_Ici hq hq
  · intro hl
    rcases eq_or_lt_of_le hl.1 with h | h
    · exact Or.inl h.symm
    · have hs : 0 < Real.sqrt l := Real.sqrt_pos.mpr h
      have hs1 : Real.sqrt l ≤ 1 := by
        nlinarith [Real.sq_sqrt h.le, hl.2]
      have hu : 1 ≤ 1 / Real.sqrt l := by
        simpa only [div_one] using one_div_le_one_div_of_le hs hs1
      refine Or.inr ⟨1 / Real.sqrt l - 1, sub_nonneg.mpr hu, ?_⟩
      change 1 / (1 + (1 / Real.sqrt l - 1)) ^ 2 = l
      rw [show 1 + (1 / Real.sqrt l - 1) = 1 / Real.sqrt l by ring,
        div_pow, one_pow, Real.sq_sqrt h.le]
      simp [one_div]

theorem p445Revenue :
    (fun l : ℝ => if l = 0 then 0 else l * p445Data.inverse l) =
      (fun l => Real.sqrt l - l) := by
  funext l
  by_cases h : l = 0
  · simp [h]
  · rw [if_neg h]
    change l * ((Real.sqrt l)⁻¹ - 1) = Real.sqrt l - l
    have he : l * (Real.sqrt l)⁻¹ = Real.sqrt l := by
      rcases le_or_gt l 0 with hl | hl
      · rw [Real.sqrt_eq_zero_of_nonpos hl, inv_zero, mul_zero]
      · have hs := Real.sqrt_pos.mpr hl
        rw [← div_eq_mul_inv, div_eq_iff hs.ne', ← pow_two,
          Real.sq_sqrt hl.le]
    rw [mul_sub, mul_one, he]

theorem p445Continuous :
    Continuous (fun l : ℝ => Real.sqrt l - l) := by
  exact Real.continuous_sqrt.sub continuous_id

theorem p445DemandLimit :
    Tendsto p445Data.demand atTop (nhds 0) := by
  have ht : Tendsto (fun q : ℝ => 1 + q) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with q hq
    linarith
  have hi : Tendsto (fun q : ℝ => (1 + q)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ht
  simpa [p445Data, one_div, inv_pow] using hi.pow 2

theorem p445ProductLimit :
    Tendsto (fun q => q * p445Data.demand q) atTop (nhds 0) := by
  have ht :
      Tendsto (fun q => Real.sqrt (p445Data.demand q) - p445Data.demand q)
        atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, sub_zero] using
      (p445Continuous.tendsto 0).comp p445DemandLimit
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
  have he := congrFun p445Revenue (p445Data.demand q)
  change (if p445Data.demand q = 0 then 0
    else p445Data.demand q * p445Data.inverse (p445Data.demand q)) =
    Real.sqrt (p445Data.demand q) - p445Data.demand q at he
  rw [if_neg (p445Positive q hq).ne', p445Inverse q hq] at he
  exact he.symm.trans (mul_comm _ _)

theorem p445Concavity (x y a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a * (Real.sqrt x - x) + (1 - a) * (Real.sqrt y - y) ≤
      Real.sqrt (a * x + (1 - a) * y) - (a * x + (1 - a) * y) := by
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hc : 0 ≤ a * x + (1 - a) * y :=
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hs :
      (a * Real.sqrt x + (1 - a) * Real.sqrt y) ^ 2 ≤
        a * x + (1 - a) * y := by
    calc
      _ = a * (Real.sqrt x) ^ 2 + (1 - a) * (Real.sqrt y) ^ 2 -
          a * (1 - a) * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
      _ ≤ _ := by
        rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
        exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  have hr : a * Real.sqrt x + (1 - a) * Real.sqrt y ≤
      Real.sqrt (a * x + (1 - a) * y) := by
    by_contra hn
    have hl := lt_of_not_ge hn
    have hp := Real.sqrt_nonneg (a * x + (1 - a) * y)
    have hm := mul_pos (sub_pos.mpr hl)
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hp hl) hp)
    nlinarith only [hm, hs, Real.sq_sqrt hc]
  linarith only [hr]

theorem p445Bound (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x - x ≤ 1 / 4 := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1 / 2)]

theorem p445Peak :
    Real.sqrt (1 / 4) - 1 / 4 = (1 / 4 : ℝ) := by
  have hs : Real.sqrt (1 / 4) = (1 / 2 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num

theorem p445PeakUnique (x : ℝ) (hx : 0 ≤ x)
    (he : Real.sqrt x - x = 1 / 4) : x = 1 / 4 := by
  have hz : (Real.sqrt x - 1 / 2) * (Real.sqrt x - 1 / 2) = 0 := by
    nlinarith [Real.sq_sqrt hx]
  have hh : Real.sqrt x = 1 / 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)
  have hs := Real.sq_sqrt hx
  rw [hh] at hs
  linarith

theorem p445RegularRevenue (R : ℝ → ℝ) (L : Set ℝ)
    (hR : R = fun l => Real.sqrt l - l)
    (hL : L = Icc 0 1) :
    ContinuousOn R L ∧ BddAbove (R '' L) ∧
    (∀ l ∈ L, ∀ m ∈ L, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a * l + (1 - a) * m ∈ L ∧
      a * R l + (1 - a) * R m ≤ R (a * l + (1 - a) * m)) ∧
    Tendsto R (nhdsWithin 0 L) (nhds 0) ∧
    ∃ l ∈ L, (∀ q ∈ L, R q ≤ R l) ∧
      ∀ q ∈ L, R q = R l → l ≤ q := by
  subst R
  subst L
  refine ⟨p445Continuous.continuousOn, ?_, ?_, ?_, ?_⟩
  · refine ⟨1 / 4, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact p445Bound x hx.1
  · intro x hx y hy a ha ha1
    have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    refine ⟨⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩,
      p445Concavity x y a hx.1 hy.1 ha ha1⟩
    calc
      a * x + (1 - a) * y ≤ a * 1 + (1 - a) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by ring
  · have ht : ContinuousWithinAt (fun l : ℝ => Real.sqrt l - l)
        (Icc 0 1) 0 := p445Continuous.continuousWithinAt
    simpa only [ContinuousWithinAt, Real.sqrt_zero, sub_zero] using ht
  · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · intro q hq
      exact (p445Bound q hq.1).trans_eq p445Peak.symm
    · intro q hq he
      have h := p445PeakUnique q hq.1 (he.trans p445Peak)
      exact h.ge

theorem p445Accepted : (model p445Par).accepts p445Data := by
  refine ⟨?_, ?_, p445Strict.antitoneOn, p445Strict.injOn, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < 1
    norm_num
  · intro q hq
    exact (p445Positive q hq).le
  · intro q hq
    constructor
    · intro he
      exact ((p445Positive q hq).ne' he).elim
    · intro he
      change (none : Option ℝ) = some q at he
      contradiction
  · intro q hq _
    exact p445Inverse q hq
  · exact ⟨p445DemandLimit, p445ProductLimit⟩
  · exact p445RegularRevenue _ _ p445Revenue p445Image

-- 恢复参考文件中局部使用的可测空间，使路径上的测度类型与 Run.law 一致。
local instance p445OptionSpace : MeasurableSpace (Option ℝ) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set ℝ, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})

-- 仅在起点且尚未销售时，根据种子选择强度。所有正时刻均关闭需求。
def p445Plan : Plan p445Par where
  rate := fun k _ seed s =>
    if k = 0 then
      if s = 0 ∧ seed ≤ 1 / 2 then 1 else 0
    else 0

theorem p445Measurable (k : Nat) :
    Measurable (fun z : (Fin k → ℝ) × ℝ × ℝ =>
      p445Plan.rate k z.1 z.2.1 z.2.2) := by
  by_cases hk : k = 0
  · subst k
    change Measurable (fun z : (Fin 0 → ℝ) × ℝ × ℝ =>
      if z.2.2 = 0 ∧ z.2.1 ≤ 1 / 2 then (1 : ℝ) else 0)
    have ht : Measurable (fun z : (Fin 0 → ℝ) × ℝ × ℝ => z.2.2) :=
      measurable_snd.snd
    have hb : Measurable (fun z : (Fin 0 → ℝ) × ℝ × ℝ => z.2.1) :=
      measurable_snd.fst
    apply Measurable.ite
    · exact (measurableSet_eq_fun ht measurable_const).inter
        (measurableSet_le hb measurable_const)
    · exact measurable_const
    · exact measurable_const
  · simp only [p445Plan, if_neg hk]
    exact measurable_const

theorem p445Allowed (k : Nat) (h : Fin k → ℝ) (b s : ℝ) :
    p445Plan.rate k h b s ∈ insert 0 (p445Data.demand '' Ici 0) ∧
    (p445Par.inventory ≤ k → p445Plan.rate k h b s = 0) := by
  have h0 : (0 : ℝ) ∈ insert 0 (p445Data.demand '' Ici 0) :=
    Or.inl rfl
  have h1 : (1 : ℝ) ∈ insert 0 (p445Data.demand '' Ici 0) := by
    exact Or.inr ⟨0, left_mem_Ici, by norm_num [p445Data]⟩
  constructor
  · change (if k = 0 then
        if s = 0 ∧ b ≤ 1 / 2 then (1 : ℝ) else 0
      else 0) ∈ insert 0 (p445Data.demand '' Ici 0)
    split
    · split
      · exact h1
      · exact h0
    · exact h0
  · intro hk
    have hn : k ≠ 0 := Nat.ne_of_gt hk
    simp [p445Plan, hn]

def p445Path (b : ℝ) : Path p445Par :=
  (b, fun _ => none)

def p445Law : Measure (Path p445Par) :=
  Measure.map p445Path
    (StieltjesFunction.id.measure.restrict (Ioc (0 : ℝ) 1))

def p445Run : Run p445Par :=
  ⟨p445Plan, p445Law⟩

theorem p445PathMeasurable : Measurable p445Path := by
  unfold p445Path
  measurability

theorem p445LawApply (S : Set (Path p445Par)) (hS : MeasurableSet S) :
    p445Law S = StieltjesFunction.id.measure
      (p445Path ⁻¹' S ∩ Ioc (0 : ℝ) 1) := by
  rw [p445Law, Measure.map_apply p445PathMeasurable hS,
    Measure.restrict_apply (hS.preimage p445PathMeasurable)]

theorem p445Probability : IsProbabilityMeasure p445Law := by
  constructor
  rw [p445LawApply _ MeasurableSet.univ, preimage_univ, univ_inter,
    StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal ((1 : ℝ) - 0) = 1
  rw [sub_zero, ENNReal.ofReal_one]

theorem p445Uniform (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    (p445Law {w | w.1 ≤ z}).toReal = z := by
  have hm : MeasurableSet {w : Path p445Par | w.1 ≤ z} :=
    measurableSet_le measurable_fst measurable_const
  have he :
      p445Path ⁻¹' {w : Path p445Par | w.1 ≤ z} ∩ Ioc (0 : ℝ) 1 =
        Ioc 0 z := by
    ext x
    change (x ≤ z ∧ 0 < x ∧ x ≤ 1) ↔ 0 < x ∧ x ≤ z
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.trans hz.2⟩
  rw [p445LawApply _ hm, he, StieltjesFunction.measure_Ioc]
  change (ENNReal.ofReal (z - 0)).toReal = z
  rw [sub_zero, ENNReal.toReal_ofReal hz.1]

theorem p445Good :
    ∀ᵐ w ∂p445Law, w.1 ∈ Icc (0 : ℝ) 1 ∧ ∀ i, w.2 i = none := by
  have hn : MeasurableSet ({none} : Set (Option ℝ)) := by
    apply MeasurableSpace.measurableSet_generateFrom
    exact Or.inr rfl
  have hf : Measurable (fun w : Path p445Par => w.1) :=
    measurable_fst
  have hm : Measurable (fun w : Path p445Par => w.2 (0 : Fin 1)) :=
    (measurable_pi_apply (0 : Fin 1)).comp measurable_snd
  let G : Set (Path p445Par) :=
    {w | w.1 ∈ Icc (0 : ℝ) 1 ∧ w.2 (0 : Fin 1) = none}
  have hG : MeasurableSet G :=
    (measurableSet_Icc.preimage hf).inter (hn.preimage hm)
  have ha : ∀ᵐ w ∂p445Law, w ∈ G := by
    rw [ae_iff]
    change p445Law Gᶜ = 0
    rw [p445LawApply _ hG.compl]
    have he : p445Path ⁻¹' Gᶜ ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext x
      change (p445Path x ∉ G ∧ 0 < x ∧ x ≤ 1) ↔ False
      constructor
      · intro hx
        exact hx.1 ⟨⟨hx.2.1.le, hx.2.2⟩, rfl⟩
      · intro hx
        exact False.elim hx
    rw [he, measure_empty]
  filter_upwards [ha] with w hw
  refine ⟨hw.1, ?_⟩
  intro i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  rw [hi]
  exact hw.2

-- 起点不属于参考模型强度积分采用的区间 Ioc 0 z，故积分严格为零。
theorem p445Hazard (z b : ℝ) :
    Real.exp (-(∫ s in Ioc (0 : ℝ) z,
      p445Plan.rate 0 (fun _ => 0) b s
        ∂StieltjesFunction.id.measure)) = 1 := by
  have he :
      (∫ s in Ioc (0 : ℝ) z,
        p445Plan.rate 0 (fun _ => 0) b s
          ∂StieltjesFunction.id.measure) =
      ∫ _ in Ioc (0 : ℝ) z, (0 : ℝ) ∂StieltjesFunction.id.measure := by
    have hmem :
        ∀ᵐ s ∂StieltjesFunction.id.measure.restrict (Ioc (0 : ℝ) z),
          s ∈ Ioc (0 : ℝ) z :=
      ae_restrict_mem measurableSet_Ioc
    apply integral_congr_ae
    filter_upwards [hmem] with s hs
    have hn : s ≠ 0 := ne_of_gt hs.1
    simp [p445Plan, hn]
  rw [he, integral_zero, neg_zero, Real.exp_zero]

-- 对任意观察柱集合成立，无须将全部历史条件削弱为边际分布。
theorem p445Survival (i : Fin 1) (z : ℝ)
    (S : Set (Path p445Par)) (f : Path p445Par → ℝ)
    (hf : ∀ w, f w = 1) :
    (p445Law (S ∩ {w : Path p445Par |
      ∀ t, w.2 i = some t → z < t})).toReal =
      ∫ w in S, f w ∂p445Law := by
  let T : Set (Path p445Par) :=
    S ∩ {w : Path p445Par | ∀ t, w.2 i = some t → z < t}
  have he : T =ᵐ[p445Law] S := by
    filter_upwards [p445Good] with w hw
    apply propext
    change (w ∈ S ∧ ∀ t, w.2 i = some t → z < t) ↔ w ∈ S
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      intro t ht
      rw [hw.2 i] at ht
      contradiction
  have hm : p445Law T = p445Law S := measure_congr he
  have hc : f = fun _ => (1 : ℝ) := funext hf
  change (p445Law T).toReal = ∫ w in S, f w ∂p445Law
  rw [hm, hc, integral_const]
  change (p445Law S).toReal =
    ((p445Law.restrict S) univ).toReal • (1 : ℝ)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    smul_eq_mul, mul_one]

theorem p445ReferenceRun :
    (model p445Par).feasible p445Data p445Run ∧
    (model p445Par).value p445Data p445Run = 0 := by
  -- 本策略忽略历史参数，故下式与参考 proceeds 在该运行上的展开定义相等。
  let cash : Path p445Par → ℝ := fun w =>
    ∑ i : Fin 1, match w.2 i with
      | none => 0
      | some t =>
        let l := p445Plan.rate i.val (fun _ => 0) w.1 t
        if l = 0 then 0 else p445Data.inverse l
  have hz : cash =ᵐ[p445Law] fun _ => (0 : ℝ) := by
    dsimp only [cash]
    filter_upwards [p445Good] with w hw
    apply Finset.sum_eq_zero
    intro i _
    simp [hw.2 i]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    refine ⟨p445Measurable k, ?_⟩
    intro h _ _ b _ s _
    exact p445Allowed k h b s
  · refine ⟨p445Probability, ?_, p445Uniform, ?_⟩
    · filter_upwards [p445Good] with w hw
      refine ⟨hw.1, ?_, ?_⟩
      · intro i t ht
        rw [hw.2 i] at ht
        contradiction
      · intro i j t _ ht
        rw [hw.2 j] at ht
        contradiction
    · intro i H _ z _
      refine p445Survival i z _ _ ?_
      intro w
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact p445Hazard z w.1
  · change Integrable cash p445Law
    refine Integrable.congr ?_ hz.symm
    apply integrable_zero
  · change (∫ w, cash w ∂p445Law) = 0
    rw [integral_congr_ae hz, integral_zero]

theorem p445Reachable :
    PlanGraph.Reachable (model p445Par) p445Data p445Plan 0 := by
  exact ⟨p445Run, p445ReferenceRun.1, rfl, p445ReferenceRun.2⟩

-- 库存一件时，H_s 恰由空历史和单个属于 (0,s] 的事件组成。
-- 普通价格使用非负实数子类型，none 表示唯一的关闭价格。
abbrev P445Price := Option (Ici (0 : ℝ))

abbrev P445History (s : ℝ) := Option (Ioc (0 : ℝ) s)

abbrev P445OriginalPolicy :=
  (s : Ici (0 : ℝ)) → P445History s.val → P445Price

-- 保留原决策 u 和实际选价、强度、观察历史等隐藏量。
-- 在起点对每个参考种子读取实际强度，作为公共 Plan 的对应坐标。
-- 不预设不同种子给出相同结果，也不预设隐藏历史映射为常函数。
def p445Fragment (v : Plan p445Par) : Prop :=
  ∃ (u : P445OriginalPolicy)
    (D : P445Price → ℝ)
    (H : ℝ → P445History 0)
    (pS : ℝ → P445Price)
    (lamS : ℝ → ℝ),
    D none = 0 ∧
    (∀ q : Ici (0 : ℝ), D (some q) = p445Data.demand q.val) ∧
    (∀ s : Ici (0 : ℝ), ∀ e : Ioc (0 : ℝ) s.val,
      u s (some e) = none) ∧
    ∀ b ∈ Icc (0 : ℝ) 1,
      pS b = u ⟨0, left_mem_Ici⟩ (H b) ∧
      lamS b = D (pS b) ∧
      v.rate 0 (fun _ => 0) b 0 = lamS b

theorem p445EmptyHistory (h : P445History 0) : h = none := by
  cases h with
  | none => rfl
  | some e =>
    exact (not_lt_of_ge e.property.2 e.property.1).elim

theorem p445OriginalRestriction (v : Plan p445Par)
    (hv : p445Fragment v) :
    ∀ b ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      v.rate 0 (fun _ => 0) b 0 = v.rate 0 (fun _ => 0) c 0 := by
  obtain ⟨u, D, H, pS, lamS, _, _, _, h⟩ := hv
  have he (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
      v.rate 0 (fun _ => 0) b 0 = D (u ⟨0, left_mem_Ici⟩ none) := by
    obtain ⟨hp, hl, hr⟩ := h b hb
    rw [hr, hl, hp, p445EmptyHistory (H b)]
  intro b hb c hc
  exact (he b hb).trans (he c hc).symm

theorem p445Excluded : ¬ p445Fragment p445Plan := by
  intro h
  have he := p445OriginalRestriction p445Plan h
    (1 / 4) ⟨by norm_num, by norm_num⟩
    (3 / 4) ⟨by norm_num, by norm_num⟩
  norm_num [p445Plan] at he

-- 候选模型可以有任意原始变量类型、概率提升和目标计算方法。
-- 只要求每个可行提升确实实现原稿上述必要片段。
theorem verified :
    (model p445Par).accepts p445Data ∧
    PlanGraph.Reachable (model p445Par) p445Data p445Plan 0 ∧
    ∀ m : ModelJudge.Model (Input p445Par) (Plan p445Par) (Value p445Par),
      (∀ x : m.Raw p445Data, m.feasible p445Data x →
        p445Fragment (m.observe p445Data x)) →
      ¬ PlanGraph.Equivalent (model p445Par) m := by
  refine ⟨p445Accepted, p445Reachable, ?_⟩
  intro m hm he
  obtain ⟨x, hx, hp, _⟩ :=
    (he.2 p445Data p445Accepted p445Plan 0).mp p445Reachable
  have hf := hm x hx
  rw [hp] at hf
  exact p445Excluded hf

end
#check _root_.verified
#print axioms verified
