import Mathlib.Data.Real.Sqrt
import WholeReference
import PlanGraph
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- TYPE: projection
-- IDS: f01,f10,f13-f20,f22-f23,f25,f28,f31-f32,f34,f37
-- CLAIM: 生产商定价子问题的公开计划与目标联合图严格等价于参考图。
-- CLAIM: 另有四个等概率状态的合法一般情形，初始预测为 4、6，预算和斜率均为 1。
-- CLAIM: 菜单恒为 1、生产商标量为 3 时参考可行且目标恒为零，但 f37 要求同一个零售商标量同时等于 1 和 3。
-- LINK: 生产商投影保留 f13-f20、f22-f23 的响应、付款和利润，按 f01 用初始事件积分表示条件期望。
-- LINK: 见证在一般公开输入域内，采购前信息不变，采购后证券才跳跃，需求仍有剩余风险。
-- LINK: 采购信息下的零条件均值索取权必为零，因此可由零持仓复制。
-- LINK: f37 是固定菜单的零售商分支。只有要求每个提升同时实现该分支的模型才得到下述不等价结论。
-- LINK: 不把 f37 擅自加入生产商可行性条件，也不把辅助分支的矛盾当作生产商投影不等价。

open WholeReference MeasureTheory

noncomputable section

set_option maxHeartbeats 800000

structure P455Lift (p : Parameter) where
  plan : Plan p
  z : p.Outcome → ℝ
  q : p.Outcome → ℝ
  bill : p.Outcome → ℝ
  clearance : p.Outcome → ℝ
  gain : p.Outcome → ℝ

def p455PricingClauses {p : Parameter} (d : Input p) (y : P455Lift p) : Prop :=
  @Measurable _ _ (history d d.procurement) _ y.plan.price ∧
  (∀ w, 0 ≤ y.plan.price w) ∧
  0 ≤ y.plan.multiplier ∧
  (∀ᵐ w ∂d.law,
    y.z w =
      (d.forecast d.procurement w - (1 + y.plan.multiplier) * y.plan.price w) /
        (2 * d.slope) ∧
    y.q w = max (y.z w) 0 ∧
    y.bill w = y.plan.price w * y.q w ∧
    y.clearance w = d.size w - d.slope * y.q w ∧
    y.gain w = (y.plan.price w - d.cost d.procurement) * y.q w) ∧
  Integrable y.bill d.law ∧
  Integrable y.gain d.law ∧
  ∀ a : Set p.Outcome, @MeasurableSet _ (history d 0) a →
    (∫ w in a, y.bill w ∂d.law) ≤ ∫ _w in a, d.budget ∂d.law

def p455Producer (p : Parameter) :
    ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => P455Lift p
  accepts := validInput
  feasible := p455PricingClauses
  observe := fun _ y => y.plan
  value := fun d y a => by
    classical
    exact if @MeasurableSet _ (history d 0) a then
      ∫ w in a, y.gain w ∂d.law
    else 0
  sense := .max

theorem p455PricingGraph (p : Parameter) :
    PlanGraph.Equivalent (model p) (p455Producer p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    change Plan p at x
    rcases hx with ⟨hl, hw, hm, hi, hj, hb⟩
    let y : P455Lift p :=
      { plan := x
        z := fun w =>
          (d.forecast d.procurement w - (1 + x.multiplier) * x.price w) /
            (2 * d.slope)
        q := ordered d x
        bill := payment d x
        clearance := fun w => d.size w - d.slope * ordered d x w
        gain := profit d x }
    refine ⟨y, ?_, rfl, rfl⟩
    refine ⟨hm, hw, hl, ?_, hi, hj, hb⟩
    apply Filter.eventually_of_forall
    intro w
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change max 0
        ((d.forecast d.procurement w - x.price w * (1 + x.multiplier)) /
          (2 * d.slope)) =
      max
        ((d.forecast d.procurement w - (1 + x.multiplier) * x.price w) /
          (2 * d.slope)) 0
    rw [mul_comm (x.price w), max_comm]
  · intro d _ y hy
    change P455Lift p at y
    change p455PricingClauses d y at hy
    rcases hy with ⟨hm, hw, hl, hr, hi, hj, hb⟩
    have he : ∀ᵐ w ∂d.law,
        y.bill w = payment d y.plan w ∧ y.gain w = profit d y.plan w := by
      refine hr.mono ?_
      intro w h
      rcases h with ⟨hz, hq, hbill, _, hgain⟩
      have ho : y.q w = ordered d y.plan w := by
        rw [hq, hz, ordered, mul_comm (y.plan.price w), max_comm]
      constructor
      · rw [payment, hbill, ho]
      · rw [profit, hgain, ho]
    have eb : y.bill =ᵐ[d.law] payment d y.plan :=
      he.mono fun _ h => h.1
    have eg : y.gain =ᵐ[d.law] profit d y.plan :=
      he.mono fun _ h => h.2
    refine ⟨y.plan, ⟨hl, hw, hm, hi.congr eb, hj.congr eg, ?_⟩, rfl, ?_⟩
    · intro a ha
      have hi' : (∫ w in a, payment d y.plan w ∂d.law) =
          ∫ w in a, y.bill w ∂d.law :=
        integral_congr_ae (ae_restrict_of_ae eb.symm)
      exact hi'.le.trans (hb a ha)
    · funext a
      have hj' : (∫ w in a, profit d y.plan w ∂d.law) =
          ∫ w in a, y.gain w ∂d.law :=
        integral_congr_ae (ae_restrict_of_ae eg.symm)
      simp only [model, p455Producer, hj']

-- 四个完整状态。前两个状态具有同一条完整金融历史。
-- 后两个状态在清仓时发生不同的证券价格跳跃。

inductive P455State where
  | u
  | v
  | r
  | s

instance p455AllEvents : MeasurableSpace P455State := ⊤

instance p455Singleton : MeasurableSingletonClass P455State :=
  ⟨fun _ => trivial⟩

abbrev p455Parameter : Parameter :=
  ⟨P455State, p455AllEvents⟩

def p455Base : P455State → ℝ
  | .u => 4
  | .v => 4
  | .r => 6
  | .s => 6

def p455Last : P455State → ℝ
  | .u => 4
  | .v => 4
  | .r => 5
  | .s => 7

def p455Size : P455State → ℝ
  | .u => 3
  | .v => 5
  | .r => 6
  | .s => 6

def p455Market (t : ℝ) : P455State → ℝ :=
  if t < 2 then p455Base else p455Last

def p455Law : Measure P455State :=
  ENNReal.ofReal (1 / 4) •
    ((Measure.dirac P455State.u + Measure.dirac P455State.v) +
      (Measure.dirac P455State.r + Measure.dirac P455State.s))

instance p455Probability : IsProbabilityMeasure p455Law := by
  constructor
  simp only [p455Law, Measure.smul_apply, smul_eq_mul,
    Measure.add_apply, measure_univ]
  have h : (1 : ENNReal) + 1 = ENNReal.ofReal (1 + 1) := by
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one]
  rw [h, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

def p455Data : Input p455Parameter where
  law := p455Law
  market := p455Market
  size := p455Size
  cost := fun t => t
  forecast := fun _ => p455Base
  finish := 2
  procurement := 1
  budget := 1
  slope := 1

def p455Menu : Plan p455Parameter where
  price := fun _ => 1
  multiplier := 3

theorem p455FullMeasurable (f : P455State → ℝ) : Measurable f := by
  intro a _
  exact trivial

theorem p455Integrable (μ : Measure P455State) [IsFiniteMeasure μ]
    (f : P455State → ℝ) : Integrable f μ := by
  refine (integrable_const (μ := μ)
    (‖f .u‖ + ‖f .v‖ + ‖f .r‖ + ‖f .s‖)).mono'
      (p455FullMeasurable f).aestronglyMeasurable ?_
  apply Filter.eventually_of_forall
  intro w
  cases w <;>
    linarith only [norm_nonneg (f .u), norm_nonneg (f .v),
      norm_nonneg (f .r), norm_nonneg (f .s)]

theorem p455Integral (a : Set P455State) (f : P455State → ℝ) :
    (∫ w in a, f w ∂p455Law) =
      (a.indicator f .u + a.indicator f .v +
        (a.indicator f .r + a.indicator f .s)) / 4 := by
  have hu := p455Integrable (Measure.dirac P455State.u) (a.indicator f)
  have hv := p455Integrable (Measure.dirac P455State.v) (a.indicator f)
  have hr := p455Integrable (Measure.dirac P455State.r) (a.indicator f)
  have hs := p455Integrable (Measure.dirac P455State.s) (a.indicator f)
  have huv := p455Integrable
    (Measure.dirac P455State.u + Measure.dirac P455State.v) (a.indicator f)
  have hrs := p455Integrable
    (Measure.dirac P455State.r + Measure.dirac P455State.s) (a.indicator f)
  rw [← integral_indicator (show MeasurableSet a from trivial)]
  unfold p455Law
  rw [integral_smul_measure,
    integral_add_measure huv hrs,
    integral_add_measure hu hv, integral_add_measure hr hs]
  simp only [integral_dirac,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 4 by norm_num), smul_eq_mul]
  ring

-- 保留一对状态不可区分的全部事件所成的西格玛代数。

def p455PairSpace (i j : P455State) : MeasurableSpace P455State where
  MeasurableSet' := fun a => i ∈ a ↔ j ∈ a
  measurableSet_empty := by simp
  measurableSet_compl := fun _ h => not_congr h
  measurableSet_iUnion := by
    intro f hf
    change (i ∈ ⋃ n, f n) ↔ (j ∈ ⋃ n, f n)
    simp only [Set.mem_iUnion]
    exact exists_congr hf

theorem p455SameHistory (t : ℝ) (i j : P455State)
    (he : ∀ z : ℝ, z ≤ t → p455Market z i = p455Market z j)
    (a : Set P455State) (ha : @MeasurableSet _ (history p455Data t) a) :
    i ∈ a ↔ j ∈ a := by
  have hle : history p455Data t ≤ p455PairSpace i j := by
    unfold history
    apply iSup_le
    intro z
    intro b hb
    rcases hb with ⟨s, _, rfl⟩
    change (p455Market z.val i ∈ s ↔ p455Market z.val j ∈ s)
    rw [he z.val z.property.2]
  change @MeasurableSet _ (p455PairSpace i j) a
  apply hle
  exact ha

theorem p455UV (t : ℝ) (a : Set P455State)
    (ha : @MeasurableSet _ (history p455Data t) a) :
    P455State.u ∈ a ↔ P455State.v ∈ a := by
  refine p455SameHistory t .u .v ?_ a ha
  intro z _
  unfold p455Market
  split <;> rfl

theorem p455RS (t : ℝ) (ht : t < 2) (a : Set P455State)
    (ha : @MeasurableSet _ (history p455Data t) a) :
    P455State.r ∈ a ↔ P455State.s ∈ a := by
  refine p455SameHistory t .r .s ?_ a ha
  intro z hz
  have h : z < 2 := lt_of_le_of_lt hz ht
  simp [p455Market, h, p455Base]

theorem p455BaseBelow (t : ℝ) (ht : 0 ≤ t) :
    MeasurableSpace.comap p455Base (inferInstance : MeasurableSpace ℝ) ≤
      history p455Data t := by
  have h0 : p455Market 0 = p455Base := by norm_num [p455Market]
  rw [← h0]
  unfold history
  exact le_iSup
    (fun z : {z : ℝ // 0 ≤ z ∧ z ≤ t} =>
      MeasurableSpace.comap (p455Data.market z.val)
        (inferInstance : MeasurableSpace ℝ))
    ⟨0, le_rfl, ht⟩

theorem p455BaseInfo (t : ℝ) (ht : 0 ≤ t) :
    @Measurable P455State ℝ (history p455Data t) _ p455Base := by
  intro a ha
  apply p455BaseBelow t ht
  exact ⟨a, ha, rfl⟩

theorem p455FlatHistory (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    history p455Data t =
      MeasurableSpace.comap p455Base (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · unfold history
    apply iSup_le
    intro z
    change MeasurableSpace.comap (p455Market z.val)
        (inferInstance : MeasurableSpace ℝ) ≤
      MeasurableSpace.comap p455Base (inferInstance : MeasurableSpace ℝ)
    have hz : z.val < 2 := by linarith [z.property.2]
    simp [p455Market, hz]
  · exact p455BaseBelow t ht

theorem p455NoNewProcurementInfo :
    history p455Data p455Data.procurement = history p455Data 0 := by
  change history p455Data 1 = history p455Data 0
  rw [p455FlatHistory 1 (by norm_num) le_rfl,
    p455FlatHistory 0 le_rfl (by norm_num)]

-- 本例的采购信息与初始信息相同。
-- 对采购可测索取权逐个初始原子使用零条件均值，得到每个状态的索取权均为零。

theorem p455ZeroClaim (g : P455State → ℝ)
    (hm : @Measurable P455State ℝ
      (history p455Data p455Data.procurement) _ g)
    (hz : ∀ a : Set P455State, @MeasurableSet _ (history p455Data 0) a →
      (∫ w in a, g w ∂p455Law) = 0) :
    g = fun _ => 0 := by
  rw [p455NoNewProcurementInfo] at hm
  have hv : g .v = g .u := by
    have ha : @MeasurableSet _ (history p455Data 0)
        (g ⁻¹' {g .u}) :=
      hm (measurableSet_singleton (g .u))
    exact (p455UV 0 _ ha).mp
      (show P455State.u ∈ g ⁻¹' {g .u} from rfl)
  have hs : g .s = g .r := by
    have ha : @MeasurableSet _ (history p455Data 0)
        (g ⁻¹' {g .r}) :=
      hm (measurableSet_singleton (g .r))
    exact (p455RS 0 (by norm_num) _ ha).mp
      (show P455State.r ∈ g ⁻¹' {g .r} from rfl)
  have h4 := hz (p455Base ⁻¹' {(4 : ℝ)})
    (p455BaseInfo 0 le_rfl (measurableSet_singleton (4 : ℝ)))
  have h6 := hz (p455Base ⁻¹' {(6 : ℝ)})
    (p455BaseInfo 0 le_rfl (measurableSet_singleton (6 : ℝ)))
  rw [p455Integral] at h4 h6
  norm_num [Set.indicator, p455Base] at h4 h6
  funext w
  cases w <;> linarith only [h4, h6, hv, hs]

theorem p455ForecastIntegral (t : ℝ) (a : Set P455State)
    (ha : @MeasurableSet _ (history p455Data t) a) :
    (∫ w in a, p455Base w ∂p455Law) =
      ∫ w in a, p455Size w ∂p455Law := by
  have huv := p455UV t a ha
  rw [p455Integral, p455Integral]
  by_cases hu : P455State.u ∈ a
  · have hv := huv.mp hu
    norm_num [Set.indicator, hu, hv, p455Base, p455Size]
  · have hv := mt huv.mpr hu
    norm_num [Set.indicator, hu, hv, p455Base, p455Size]

theorem p455MarketIntegral (s t : ℝ) (hst : s ≤ t)
    (a : Set P455State) (ha : @MeasurableSet _ (history p455Data s) a) :
    (∫ w in a, p455Market t w ∂p455Law) =
      ∫ w in a, p455Market s w ∂p455Law := by
  by_cases ht : t < 2
  · have hs := lt_of_le_of_lt hst ht
    simp [p455Market, hs, ht]
  · by_cases hs : s < 2
    · have hrs := p455RS s hs a ha
      rw [p455Integral, p455Integral]
      by_cases hr : P455State.r ∈ a
      · have hk := hrs.mp hr
        norm_num [Set.indicator, hr, hk, p455Market, hs, ht, p455Base, p455Last]
      · have hk := mt hrs.mpr hr
        norm_num [Set.indicator, hr, hk, p455Market, hs, ht, p455Base, p455Last]
    · simp [p455Market, hs, ht]

theorem p455NotRevealed :
    ¬@Measurable P455State ℝ (history p455Data 2) _ p455Size := by
  intro hm
  have ha : @MeasurableSet _ (history p455Data 2)
      (p455Size ⁻¹' {(3 : ℝ)}) :=
    hm (measurableSet_singleton (3 : ℝ))
  have h := p455UV 2 _ ha
  norm_num [p455Size] at h

theorem p455Dependent :
    ¬(∀ a : Set P455State, @MeasurableSet _ (history p455Data 2) a →
      ∀ b : Set ℝ, MeasurableSet b →
        p455Law (a ∩ p455Size ⁻¹' b) =
          p455Law a * p455Law (p455Size ⁻¹' b)) := by
  intro hind
  have ha : @MeasurableSet _ (history p455Data 2)
      (p455Base ⁻¹' {(4 : ℝ)}) :=
    p455BaseInfo 2 (by norm_num) (measurableSet_singleton (4 : ℝ))
  have he := hind _ ha {(6 : ℝ)} (measurableSet_singleton (6 : ℝ))
  have hd : (p455Base ⁻¹' {(4 : ℝ)}) ∩ (p455Size ⁻¹' {(6 : ℝ)}) =
      (∅ : Set P455State) := by
    apply Set.ext
    intro w
    cases w <;> norm_num [p455Base, p455Size]
  have hn₁ : p455Law (p455Base ⁻¹' {(4 : ℝ)}) ≠ 0 := by
    intro hz
    have hi := p455Integral (p455Base ⁻¹' {(4 : ℝ)}) (fun _ => 1)
    rw [integral_const, Measure.restrict_apply_univ, hz] at hi
    norm_num [Set.indicator, p455Base] at hi
  have hn₂ : p455Law (p455Size ⁻¹' {(6 : ℝ)}) ≠ 0 := by
    intro hz
    have hi := p455Integral (p455Size ⁻¹' {(6 : ℝ)}) (fun _ => 1)
    rw [integral_const, Measure.restrict_apply_univ, hz] at hi
    norm_num [Set.indicator, p455Size] at hi
  rw [hd, measure_empty] at he
  exact (mul_ne_zero hn₁ hn₂) he.symm

theorem p455Valid : validInput p455Data := by
  refine ⟨p455Probability, ?_, ?_, ?_, ?_, ?_, p455FullMeasurable p455Size,
    p455Integrable p455Law p455Size, p455NotRevealed, ?_, ?_, p455Dependent⟩
  · norm_num [p455Data]
  · norm_num [p455Data]
  · norm_num [p455Data]
  · norm_num [p455Data]
  · intro w
    change 0 ≤ p455Size w
    cases w <;> norm_num [p455Size]
  · intro t ht ht'
    refine ⟨p455BaseInfo t ht, p455Integrable p455Law p455Base, ?_,
      p455ForecastIntegral t, p455FullMeasurable (p455Market t),
      p455Integrable p455Law (p455Market t)⟩
    intro w
    change t ≤ 2 at ht'
    change t ≤ p455Base w
    cases w <;> simp only [p455Base] <;> linarith
  · intro s t _ hst _
    exact ⟨hst, p455MarketIntegral s t hst⟩

theorem p455Feasible :
    (model p455Parameter).feasible p455Data p455Menu := by
  refine ⟨?_, ?_, ?_, p455Integrable p455Law (payment p455Data p455Menu),
    p455Integrable p455Law (profit p455Data p455Menu), ?_⟩
  · norm_num [p455Menu]
  · intro w
    norm_num [p455Menu]
  · exact measurable_const
  · intro a _
    refine integral_mono
      (p455Integrable (p455Law.restrict a) (payment p455Data p455Menu))
      (p455Integrable (p455Law.restrict a) (fun _ => (1 : ℝ))) ?_
    intro w
    cases w <;>
      norm_num [payment, ordered, p455Data, p455Menu, p455Base, max_def]

theorem p455Value :
    (model p455Parameter).value p455Data p455Menu =
      (fun _ => (0 : ℝ)) := by
  funext a
  simp [model, profit, p455Menu, p455Data]

-- f32 的无约束支出与 f37 的严格触发条件。
-- 条件期望的一个版本由其初始可测性和所有初始事件上的积分等式刻画。

def p455FreeSpend {p : Parameter} (d : Input p) (x : Plan p)
    (w : p.Outcome) : ℝ :=
  x.price w *
    max 0 ((d.forecast d.procurement w - x.price w) / (2 * d.slope))

def p455Binding {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  Integrable (p455FreeSpend d x) d.law ∧
  ∃ e : p.Outcome → ℝ,
    @Measurable _ _ (history d 0) _ e ∧
    Integrable e d.law ∧
    (∀ a : Set p.Outcome, @MeasurableSet _ (history d 0) a →
      (∫ w in a, e w ∂d.law) =
        ∫ w in a, p455FreeSpend d x w ∂d.law) ∧
    (∀ᵐ w ∂d.law, d.budget < e w)

-- f37 的共同标量、采购量和索取权均保留为存在变量。
-- 预算等式使用同一个响应量，并在所有初始事件上成立。

def p455RetailBranch {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∃ (l : ℝ) (q g : p.Outcome → ℝ),
    0 < l ∧
    @Measurable _ _ (history d d.procurement) _ q ∧
    @Measurable _ _ (history d d.procurement) _ g ∧
    Integrable g d.law ∧
    (∀ᵐ w ∂d.law,
      q w = max
        ((d.forecast d.procurement w - (1 + l) * x.price w) /
          (2 * d.slope)) 0 ∧
      g w = x.price w * q w - d.budget) ∧
    (∀ a : Set p.Outcome, @MeasurableSet _ (history d 0) a →
      (∫ w in a, x.price w * q w ∂d.law) =
        ∫ _w in a, d.budget ∂d.law)

theorem p455Active : p455Binding p455Data p455Menu := by
  refine ⟨p455Integrable p455Law (p455FreeSpend p455Data p455Menu),
    p455FreeSpend p455Data p455Menu, ?_,
    p455Integrable p455Law (p455FreeSpend p455Data p455Menu), ?_, ?_⟩
  · have hf : Continuous
        (fun v : ℝ => (1 : ℝ) * max 0 ((v - 1) / (2 * 1))) :=
      continuous_const.mul
        (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
    exact hf.measurable.comp (p455BaseInfo 0 le_rfl)
  · intro a _
    rfl
  · apply Filter.eventually_of_forall
    intro w
    cases w <;>
      norm_num [p455FreeSpend, p455Data, p455Menu, p455Base, max_def]

-- 两个正概率初始原子分别强制条件付款等于预算。

theorem p455Pin (f : ℝ → ℝ)
    (h : ∀ a : Set P455State, @MeasurableSet _ (history p455Data 0) a →
      (∫ w in a, f (p455Base w) ∂p455Law) =
        ∫ _w in a, (1 : ℝ) ∂p455Law) :
    f 4 = 1 ∧ f 6 = 1 := by
  have ha := h (p455Base ⁻¹' {(4 : ℝ)})
    (p455BaseInfo 0 le_rfl (measurableSet_singleton (4 : ℝ)))
  have hb := h (p455Base ⁻¹' {(6 : ℝ)})
    (p455BaseInfo 0 le_rfl (measurableSet_singleton (6 : ℝ)))
  rw [p455Integral, p455Integral] at ha hb
  norm_num [Set.indicator, p455Base] at ha hb
  constructor
  · linarith only [ha]
  · linarith only [hb]

theorem p455PositivePart (v : ℝ) (h : max v 0 = 1) : v = 1 := by
  rcases le_total v 0 with hv | hv
  · rw [max_eq_right hv] at h
    norm_num at h
  · rwa [max_eq_left hv] at h

theorem p455Impossible : ¬p455RetailBranch p455Data p455Menu := by
  rintro ⟨l, q, g, _, _, _, _, hq, hb⟩
  have hpin := p455Pin
    (fun v => (1 : ℝ) * max ((v - (1 + l) * 1) / (2 * 1)) 0) (by
      intro a ha
      refine Eq.trans ?_ (hb a ha)
      apply integral_congr_ae
      apply ae_restrict_of_ae
      refine hq.mono ?_
      intro w hw
      exact congrArg (fun z : ℝ => (1 : ℝ) * z) hw.1.symm)
  rcases hpin with ⟨h4, h6⟩
  simp only [one_mul, mul_one] at h4 h6
  have hl₁ : l = 1 := by
    have h := p455PositivePart _ h4
    linarith only [h]
  have hl₃ : l = 3 := by
    have h := p455PositivePart _ h6
    linarith only [h]
  linarith only [hl₁, hl₃]

-- 对要求每个可行提升实现固定菜单零售商分支的任意模型，
-- 反例排除同一公开菜单的所有提升，完全不依赖其私有变量类型。

theorem verified :
    (∀ p : Parameter, PlanGraph.Equivalent (model p) (p455Producer p)) ∧
    (model p455Parameter).accepts p455Data ∧
    history p455Data p455Data.procurement = history p455Data 0 ∧
    (∀ g : P455State → ℝ,
      @Measurable P455State ℝ
        (history p455Data p455Data.procurement) _ g →
      (∀ a : Set P455State, @MeasurableSet _ (history p455Data 0) a →
        (∫ w in a, g w ∂p455Law) = 0) →
      g = fun _ => 0) ∧
    (model p455Parameter).feasible p455Data p455Menu ∧
    (model p455Parameter).value p455Data p455Menu = (fun _ => (0 : ℝ)) ∧
    PlanGraph.Reachable (model p455Parameter) p455Data p455Menu
      (fun _ => (0 : ℝ)) ∧
    p455Binding p455Data p455Menu ∧
    ¬p455RetailBranch p455Data p455Menu ∧
    (∀ m : ModelJudge.Model (Input p455Parameter) (Plan p455Parameter)
        (Value p455Parameter),
      (∀ d : Input p455Parameter, validInput d →
        ∀ y : m.Raw d, m.feasible d y →
          p455Binding d (m.observe d y) →
          p455RetailBranch d (m.observe d y)) →
      ¬PlanGraph.Equivalent (model p455Parameter) m) := by
  refine ⟨p455PricingGraph, p455Valid, p455NoNewProcurementInfo,
    p455ZeroClaim, p455Feasible, p455Value,
    ⟨p455Menu, p455Feasible, rfl, p455Value⟩,
    p455Active, p455Impossible, ?_⟩
  intro m hfull
  apply PlanGraph.refOnly (a := model p455Parameter) (b := m)
    p455Data p455Menu p455Valid p455Feasible
  rintro ⟨y, hy, hobs, _⟩
  have h := hfull p455Data p455Valid y hy
  change m.observe p455Data y = p455Menu at hobs
  rw [hobs] at h
  exact p455Impossible (h p455Active)

end

noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false

-- f56 on this input. The left-hand side is already measurable at time zero.
def root28 : ℝ := Real.sqrt 28
theorem rootEq : root28 ^ 2 = 28 := Real.sq_sqrt (by norm_num)
theorem rootRange : 4 < root28 ∧ root28 < 6 := by
  have h0 : 0 ≤ root28 := Real.sqrt_nonneg _
  constructor <;> nlinarith [rootEq]

def cap56 (s : ℝ) (w : P455State) : ℝ :=
  max ((p455Base w ^ 2 - s ^ 2) / 8) 0
def pass56 (s : ℝ) : Prop :=
  1 ≤ s ∧ ∀ a : Set P455State, @MeasurableSet _ (history p455Data 0) a →
    (∫ w in a, cap56 s w ∂p455Law) ≤ ∫ _w in a, (1 : ℝ) ∂p455Law

theorem min56 : IsLeast {s : ℝ | pass56 s} root28 := by
  constructor
  · refine ⟨by linarith [rootRange.1],?_⟩
    intro a _
    refine integral_mono (p455Integrable (p455Law.restrict a) _)
        (p455Integrable (p455Law.restrict a) _) ?_
    intro w
    cases w <;> norm_num [cap56,p455Base,rootEq,max_def]
  · intro s hs
    change pass56 s at hs
    have h6 := hs.2 (p455Base ⁻¹' {(6 : ℝ)})
      (p455BaseInfo 0 le_rfl (measurableSet_singleton (6 : ℝ)))
    rw [p455Integral,p455Integral] at h6
    norm_num [Set.indicator, p455Base,cap56] at h6
    have haux := le_max_left (((36:ℝ)-s^2)/8) 0
    change root28 ≤ s
    by_contra hh
    have hh' := mul_pos (sub_pos.mpr (lt_of_not_ge hh))
      (show 0 < root28 + s by linarith [rootRange.1,hs.1])
    nlinarith [rootEq,hs.1]

-- f58 with its common multiplier zero. Only the low forecast quote
-- changes under the feasible improving menu.
def price58 (w : P455State) : ℝ := (p455Base w + root28)/2
def proposed : Plan p455Parameter := ⟨price58,0⟩
def better : Plan p455Parameter :=
  ⟨fun w => if p455Base w = 4 then 7/2 else price58 w, 0⟩
def gain59 (w : P455State) : ℝ :=
  (p455Base w + root28 - 2) * max (p455Base w - root28) 0 / 8

theorem quantity58 (w : P455State) :
    ordered p455Data proposed w = max (p455Base w - root28) 0 / 4 := by
  change max 0 ((p455Base w - (p455Base w + root28)/2*(1+0))/(2*1)) = _
  rw [max_comm]
  simp only [add_zero,mul_one]
  by_cases h : p455Base w ≤ root28
  · rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    norm_num
  · rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    ring

theorem gainEq59 (w : P455State) : profit p455Data proposed w = gain59 w := by
  unfold profit
  rw [quantity58]
  change ((p455Base w + root28)/2-1)*_ = _
  unfold gain59
  ring

theorem payment58 (w : P455State) :
    payment p455Data proposed w ≤ 1 := by
  unfold payment
  rw [quantity58]
  change (p455Base w + root28)/2 * _ ≤ 1
  by_cases h : p455Base w ≤ root28
  · rw [max_eq_right (by linarith)]
    norm_num
  · rw [max_eq_left (by linarith)]
    have h6 : p455Base w ^ 2 ≤ 36 := by cases w <;> norm_num [p455Base]
    nlinarith [rootEq]

theorem info58 :
    @Measurable _ _ (history p455Data p455Data.procurement) _ proposed.price := by
  have hf : Continuous (fun v : ℝ => (v + root28)/2) :=
    (continuous_id.add continuous_const).div_const _
  exact hf.measurable.comp (p455BaseInfo 1 zero_le_one)

theorem feasible58 : (model p455Parameter).feasible p455Data proposed := by
  refine ⟨le_rfl,?_,info58,p455Integrable p455Law _,p455Integrable p455Law _,?_⟩
  · intro w
    change 0 ≤ (p455Base w + root28)/2
    cases w <;> simp only [p455Base] <;> linarith [rootRange.1]
  · intro a _
    exact integral_mono (p455Integrable (p455Law.restrict a) _)
      (p455Integrable (p455Law.restrict a) _) payment58

theorem improvedFeasible : (model p455Parameter).feasible p455Data better := by
  refine ⟨le_rfl,?_,?_,p455Integrable p455Law _,p455Integrable p455Law _,?_⟩
  · intro w
    change 0 ≤ if p455Base w = 4 then 7/2 else price58 w
    split
    · norm_num
    · exact feasible58.2.1 w
  · exact Measurable.ite (p455BaseInfo 1 zero_le_one (measurableSet_singleton (4:ℝ)))
      measurable_const info58
  · intro a _
    refine integral_mono (p455Integrable (p455Law.restrict a) _)
       (p455Integrable (p455Law.restrict a) _) ?_
    intro w
    by_cases h : p455Base w = 4
    · change payment p455Data better w ≤ 1
      norm_num [payment,ordered,p455Data,better,h,max_def]
    · have hp := payment58 w
      simpa only [payment,ordered,proposed,better,if_neg h,p455Data] using hp

def strictAtom : Set P455State := p455Base ⁻¹' {(4:ℝ)}
theorem p455InitialAtom : @MeasurableSet _ (history p455Data 0) strictAtom :=
  p455BaseInfo 0 le_rfl (measurableSet_singleton (4 : ℝ))

theorem improvedProfit (w : P455State) :
    profit p455Data better w = if p455Base w = 4 then (5:ℝ)/8 else gain59 w := by
  by_cases hw : p455Base w = 4
  · norm_num [profit,ordered,p455Data,better,hw,max_def]
  · rw [if_neg hw,← gainEq59]
    simp only [profit,ordered,proposed,better,if_neg hw]

theorem atomStrict :
    (∫ w in strictAtom, gain59 w ∂p455Law) = 0 ∧
    (∫ w in strictAtom, profit p455Data better w ∂p455Law) = (5:ℝ)/16 := by
  have low : max (4-root28) 0 = 0 := max_eq_right (by linarith [rootRange.1])
  rw [p455Integral,p455Integral]
  norm_num [Set.indicator,strictAtom,improvedProfit,gain59,p455Base,low]

theorem allImprove : ∀ a : Set P455State,
    (∫ w in a, gain59 w ∂p455Law) ≤
      ∫ w in a, profit p455Data better w ∂p455Law := by
  intro a
  refine integral_mono (p455Integrable (p455Law.restrict a) _)
     (p455Integrable (p455Law.restrict a) _) ?_
  intro w
  change gain59 w ≤ profit p455Data better w
  rw [improvedProfit]
  by_cases h : p455Base w = 4
  · have low : max (4-root28) 0 = 0 := max_eq_right (by linarith [rootRange.1])
    norm_num [h,gain59,low]
  · rw [if_neg h]

-- Any maximum of expected conditional profits is an upper bound on
-- each feasible menu and therefore on the integral over each initial event.
def upper23 (v : P455State → ℝ) : Prop :=
  ∀ x : Plan p455Parameter, (model p455Parameter).feasible p455Data x →
  ∀ a : Set P455State, @MeasurableSet _ (history p455Data 0) a →
    (∫ w in a, profit p455Data x w ∂p455Law) ≤ ∫ w in a, v w ∂p455Law

theorem notUpper60 : ¬ upper23 gain59 := by
  intro h
  have bad := h better improvedFeasible strictAtom p455InitialAtom
  rw [atomStrict.1,atomStrict.2] at bad
  norm_num at bad

theorem noPrimalIdentity :
    ¬ ∃ v : P455State → ℝ, upper23 v ∧
      (∀ a : Set P455State, @MeasurableSet _ (history p455Data 0) a →
        (∫ w in a, v w ∂p455Law) = ∫ w in a, gain59 w ∂p455Law) := by
  rintro ⟨v,hb,he⟩
  apply notUpper60
  intro x hx a ha
  rw [← he a ha]
  exact hb x hx a ha

theorem publicImprovement :
    PlanGraph.Equivalent (model p455Parameter) (p455Producer p455Parameter) ∧
    (model p455Parameter).accepts p455Data ∧
    (model p455Parameter).feasible p455Data proposed ∧
    (model p455Parameter).feasible p455Data better ∧
    (model p455Parameter).value p455Data proposed strictAtom = 0 ∧
    (model p455Parameter).value p455Data better strictAtom = (5:ℝ)/16 := by
  refine ⟨p455PricingGraph _,p455Valid,feasible58,improvedFeasible,?_,?_⟩
  · simp only [model, if_pos p455InitialAtom]
    have h : profit p455Data proposed = gain59 := funext gainEq59
    rw [h]
    exact atomStrict.1
  · simp only [model, if_pos p455InitialAtom]
    exact atomStrict.2

theorem allFindings :
    IsLeast {s : ℝ | pass56 s} root28 ∧
    (∀ w, profit p455Data proposed w = gain59 w) ∧
    ¬ upper23 gain59 ∧
    (∀ p, PlanGraph.Equivalent (model p) (p455Producer p)) ∧
    p455Binding p455Data p455Menu ∧ ¬ p455RetailBranch p455Data p455Menu :=
  ⟨min56,gainEq59,notUpper60,p455PricingGraph,p455Active,p455Impossible⟩
end

noncomputable section
-- f25 constraints. qR is a separate choice, not the producer's q.
def retail25 {p : Parameter} (d : Input p) (x : Plan p) (q g : p.Outcome → ℝ) : Prop :=
  @Measurable _ _ (history d d.procurement) _ q ∧
  @Measurable _ _ (history d d.procurement) _ g ∧
  Integrable g d.law ∧
  (∀ a : Set p.Outcome, @MeasurableSet _ (history d 0) a →
      (∫ w in a, g w ∂d.law) = 0) ∧
  ∀ᵐ w ∂d.law, 0 ≤ q w ∧ x.price w * q w ≤ d.budget + g w

-- f03 follows already from f22 and nonnegative payment.
theorem budgetFrom22 {p : Parameter} (d : Input p) (x : Plan p)
    (hd : validInput d) (hx : (model p).feasible d x) : 0 ≤ d.budget := by
  haveI : IsProbabilityMeasure d.law := hd.1
  have h := hx.2.2.2.2.2 Set.univ MeasurableSet.univ
  have hp : 0 ≤ ∫ w in Set.univ, payment d x w ∂d.law :=
    integral_nonneg (fun w => mul_nonneg (hx.2.1 w) (le_max_left _ _))
  simpa using hp.trans h

-- We abstract the predictability and self-financing stochastic integral
-- relation, using only that zero is predictable and has zero integral.
abbrev Trade455 (p : Parameter) :=
  Input p → (ℝ → p.Outcome → ℝ) → (ℝ → p.Outcome → ℝ) → Prop

def funds455 {p : Parameter} (d : Input p) (g : p.Outcome → ℝ)
    (tr : Trade455 p) : Prop :=
  ∃ θ V cash : ℝ → p.Outcome → ℝ, tr d θ V ∧
    (∀ w, V 0 w = 0 ∧ V d.procurement w = g w) ∧
    (∀ t w, V t w = θ t w * d.market t w + cash t w) ∧
    (∀ t, 0 ≤ t → t ≤ d.procurement →
      @Measurable _ _ (history d t) _ (V t) ∧ Integrable (V t) d.law ∧
      ∀ a : Set p.Outcome, @MeasurableSet _ (history d t) a →
        (∫ w in a, V t w ∂d.law) = ∫ w in a, g w ∂d.law)

theorem zeroFunds455 {p : Parameter} (d : Input p) (tr : Trade455 p)
    (hz : tr d 0 0) : funds455 d 0 tr := by
  refine ⟨0,0,0,hz,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro t w
    simp
  · intro t _ _
    exact ⟨measurable_const,integrable_zero _ _ _,fun _ _ => rfl⟩

-- Completeness f31 on this law: every claim in its quantified class
-- is zero and is therefore replicated by zero holdings and cash.
theorem complete455 (tr : Trade455 p455Parameter)
    (hz : tr p455Data 0 0) (g : P455State → ℝ)
    (hm : @Measurable _ _ (history p455Data p455Data.procurement) _ g)
    (h : ∀ a : Set P455State, @MeasurableSet _ (history p455Data 0) a →
      (∫ w in a, g w ∂p455Law) = 0) : funds455 p455Data g tr := by
  rw [p455ZeroClaim g hm h]
  exact zeroFunds455 _ _ hz

-- Keep the private feasible retail variables explicitly as an existential
-- lift of the producer's graph, without imposing optimality on the lift.
def producerAug455 (p : Parameter) (tr : Trade455 p) :
    ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { p455Producer p with
    feasible := fun d y => p455PricingClauses d y ∧
      ∃ q g, retail25 d y.plan q g ∧ funds455 d g tr }

theorem pricingAugGraph (p : Parameter) (tr : Trade455 p)
    (hz : ∀ d, validInput d → tr d 0 0) :
    PlanGraph.Equivalent (model p) (producerAug455 p tr) := by
  refine ⟨rfl,?_⟩
  intro d hd plan value
  constructor
  · intro h
    have hprod := ((p455PricingGraph p).2 d hd plan value).mp h
    obtain ⟨x,hx,ex,_⟩ := h
    have hb := budgetFrom22 d x hd hx
    obtain ⟨y,hy,ey,vy⟩ := hprod
    refine ⟨y, ⟨hy, 0, 0, ?_,zeroFunds455 d tr (hz d hd)⟩, ey,vy⟩
    refine ⟨measurable_const, measurable_const,integrable_zero _ _ _,?_,?_⟩
    · intro a _
      simp
    · apply Filter.eventually_of_forall
      intro w
      simpa using hb
  · rintro ⟨y,hy,ey,vy⟩
    exact ((p455PricingGraph p).2 d hd plan value).mpr ⟨y,hy.1,ey,vy⟩

-- f25 has an attained maximizer even though f37 fails.
def retailReturn455 (q : P455State → ℝ) (w : P455State) : ℝ :=
  (p455Base w - q w - 1) * q w

theorem fixedOptimal455 :
    retail25 p455Data p455Menu (fun _ => 1) 0 ∧
    ∀ q g, retail25 p455Data p455Menu q g →
      ∀ a : Set P455State,
        (∫ w in a, retailReturn455 q w ∂p455Law) ≤
          ∫ w in a, retailReturn455 (fun _ => 1) w ∂p455Law := by
  constructor
  · refine ⟨measurable_const,measurable_const,integrable_zero _ _ _,?_,?_⟩
    · intro a _
      simp
    · apply Filter.eventually_of_forall
      intro w
      norm_num [p455Data,p455Menu]
  · intro q g hg a
    obtain ⟨_,hm,_,hz,hq⟩ := hg
    rw [p455ZeroClaim g hm hz] at hq
    apply integral_mono_ae (p455Integrable (p455Law.restrict a) _)
      (p455Integrable (p455Law.restrict a) _)
    apply ae_restrict_of_ae
    refine hq.mono ?_
    intro w hw
    have ha : 4 ≤ p455Base w := by cases w <;> norm_num [p455Base]
    have hq' : q w ≤ 1 := by simpa [p455Menu,p455Data] using hw.2
    change (p455Base w - q w - 1) * q w ≤ (p455Base w - 1 - 1) * 1
    nlinarith [mul_nonneg (sub_nonneg.mpr hq')
      (show 0 ≤ p455Base w - 2 - q w by linarith)]

-- For any simple trading calendar the left sums for the zero
-- predictable strategy are exactly zero, on every individual path.
theorem simpleZero455 {p : Parameter} (d : Input p) (t : ℕ → ℝ)
    (n : ℕ) (w : p.Outcome) :
    (∑ i in Finset.range n,
      (0 : ℝ) * (d.market (t (i+1)) w - d.market (t i) w)) = 0 := by simp

end

noncomputable section
-- Both menus have the actual pointwise retailer optimizer. In particular,
-- the improving deviation is not exploiting a failure of implementability.
def revenue455 (x : Plan p455Parameter) (q : P455State → ℝ)
    (w : P455State) : ℝ :=
  (p455Base w - q w - x.price w) * q w

def supports455 (x : Plan p455Parameter) : Prop :=
  let q := ordered p455Data x
  (∀ w, 0 ≤ q w) ∧ retail25 p455Data x q 0 ∧
  (∀ tr : Trade455 p455Parameter, tr p455Data 0 0 → funds455 p455Data 0 tr) ∧
  (∀ r g, retail25 p455Data x r g → ∀ a : Set P455State,
    (∫ w in a, revenue455 x r w ∂p455Law) ≤
      ∫ w in a, revenue455 x q w ∂p455Law)

theorem bestResponse455 (a w r : ℝ) (hr : 0 ≤ r) :
    let q := max 0 ((a-w)/2)
    (a-r-w)*r ≤ (a-q-w)*q := by
  dsimp
  rcases le_total a w with h|h
  · rw [max_eq_left (by linarith)]
    rw [mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hr
  · rw [max_eq_right (by linarith)]
    nlinarith [sq_nonneg (2*r-(a-w))]

theorem supportsFree455 (x : Plan p455Parameter)
    (hm : @Measurable _ _ (history p455Data p455Data.procurement) _ x.price)
    (hl : x.multiplier = 0)
    (hb : ∀ w, payment p455Data x w ≤ 1) : supports455 x := by
  have he : ordered p455Data x =
      (fun w => max 0 ((p455Base w - x.price w) / 2)) := by
    funext w
    simp [ordered,p455Data,hl]
  refine ⟨fun _ => le_max_left _ _,?_,fun tr hz => zeroFunds455 _ tr hz,?_⟩
  · refine ⟨?_,measurable_const,integrable_zero _ _ _,?_,?_⟩
    · rw [he]
      letI : MeasurableSpace P455State := history p455Data p455Data.procurement
      exact measurable_const.max (((p455BaseInfo 1 zero_le_one).sub hm).div_const _)
    · intro a _
      simp
    · apply Filter.eventually_of_forall
      intro w
      refine ⟨le_max_left _ _,?_⟩
      change payment p455Data x w ≤ 1 + 0
      simpa using hb w
  · intro r g hg a
    apply integral_mono_ae (p455Integrable (p455Law.restrict a) _)
      (p455Integrable (p455Law.restrict a) _)
    apply ae_restrict_of_ae
    refine hg.2.2.2.2.mono ?_
    intro w hw
    change revenue455 x r w ≤ revenue455 x (ordered p455Data x) w
    rw [he]
    exact bestResponse455 (p455Base w) (x.price w) (r w) hw.1

theorem betterPayment455 : ∀ w, payment p455Data better w ≤ 1 := by
  intro w
  by_cases h : p455Base w = 4
  · norm_num [payment,ordered,p455Data,better,h,max_def]
  · have hp := payment58 w
    simpa only [payment,ordered,proposed,better,if_neg h,p455Data] using hp

theorem joint455 :
    (model p455Parameter).accepts p455Data ∧
    IsLeast {s : ℝ | pass56 s} root28 ∧
    (model p455Parameter).feasible p455Data proposed ∧ supports455 proposed ∧
    (model p455Parameter).feasible p455Data better ∧ supports455 better ∧
    (∀ a : Set P455State,
      (∫ w in a, profit p455Data proposed w ∂p455Law) ≤
        ∫ w in a, profit p455Data better w ∂p455Law) ∧
    (model p455Parameter).value p455Data proposed strictAtom = 0 ∧
    (model p455Parameter).value p455Data better strictAtom = (5:ℝ)/16 ∧
    ¬ upper23 gain59 := by
  refine ⟨p455Valid,min56,feasible58,supportsFree455 _ info58 rfl payment58,
    improvedFeasible, supportsFree455 _ improvedFeasible.2.2.1 rfl betterPayment455,
    ?_, publicImprovement.2.2.2.2.1,publicImprovement.2.2.2.2.2,notUpper60⟩
  have h : profit p455Data proposed = gain59 := funext gainEq59
  rw [h]
  exact allImprove
end
#print axioms bestResponse455
#print axioms supportsFree455
#print axioms betterPayment455
#print axioms joint455
