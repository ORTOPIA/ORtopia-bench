import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- TYPE: projection
-- IDS: in_prob, def_Tarr, def_pquote, def_S, def_R, def_A, c_cadlag, def_J, obj
-- CLAIM: 对每个参考接受的输入，构造两个具有相同精确收益的参考可行标价。
-- 第一个恒为 P+1，第二个仅在首位顾客恰于 2T/3 到达且当前时间严格超过
-- 2T/3 时加一。二者几乎处处相同，但后者在一条合法轨道上不右连续，
-- 即使允许逐轨道任意选择隐藏报价也无法修复。另证明逐轨道版本的图比较判据。
-- LINK: 原稿 c_cadlag 的量词为所有轨道，参考的 admissible 使用几乎处处。
-- 以下逐轨道条件只保留原稿右连续性的必要部分，并允许比原稿更自由的隐藏报价。
-- 见证轨道的等待时间均为 2T/3，支付意愿均为零，属于公开支撑范围，
-- 且销售期内恰有一次到达。概率论证直接使用参考 processLaw 的有限维分布。
-- 对坚持完整轨道空间上逐点右连续的任何同方向模型，证明图等价当且仅当
-- 参考接受域为空。未另行构造无限乘积概率测度，也未将零集取商版本
-- 与逐点版本混同，故不无条件断言整个冻结模型的图不等价。

open WholeReference MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

noncomputable section

def p486Time {p : Parameter} (d : Input p) : ℝ :=
  2 * d.horizon / 3

def p486Post (a b δ : ℝ) : Policy :=
  fun t h =>
    match h with
    | [] => b
    | e :: _ => if e.1 = a ∧ a < t then b + δ else b

def p486Feedback {p : Parameter} (d : Input p) (δ : ℝ) : Feedback :=
  ⟨p486Post (p486Time d) (d.upper + 1) δ, fun _ _ => d.upper + 1⟩

def p486Net {p : Parameter} (d : Input p) : ℝ :=
  0 - ∑ i, (d.salesPenalty i * max (target (d.salesTarget i)) 0 +
    d.cashPenalty i * max (target (d.cashTarget i)) 0)

def p486Value {p : Parameter} (d : Input p) : EReal :=
  (ENNReal.ofReal (p486Net d) : EReal) -
    (ENNReal.ofReal (-p486Net d) : EReal)

def p486PathDomain {p : Parameter} (d : Input p)
    (w : WholeReference.Path) : Prop :=
  (∀ k, 0 < (w k).1 ∧ (w k).2 ∈ Icc (0 : ℝ) d.upper) ∧
    ∃ k, d.horizon < arrival w k

-- 允许每条轨道另选报价函数。因而没有预先假定隐藏报价能由公开历史恢复。
def p486Every {p : Parameter} (d : Input p) (f : Plan p) : Prop :=
  ∀ w, p486PathDomain d w →
    ∃ q : Policy, ∀ t ∈ Ico (0 : ℝ) d.horizon,
      ContinuousWithinAt (pathPrice d ⟨f, q⟩ w) (Ici t) t

theorem p486TimeBounds {p : Parameter} (d : Input p)
    (ht : 0 < d.horizon) :
    0 < p486Time d ∧ p486Time d < d.horizon ∧
      d.horizon < p486Time d + p486Time d := by
  unfold p486Time
  constructor
  · linarith
  constructor <;> linarith

theorem p486Cylinder {p : Parameter} (d : Input p)
    (hl : processLaw d) (hu : d.cdf d.upper = 1) (k : ℕ) (s : ℝ) :
    d.law {w : WholeReference.Path | (w k).1 ≤ s ∧ (w k).2 ≤ d.upper} =
      ENNReal.ofReal (waitCDF d.rate s) := by
  simpa [hu] using
    hl.2.1 ({k} : Finset ℕ) (fun _ => s) (fun _ => d.upper)

theorem p486MeasureCancel {p : Parameter} (d : Input p)
    (hl : processLaw d) (E : Set WholeReference.Path)
    {a : ℝ≥0∞} (ha : a ≠ ∞) (hle : a + d.law E ≤ a) :
    d.law E = 0 := by
  have hfe : d.law E ≠ ∞ := by
    apply ne_of_lt
    calc
      d.law E ≤ d.law univ := measure_mono (subset_univ E)
      _ = 1 := hl.1
      _ < ∞ := ENNReal.one_lt_top
  have hreal := ENNReal.toReal_mono ha hle
  rw [ENNReal.toReal_add ha hfe] at hreal
  have hz : (d.law E).toReal ≤ 0 := by linarith
  exact (ENNReal.ofReal_toReal hfe).symm.trans (ENNReal.ofReal_of_nonpos hz)

theorem p486UpperAE {p : Parameter} (d : Input p)
    (hl : processLaw d) (hr : 0 < d.rate)
    (hu : d.cdf d.upper = 1) :
    ∀ᵐ w ∂d.law, ∀ k, (w k).2 ≤ d.upper := by
  refine ae_all_iff.mpr ?_
  intro k
  let B : Set WholeReference.Path := {w | (w k).2 ≤ d.upper}
  have hm : MeasurableSet B := by
    have hf : Measurable (fun w : WholeReference.Path => (w k).2) :=
      (measurable_pi_apply k :
        Measurable (fun w : WholeReference.Path => w k)).snd
    exact hf (show MeasurableSet (Iic d.upper) from measurableSet_Iic)
  have hneg : Tendsto (fun s : ℝ => -d.rate * s) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (-b / d.rate)] with s hs
    have he := (div_le_iff hr).mp hs
    linarith
  have hexp : Tendsto (fun s : ℝ => Real.exp (-d.rate * s))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hlim : Tendsto
      (fun s : ℝ => ENNReal.ofReal (1 - Real.exp (-d.rate * s)))
      atTop (𝓝 1) := by
    have h₁ : Tendsto (fun s : ℝ => 1 - Real.exp (-d.rate * s))
        atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub hexp
    have h₂ := (ENNReal.continuous_ofReal.tendsto ((1 : ℝ) - 0)).comp h₁
    simpa only [Function.comp_def, sub_zero, ENNReal.ofReal_one] using h₂
  have hone : (1 : ℝ≥0∞) ≤ d.law B := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have he := p486Cylinder d hl hu k s
    rw [waitCDF, if_neg (not_lt.mpr hs)] at he
    rw [← he]
    exact measure_mono (fun _ hw => hw.2)
  have hB : d.law B = 1 := by
    apply le_antisymm
    · exact (measure_mono (subset_univ B)).trans hl.1.le
    · exact hone
  rw [ae_iff]
  change d.law Bᶜ = 0
  have hd : Disjoint B Bᶜ := by
    exact Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂ h₁)
  apply p486MeasureCancel d hl Bᶜ ENNReal.one_ne_top
  calc
    1 + d.law Bᶜ = d.law B + d.law Bᶜ := by rw [hB]
    _ = d.law (B ∪ Bᶜ) := (measure_union hd hm.compl).symm
    _ ≤ d.law univ := measure_mono (subset_univ _)
    _ = 1 := hl.1

theorem p486NoAtom {p : Parameter} (d : Input p)
    (hl : processLaw d) (hu : d.cdf d.upper = 1)
    (a : ℝ) (ha : 0 < a) :
    d.law {w : WholeReference.Path | (w 0).1 = a ∧ (w 0).2 ≤ d.upper} = 0 := by
  let A : ℝ → Set WholeReference.Path :=
    fun s => {w | (w 0).1 ≤ s ∧ (w 0).2 ≤ d.upper}
  let E : Set WholeReference.Path :=
    {w | (w 0).1 = a ∧ (w 0).2 ≤ d.upper}
  let f : ℝ → ℝ≥0∞ :=
    fun s => ENNReal.ofReal (1 - Real.exp (-d.rate * s))
  have hA : ∀ s : ℝ, 0 < s → d.law (A s) = f s := by
    intro s hs
    have he := p486Cylinder d hl hu 0 s
    rw [waitCDF, if_neg (not_lt.mpr hs.le)] at he
    exact he
  have hm : MeasurableSet E := by
    have hw : Measurable (fun w : WholeReference.Path => w 0) :=
      measurable_pi_apply 0
    exact (hw.fst (measurableSet_singleton a)).inter
      (hw.snd (show MeasurableSet (Iic d.upper) from measurableSet_Iic))
  have hc : Continuous f := by
    have hmul : Continuous (fun s : ℝ => -d.rate * s) :=
      continuous_const.mul continuous_id
    have hdiff : Continuous (fun s : ℝ => 1 - Real.exp (-d.rate * s)) :=
      continuous_const.sub (Real.continuous_exp.comp hmul)
    exact ENNReal.continuous_ofReal.comp hdiff
  have ht : Tendsto (fun s => f s + d.law E)
      (𝓝[<] a) (𝓝 (f a + d.law E)) :=
    ((hc.tendsto a).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  have hle : f a + d.law E ≤ f a := by
    refine le_of_tendsto ht ?_
    have h₁ : Ioi (0 : ℝ) ∈ 𝓝[<] a :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
    have h₂ : Iio a ∈ 𝓝[<] a := self_mem_nhdsWithin
    filter_upwards [h₁, h₂] with s hs hsa
    have hs' : 0 < s := hs
    have hsa' : s < a := hsa
    have hd : Disjoint (A s) E := by
      refine Set.disjoint_left.mpr ?_
      intro w hw he
      have hws : (w 0).1 ≤ s := hw.1
      have hwa : (w 0).1 = a := he.1
      linarith
    have hsub : A s ∪ E ⊆ A a := by
      intro w hw
      rcases hw with hw | hw
      · exact ⟨le_trans hw.1 hsa'.le, hw.2⟩
      · exact ⟨le_of_eq hw.1, hw.2⟩
    calc
      f s + d.law E = d.law (A s) + d.law E := by rw [hA s hs']
      _ = d.law (A s ∪ E) := (measure_union hd hm).symm
      _ ≤ d.law (A a) := measure_mono hsub
      _ = f a := hA a ha
  have hfa : f a ≠ ∞ := ENNReal.ofReal_ne_top
  exact p486MeasureCancel d hl E hfa hle

theorem p486Typical {p : Parameter} (d : Input p)
    (ht : 0 < d.horizon) (hr : 0 < d.rate)
    (hl : processLaw d) (hu : d.cdf d.upper = 1) :
    ∀ᵐ w ∂d.law, (∀ k, 0 < (w k).1) ∧
      (∀ k, (w k).2 ≤ d.upper) ∧ (w 0).1 ≠ p486Time d := by
  have hz := p486NoAtom d hl hu (p486Time d) (p486TimeBounds d ht).1
  have he : ∀ᵐ w ∂d.law,
      ¬ ((w 0).1 = p486Time d ∧ (w 0).2 ≤ d.upper) := by
    rw [ae_iff]
    simpa only [not_not] using hz
  filter_upwards [hl.2.2, p486UpperAE d hl hr hu, he] with w hw hv hn
  exact ⟨hw.1, hv, fun h => hn ⟨h, hv 0⟩⟩

theorem p486PostMeasurable (a b δ : ℝ) (n : ℕ) :
    Measurable (fun z : ℝ × (Fin n → Event) =>
      p486Post a b δ z.1 (List.ofFn z.2)) := by
  cases n with
  | zero =>
    simp only [List.ofFn_zero, p486Post]
    exact measurable_const
  | succ n =>
    have hm : Measurable
        (fun z : ℝ × (Fin (n + 1) → Event) => (z.2 0).1) := by
      have he : Measurable
          (fun z : ℝ × (Fin (n + 1) → Event) => z.2 0) :=
        (measurable_pi_apply (0 : Fin (n + 1)) :
          Measurable (fun u : Fin (n + 1) → Event => u 0)).comp measurable_snd
      exact he.fst
    have hs : MeasurableSet
        {z : ℝ × (Fin (n + 1) → Event) |
          (z.2 0).1 = a ∧ a < z.1} :=
      (hm (measurableSet_singleton a)).inter
        (measurable_fst (show MeasurableSet (Ioi a) from measurableSet_Ioi))
    simp only [List.ofFn_succ, p486Post]
    exact Measurable.ite hs measurable_const measurable_const

def p486Run {p : Parameter} (d : Input p) (w : WholeReference.Path)
    (n : ℕ) : List Event :=
  (List.range n).foldl
    (fun past k =>
      visit d.capacity (fun _ _ => d.upper + 1)
        (arrival w k) (w k).2 past) []

theorem p486ArrivalLower (w : WholeReference.Path)
    (hw : ∀ k, 0 < (w k).1) (n : ℕ) :
    (w 0).1 ≤ arrival w n := by
  induction n with
  | zero => simp [arrival]
  | succ n ih =>
    unfold arrival at ih ⊢
    rw [Finset.sum_range_succ]
    exact ih.trans (le_add_of_nonneg_right (hw (n + 1)).le)

theorem p486RunFacts {p : Parameter} (d : Input p) (w : WholeReference.Path)
    (hw : ∀ k, 0 < (w k).1) (hv : ∀ k, (w k).2 ≤ d.upper)
    (n : ℕ) :
    purchases (p486Run d w n) = [] ∧
    (∀ e ∈ p486Run d w n, (w 0).1 ≤ e.1) ∧
    ((n = 0 ∧ p486Run d w n = []) ∨
      ∃ e es, p486Run d w n = e :: es ∧ e.1 = (w 0).1) := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp [p486Run]
  | succ n ih =>
    have hlt : ¬ d.upper + 1 ≤ (w n).2 := by
      linarith [hv n]
    have hstep : p486Run d w (n + 1) =
        p486Run d w n ++ [(arrival w n, d.upper + 1, false)] := by
      unfold p486Run
      rw [List.range_succ, List.foldl_append]
      simp [visit, hlt]
    rw [hstep]
    refine ⟨?_, ?_, Or.inr ?_⟩
    · simpa [purchases, List.filter_append] using ih.1
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact ih.2.1 e he
      · subst e
        exact p486ArrivalLower w hw n
    · rcases ih.2.2 with h | ⟨e, es, he, he0⟩
      · obtain ⟨hn, hempty⟩ := h
        subst n
        rw [hempty]
        refine ⟨(arrival w 0, d.upper + 1, false), [], rfl, ?_⟩
        simp [arrival]
      · rw [he]
        exact ⟨e, es ++ [(arrival w n, d.upper + 1, false)], rfl, he0⟩

theorem p486HistoryFacts {p : Parameter} (d : Input p) (δ : ℝ)
    (w : WholeReference.Path)
    (hw : ∀ k, 0 < (w k).1) (hv : ∀ k, (w k).2 ≤ d.upper)
    (hn : (w 0).1 ≠ p486Time d) :
    sales d (p486Feedback d δ) w = [] ∧
    pathPrice d (p486Feedback d δ) w = (fun _ => d.upper + 1) ∧
    profit d (p486Feedback d δ) w = p486Net d := by
  have hf := p486RunFacts d w hw hv (visits d w)
  have hh : history d (p486Feedback d δ) w = p486Run d w (visits d w) := rfl
  have hs : sales d (p486Feedback d δ) w = [] := hf.1
  refine ⟨hs, ?_, ?_⟩
  · funext t
    unfold pathPrice
    rw [hh]
    by_cases hle : (w 0).1 ≤ t
    · rcases hf.2.2 with h | ⟨e, es, he, he0⟩
      · rw [h.2]
        rfl
      · rw [he]
        simp [List.filter_cons, p486Feedback, p486Post, he0, hle, hn]
    · have hnil :
          (p486Run d w (visits d w)).filter
            (fun e => decide (e.1 ≤ t)) = [] := by
        cases heq : (p486Run d w (visits d w)).filter
            (fun e => decide (e.1 ≤ t)) with
        | nil => rfl
        | cons e es =>
          have hem : e ∈ (p486Run d w (visits d w)).filter
              (fun v => decide (v.1 ≤ t)) := by
            rw [heq]
            simp
          have hmem := List.mem_filter.mp hem
          have het : e.1 ≤ t := by
            simpa using hmem.2
          exact (hle (le_trans (hf.2.1 e hmem.1) het)).elim
      rw [hnil]
      rfl
  · simp [profit, hs, revenueThrough, salesThrough, p486Net]

theorem p486ReferenceLift {p : Parameter} (d : Input p)
    (ht : 0 < d.horizon) (hc : 0 ≤ d.capacity) (hr : 0 < d.rate)
    (hl : processLaw d) (hu : d.cdf d.upper = 1) (δ : ℝ) :
    admissible d (p486Feedback d δ) ∧
    payoff d (p486Feedback d δ) = p486Value d ∧
    (∀ᵐ w ∂d.law,
      pathPrice d (p486Feedback d δ) w = (fun _ => d.upper + 1)) := by
  have hgood : ∀ᵐ w ∂d.law,
      sales d (p486Feedback d δ) w = [] ∧
      pathPrice d (p486Feedback d δ) w = (fun _ => d.upper + 1) ∧
      profit d (p486Feedback d δ) w = p486Net d := by
    filter_upwards [p486Typical d ht hr hl hu] with w hw
    exact p486HistoryFacts d δ w hw.1 hw.2.1 hw.2.2
  have hp : profit d (p486Feedback d δ) =ᵐ[d.law]
      (fun _ => p486Net d) := by
    filter_upwards [hgood] with w hw
    exact hw.2.2
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · exact aestronglyMeasurable_const.congr hp.symm
    · intro n
      exact ⟨p486PostMeasurable (p486Time d) (d.upper + 1) δ n,
        measurable_const⟩
    · filter_upwards [hgood] with w hw
      refine ⟨?_, ?_, ?_⟩
      · rw [hw.1]
        simpa using hc
      · intro t _
        rw [hw.2.1]
        exact continuousWithinAt_const
      · intro t _
        rw [hw.2.1]
        exact tendsto_const_nhds
  · have hpos :
        (fun w => ENNReal.ofReal (profit d (p486Feedback d δ) w)) =ᵐ[d.law]
          (fun _ => ENNReal.ofReal (p486Net d)) := by
      filter_upwards [hp] with w hw
      exact congrArg ENNReal.ofReal hw
    have hneg :
        (fun w => ENNReal.ofReal (-profit d (p486Feedback d δ) w)) =ᵐ[d.law]
          (fun _ => ENNReal.ofReal (-p486Net d)) := by
      filter_upwards [hp] with w hw
      exact congrArg (fun z : ℝ => ENNReal.ofReal (-z)) hw
    unfold payoff
    rw [lintegral_congr_ae hpos, lintegral_congr_ae hneg]
    simp only [lintegral_const, hl.1, mul_one, p486Value]
  · filter_upwards [hgood] with w hw
    exact hw.2.1

def p486Witness {p : Parameter} (d : Input p) : WholeReference.Path :=
  fun _ => (p486Time d, 0)

theorem p486WitnessArrivals {p : Parameter} (d : Input p) :
    arrival (p486Witness d) 0 = p486Time d ∧
    arrival (p486Witness d) 1 = p486Time d + p486Time d := by
  have h₀ : arrival (p486Witness d) 0 = p486Time d := by
    simp [arrival, p486Witness]
  refine ⟨h₀, ?_⟩
  unfold arrival
  rw [Finset.sum_range_succ]
  exact congrArg (fun x => x + p486Time d) h₀

theorem p486WitnessDomain {p : Parameter} (d : Input p)
    (ht : 0 < d.horizon) (hu : 0 < d.upper) :
    p486PathDomain d (p486Witness d) := by
  have hb := p486TimeBounds d ht
  refine ⟨?_, ⟨1, ?_⟩⟩
  · intro k
    exact ⟨hb.1, le_rfl, hu.le⟩
  · rw [(p486WitnessArrivals d).2]
    exact hb.2.2

theorem p486WitnessVisits {p : Parameter} (d : Input p)
    (ht : 0 < d.horizon) :
    visits d (p486Witness d) = 1 := by
  classical
  have hb := p486TimeBounds d ht
  have h₀ : ¬ d.horizon < arrival (p486Witness d) 0 := by
    rw [(p486WitnessArrivals d).1]
    exact not_lt.mpr hb.2.1.le
  have h₁ : d.horizon < arrival (p486Witness d) 1 := by
    rw [(p486WitnessArrivals d).2]
    exact hb.2.2
  have hex : ∃ k, d.horizon < arrival (p486Witness d) k := ⟨1, h₁⟩
  unfold visits
  rw [dif_pos hex]
  apply Nat.le_antisymm (Nat.find_min' hex h₁)
  apply Nat.succ_le_of_lt
  apply Nat.pos_of_ne_zero
  intro he
  have hspec := Nat.find_spec hex
  rw [he] at hspec
  exact h₀ hspec

-- 单次到达之后，无论隐藏报价和成交标志如何，公开历史的首个时间均为该到达时刻。
theorem p486WitnessPrice {p : Parameter} (d : Input p)
    (ht : 0 < d.horizon) (q : Policy) (t : ℝ) (hle : p486Time d ≤ t) :
    pathPrice d ⟨(p486Feedback d 1).post, q⟩ (p486Witness d) t =
      if p486Time d < t then d.upper + 1 + 1 else d.upper + 1 := by
  have hn := p486WitnessVisits d ht
  have ha := (p486WitnessArrivals d).1
  unfold pathPrice history
  rw [hn]
  have hrange : List.range 1 = [0] := rfl
  rw [hrange]
  simp [visit, ha, hle, p486Feedback, p486Post]

theorem p486NoRightLimit {p : Parameter} (d : Input p)
    (ht : 0 < d.horizon) (q : Policy) :
    ¬ ContinuousWithinAt
      (pathPrice d ⟨(p486Feedback d 1).post, q⟩ (p486Witness d))
      (Ici (p486Time d)) (p486Time d) := by
  let g := pathPrice d ⟨(p486Feedback d 1).post, q⟩ (p486Witness d)
  have hbase : g (p486Time d) = d.upper + 1 := by
    change pathPrice d ⟨(p486Feedback d 1).post, q⟩
      (p486Witness d) (p486Time d) = _
    rw [p486WitnessPrice d ht q _ le_rfl, if_neg (lt_irrefl _)]
  have hplus : Tendsto g (𝓝[>] (p486Time d)) (𝓝 (d.upper + 1 + 1)) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : Ioi (p486Time d) ∈ 𝓝[>] (p486Time d) :=
      self_mem_nhdsWithin
    filter_upwards [hmem] with t h
    have h' : p486Time d < t := h
    exact ((p486WitnessPrice d ht q t h'.le).trans (if_pos h')).symm
  intro hc
  change Tendsto g (𝓝[≥] (p486Time d)) (𝓝 (g (p486Time d))) at hc
  rw [hbase] at hc
  have hsub : Ioi (p486Time d) ⊆ Ici (p486Time d) := by
    intro x hx
    change p486Time d < x at hx
    change p486Time d ≤ x
    exact hx.le
  have hright : Tendsto g (𝓝[>] (p486Time d)) (𝓝 (d.upper + 1)) :=
    hc.mono_left (nhdsWithin_mono _ hsub)
  have he := tendsto_nhds_unique hright hplus
  linarith

theorem p486BadPlan {p : Parameter} (d : Input p)
    (ht : 0 < d.horizon) (hu : 0 < d.upper) :
    ¬ p486Every d (p486Feedback d 1).post := by
  intro h
  obtain ⟨q, hq⟩ := h (p486Witness d) (p486WitnessDomain d ht hu)
  have hb := p486TimeBounds d ht
  exact p486NoRightLimit d ht q (hq (p486Time d) ⟨hb.1.le, hb.2.1⟩)

theorem p486GoodPlan {p : Parameter} (d : Input p) :
    p486Every d (p486Feedback d 0).post := by
  intro w _
  refine ⟨fun _ _ => d.upper + 1, ?_⟩
  intro t _
  have hall : ∀ (s : ℝ) (l : List Event),
      (p486Feedback d 0).post s l = d.upper + 1 := by
    intro s l
    cases l <;> simp [p486Feedback, p486Post]
  have he : pathPrice d
      ⟨(p486Feedback d 0).post, fun _ _ => d.upper + 1⟩ w =
      (fun _ => d.upper + 1) := by
    funext s
    unfold pathPrice
    exact hall s _
  rw [he]
  exact continuousWithinAt_const

theorem p486AcceptedFacts {p : Parameter} (d : Input p)
    (hd : (model p).accepts d) :
    0 < d.horizon ∧ 0 < d.upper ∧
    ∀ δ : ℝ,
      PlanGraph.Reachable (model p) d (p486Feedback d δ).post (p486Value d) ∧
      (∀ᵐ w ∂d.law,
        pathPrice d (p486Feedback d δ) w = (fun _ => d.upper + 1)) := by
  change legal d at hd
  unfold legal at hd
  obtain ⟨ht, hc, hr, hu, hl, hf, _⟩ := hd
  have htop : d.cdf d.upper = 1 := (hf d.upper).2.2.2 le_rfl
  refine ⟨ht, hu, ?_⟩
  intro δ
  obtain ⟨ha, hv, hw⟩ := p486ReferenceLift d ht hc hr hl htop δ
  refine ⟨?_, hw⟩
  exact ⟨p486Feedback d δ, ha, rfl, hv⟩

theorem verified :
    ∀ p : WholeReference.Parameter,
      (∀ d : WholeReference.Input p,
        0 < d.horizon → 0 < d.upper →
        p486PathDomain d (p486Witness d) ∧
        visits d (p486Witness d) = 1 ∧
        p486Every d (p486Feedback d 0).post ∧
        ¬ p486Every d (p486Feedback d 1).post) ∧
      (∀ d : WholeReference.Input p, (WholeReference.model p).accepts d →
        PlanGraph.Reachable (WholeReference.model p) d
          (p486Feedback d 0).post (p486Value d) ∧
        PlanGraph.Reachable (WholeReference.model p) d
          (p486Feedback d 1).post (p486Value d) ∧
        (∀ᵐ w ∂d.law,
          pathPrice d (p486Feedback d 0) w =
            pathPrice d (p486Feedback d 1) w) ∧
        ¬ p486Every d (p486Feedback d 1).post) ∧
      (∀ m : ModelJudge.Model (WholeReference.Input p)
          (WholeReference.Plan p) (WholeReference.Value p),
        m.sense = ModelJudge.Sense.max →
        (∀ d, (WholeReference.model p).accepts d →
          ∀ x : m.Raw d, m.feasible d x → p486Every d (m.observe d x)) →
        (PlanGraph.Equivalent (WholeReference.model p) m ↔
          ¬ ∃ d, (WholeReference.model p).accepts d)) := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · intro d ht hu
    exact ⟨p486WitnessDomain d ht hu, p486WitnessVisits d ht,
      p486GoodPlan d, p486BadPlan d ht hu⟩
  · intro d hd
    obtain ⟨ht, hu, hf⟩ := p486AcceptedFacts d hd
    refine ⟨(hf 0).1, (hf 1).1, ?_, p486BadPlan d ht hu⟩
    filter_upwards [(hf 0).2, (hf 1).2] with w hw₀ hw₁
    exact hw₀.trans hw₁.symm
  · intro m hs hpoint
    constructor
    · intro he hex
      obtain ⟨d, hd⟩ := hex
      obtain ⟨ht, hu, hf⟩ := p486AcceptedFacts d hd
      have hr := (he.2 d hd (p486Feedback d 1).post (p486Value d)).mp
        (hf 1).1
      obtain ⟨x, hx, hplan, _⟩ := hr
      have hp := hpoint d hd x hx
      rw [hplan] at hp
      exact p486BadPlan d ht hu hp
    · intro hempty
      refine ⟨?_, ?_⟩
      · exact hs.symm
      · intro d hd
        exact (hempty ⟨d, hd⟩).elim

end
#check _root_.verified
#print axioms verified
