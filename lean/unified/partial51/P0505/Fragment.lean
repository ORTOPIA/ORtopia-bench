import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- TYPE: necessary
-- IDS: f03,f04,f07,f09,f13–f16,f25–f31,f32–f43,f45–f49,f51,f59,f60,f64
-- CLAIM: 两类一阶到达率为 1/2、3/2，四项一阶服务率均为 1，六种间隔均取
-- 1/2、3/2。参考模型的渐近请求允许一个始终闲置、模式恒定的累计分配序列。
-- 其第 n+1 个系统的成本至少为 exp(-4)√(n+1)，联合图上的目标值为正无穷。
-- 对任何忠实保留 f42、f60 的模型，即使允许任意私有变量，该公开计划均无提升。
-- LINK: 使用实际 WholeReference.model 的渐近分支。显式选取外部策略谓词对零服务
-- 轨迹及单一 P 模式的解释，其余轨迹可使用任意外部规则。零服务没有抢占事件，
-- 单一模式满足 f48。原稿没有另给基本模式强制开始服务的完整派工规则。
-- 样本空间容纳六条无限离散流，证明对其上任意概率律成立，特别适用于独立公平
-- 二点间隔的公共输入。辅助序列可取常量。这里不另行构造独立乘积概率律。
-- 非负积分在无穷值处作实值全定义延拓，有限时就是通常的非负积分。
-- 此结论针对上述明确的外部规则解释，不断言所有可能补充的派工规则均允许闲置。
-- f60 在原稿中是对所给策略序列的显式约束，参考模型则把它放在极限证书中。

open Workload505 MeasureTheory Filter
open scoped ENNReal BigOperators Topology Classical

noncomputable section

abbrev Paths505 :=
  (Fin 2 → ℕ → ℕ) × (Fin 2 → Fin 2 → ℕ → ℕ)

abbrev Queue505 : FiniteReference.Parameter :=
  ⟨2, 2, Paths505⟩

def duration505 (a : ℕ → ℕ) (j : ℕ) : ℝ :=
  if a j = 0 then 1 / 2 else 3 / 2

def elapsed505 (a : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑ j in Finset.range m, duration505 a j

theorem elapsedBounds505 (a : ℕ → ℕ) (m : ℕ) :
    (m : ℝ) * (1 / 2) ≤ elapsed505 a m ∧
    elapsed505 a m ≤ (m : ℝ) * (3 / 2) := by
  constructor
  · calc
      (m : ℝ) * (1 / 2) =
          ∑ _j in Finset.range m, (1 : ℝ) / 2 := by
            simp [nsmul_eq_mul]
      _ ≤ elapsed505 a m := by
        unfold elapsed505
        apply Finset.sum_le_sum
        intro j _
        unfold duration505
        split <;> norm_num
  · calc
      elapsed505 a m ≤
          ∑ _j in Finset.range m, (3 : ℝ) / 2 := by
            unfold elapsed505
            apply Finset.sum_le_sum
            intro j _
            unfold duration505
            split <;> norm_num
      _ = (m : ℝ) * (3 / 2) := by
        simp [nsmul_eq_mul]

def count505 (a : ℕ → ℕ) (t : ℝ) : ℕ :=
  sSup {m : ℕ | elapsed505 a m ≤ t}

theorem countBounded505 (a : ℕ → ℕ) (t : ℝ) :
    BddAbove {m : ℕ | elapsed505 a m ≤ t} := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * t)
  refine ⟨k, ?_⟩
  intro m hm
  change elapsed505 a m ≤ t at hm
  have h : (m : ℝ) ≤ (k : ℝ) := by
    linarith [(elapsedBounds505 a m).1]
  exact_mod_cast h

theorem countLower505 (a : ℕ → ℕ) (t : ℝ) (m : ℕ)
    (h : (m : ℝ) * (3 / 2) ≤ t) :
    m ≤ count505 a t := by
  unfold count505
  exact le_csSup (countBounded505 a t)
    ((elapsedBounds505 a m).2.trans h)

theorem countZero505 (a : ℕ → ℕ) : count505 a 0 = 0 := by
  unfold count505
  apply le_antisymm _ (Nat.zero_le _)
  apply csSup_le
  · exact ⟨0, by simp [elapsed505]⟩
  · intro m hm
    change elapsed505 a m ≤ 0 at hm
    have h : (m : ℝ) ≤ 0 := by
      linarith [(elapsedBounds505 a m).1]
    exact_mod_cast h

theorem countUpper505 (a : ℕ → ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (count505 a t : ℝ) ≤ 2 * t := by
  have hn : {m : ℕ | elapsed505 a m ≤ t}.Nonempty :=
    ⟨0, by simpa [elapsed505] using ht⟩
  have hm : elapsed505 a (count505 a t) ≤ t :=
    Nat.sSup_mem hn (countBounded505 a t)
  linarith [(elapsedBounds505 a (count505 a t)).1]

-- 对非负函数使用 Lebesgue 下积分。仅在积分发散时需要实值接口的延拓。
def positiveIntegral505 {α : Type} [MeasurableSpace α]
    (μ : Measure α) (a : α) (g : α → ℝ) : ℝ :=
  if (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = ⊤ then
    max 0 (g a)
  else
    (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal

theorem positiveIntegralNonneg505 {α : Type} [MeasurableSpace α]
    (μ : Measure α) (a : α) (g : α → ℝ) :
    0 ≤ positiveIntegral505 μ a g := by
  unfold positiveIntegral505
  split
  · exact le_max_left _ _
  · exact ENNReal.toReal_nonneg

theorem positiveIntegralLower505 {α : Type} [MeasurableSpace α]
    (μ : Measure α) (a : α) (g : α → ℝ)
    (s : Set α) (hs : MeasurableSet s) (hm : μ s = 1)
    (ha : a ∈ s) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ x ∈ s, c ≤ g x) :
    c ≤ positiveIntegral505 μ a g := by
  have hb : ENNReal.ofReal c ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
    calc
      ENNReal.ofReal c =
          ∫⁻ _x in s, ENNReal.ofReal c ∂μ := by
            rw [lintegral_const,
              Measure.restrict_apply MeasurableSet.univ,
              Set.univ_inter, hm, mul_one]
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (g x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := μ) hs] with x hx
        exact ENNReal.ofReal_le_ofReal (hg x hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
        exact lintegral_mono' Measure.restrict_le_self le_rfl
  unfold positiveIntegral505
  split
  · exact (hg a ha).trans (le_max_right _ _)
  · rename_i hfin
    have h := ENNReal.toReal_mono hfin hb
    rw [ENNReal.toReal_ofReal hc] at h
    exact h

def rate505 (i : Fin 2) : ℝ :=
  if i = 0 then 1 / 2 else 3 / 2

def left505 : Mix Queue505 :=
  fun i k =>
    if i = 0 then
      if k = 0 then 0 else 1 / 2
    else
      if k = 0 then 1 else 1 / 2

def right505 : Mix Queue505 :=
  fun i k =>
    if i = 0 then
      if k = 0 then 1 / 2 else 0
    else
      if k = 0 then 1 / 2 else 1

def idle505 : FiniteReference.Plan Queue505 :=
  ⟨fun _ _ _ _ => 0⟩

def history505
    (A : Fin 2 → Paths505 → ℝ → ℤ)
    (D : Fin 2 → Fin 2 → Paths505 → ℝ → ℤ)
    (t : ℝ) : MeasurableSpace Paths505 :=
  ⨆ s : {r : ℝ // 0 ≤ r ∧ r ≤ t},
    (⨆ i : Fin 2,
      MeasurableSpace.comap (fun ω => A i ω s.val)
        (⊤ : MeasurableSpace ℤ)) ⊔
    (⨆ i : Fin 2, ⨆ k : Fin 2,
      MeasurableSpace.comap (fun ω => D i k ω s.val)
        (⊤ : MeasurableSpace ℤ))

def input505 (P : Measure Paths505) (n : ℕ) :
    FiniteReference.Input Queue505 where
  scale := n + 1
  discount := 1
  holding := fun _ => 1
  arrivals := fun i ω t =>
    (count505 (ω.1 i) (((n + 1 : ℕ) : ℝ) * rate505 i * t) : ℤ)
  potential := fun i k ω t =>
    (count505 (ω.2 i k) (((n + 1 : ℕ) : ℝ) * t) : ℤ)
  adapted := fun T A D =>
    ∀ t : ℝ, 0 ≤ t → ∀ i k,
      Measurable[history505 A D t] (fun ω => T i k ω t)
  integrateTo := fun t g => ∫ s in Set.Icc (0 : ℝ) t, g s
  integral := positiveIntegral505
    (volume.restrict (Set.Ici (0 : ℝ))) 3
  expect := positiveIntegral505 P default

def family505 (P : Measure Paths505) : Family Queue505 where
  queue := input505 P
  gamma := 1
  h := fun _ => 1
  arrival := rate505
  arrivalHat := fun _ => 0
  ca2 := fun _ => 1 / 4
  mu := fun _ _ => 1
  muHat := fun _ _ => 0
  cs2 := fun _ _ => 1 / 4
  lowEnd := left505
  highEnd := right505

theorem both505 (p : Fin 2 → Prop) :
    (∀ i, p i) ↔ p 0 ∧ p 1 := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2

theorem accepted505 (P : Measure Paths505) (n : ℕ) :
    (FiniteReference.model Queue505).accepts (input505 P n) := by
  constructor
  · exact ⟨Nat.succ_pos n, one_pos, rfl, rfl⟩
  · intro i
    refine ⟨one_pos, ?_⟩
    intro ω
    simp [input505, countZero505]

theorem segment505 (P : Measure Paths505) (x : Mix Queue505) :
    inSegment (family505 P) x ↔ full (family505 P) x := by
  have hf : full (family505 P) x ↔
      (∀ i k : Fin 2, 0 ≤ x i k) ∧
      (∀ i : Fin 2, x i 0 + x i 1 = rate505 i) ∧
      (∀ k : Fin 2, x 0 k + x 1 k = 1) := by
    simp only [full, family505, Queue505, Fin.sum_univ_two, one_mul]
  rw [hf]
  constructor
  · rintro ⟨r, ⟨hr, hr'⟩, hx⟩
    have ha := hx 0 0
    have hb := hx 0 1
    have hc := hx 1 0
    have hd := hx 1 1
    norm_num [family505, left505, right505, Queue505] at ha hb hc hd
    simp only [both505]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [rate505] <;> linarith
  · rintro ⟨hn, hr, hc⟩
    have ha := hr 0
    have hb := hr 1
    have hu := hc 0
    have hv := hc 1
    norm_num [rate505] at ha hb
    refine ⟨2 * x 0 0, ⟨?_, ?_⟩, ?_⟩
    · linarith [hn 0 0]
    · linarith [hn 0 1]
    · change ∀ i k : Fin 2, x i k =
        (1 - 2 * x 0 0) * left505 i k + 2 * x 0 0 * right505 i k
      simp only [both505]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        norm_num [left505, right505, Queue505] <;> linarith

theorem variance505 (P : Measure Paths505) (x : Mix Queue505)
    (hx : inSegment (family505 P) x) :
    variance (family505 P) x = 1 / 4 := by
  have hf := (segment505 P x).mp hx
  have ha := hf.2.1 0
  have hb := hf.2.1 1
  change (∑ k : Fin 2, (1 : ℝ) * x 0 k) = rate505 0 at ha
  change (∑ k : Fin 2, (1 : ℝ) * x 1 k) = rate505 1 at hb
  change (∑ i : Fin 2,
    (rate505 i * (1 / 4) +
      ∑ k : Fin 2, (1 : ℝ) * (1 / 4) * x i k) /
      (∑ _k : Fin 2, (1 : ℝ)) ^ 2) = 1 / 4
  norm_num [Fin.sum_univ_two, rate505] at ha hb ⊢
  linarith

theorem compatible505 (P : Measure Paths505) :
    compatible (family505 P) := by
  refine ⟨?_, ?_, ?_, segment505 P, ?_, ?_, ?_⟩
  · intro n
    exact ⟨accepted505 P n, rfl, rfl, rfl⟩
  · change ∀ i : Fin 2, 0 < rate505 i ∧ 0 < (1 : ℝ) / 4 ∧
      ∀ _k : Fin 2, 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) / 4 ∧ rate505 i ≠ 1
    norm_num [both505, rate505]
  · intro h
    have he := congrFun (congrFun h 0) 0
    norm_num [family505, left505, right505, Queue505] at he
  · intro x hx
    rw [variance505 P x hx]
    norm_num
  · intro i j k
    rfl
  · change (∑ i : Fin 2,
      rate505 i / (∑ _k : Fin 2, (1 : ℝ))) = 1
    norm_num [Fin.sum_univ_two, rate505]

theorem eligibleIdle505 (P : Measure Paths505) (n : ℕ) :
    eligible (family505 P) n idle505 := by
  refine ⟨accepted505 P n, ?_⟩
  change (FiniteReference.model Queue505).feasible (input505 P n) idle505
  refine ⟨?_, ⟨fun _ _ _ _ => 0, ?_⟩, ?_, ?_, ?_⟩
  · intro ω i k
    refine ⟨rfl, ?_⟩
    rintro s t ⟨_, hst⟩
    change (0 : ℝ) ≤ 0 ∧ 0 - 0 ≤ t - s
    exact ⟨le_rfl, by linarith⟩
  · intro ω k t _
    simp [idle505, input505]
  · intro ω k
    constructor
    · simp [idle505]
    · rintro s t ⟨_, hst⟩
      simpa [idle505] using hst
  · intro ω i
    constructor
    · simp [idle505, input505, countZero505]
    · intro t _
      simp only [idle505, input505, mul_zero, countZero505,
        Nat.cast_zero, Finset.sum_const_zero, sub_zero]
      exact Int.ofNat_nonneg _
  · intro t _ i k
    exact measurable_const

-- f45 的单一有效模式分支。漂移、方差相同，取有序的第一个端点。
def singleP505 (f : Family Queue505) : Prop :=
  priorityPair f 0 1 ∧
  drift f f.lowEnd ≤ drift f f.highEnd ∧
  variance f f.lowEnd ≤ variance f f.highEnd ∧
  ∃! k : Fin 2, 0 < f.lowEnd 0 k

theorem singleMode505 (P : Measure Paths505) :
    singleP505 (family505 P) := by
  have hl : inSegment (family505 P) (family505 P).lowEnd := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro i k
    simp
  have hh : inSegment (family505 P) (family505 P).highEnd := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    intro i k
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, Or.inr ⟨?_, by decide⟩⟩
    rfl
  · simp [drift, family505]
  · rw [variance505 P _ hl, variance505 P _ hh]
  · refine ⟨1, ?_, ?_⟩
    · norm_num [family505, left505, Queue505]
    · intro k hk
      fin_cases k
      · change (0 : ℝ) < 0 at hk
        exact (lt_irrefl _ hk).elim
      · rfl

-- 零累计服务轨迹可以由空的服务开始记录实现。
-- 此时 f49 对所有实际开始的服务逐项成立。
def emptyService505 (x : FiniteReference.Plan Queue505) : Prop :=
  ∀ i k ω (t : ℝ), 0 ≤ t → x.allocation i k ω t = 0

-- f48 情形 A 的模式过程取值始终为有效端点。
-- 对这里未用到的其他轨迹保留外部规则。
def rules505 (r : PolicyRules Queue505) : PolicyRules Queue505 where
  nonPreemptive := fun a x =>
    emptyService505 x ∨ r.nonPreemptive a x
  followsModeAtEpochs := fun f n k x =>
    (emptyService505 x ∧ k = threshold n ∧ singleP505 f ∧
      ∃ M : Paths505 → ℝ → Mix Queue505,
        ∀ ω t, 0 ≤ t → M ω t = f.lowEnd) ∨
    r.followsModeAtEpochs f n k x

def parameter505 (o : StochasticOps) (r : PolicyRules Queue505)
    (w : Basis) : WholeReference.Parameter :=
  ⟨Queue505, o, rules505 r, w⟩

theorem allowedIdle505 (P : Measure Paths505) (r : PolicyRules Queue505) :
    allowedSequence (family505 P) (rules505 r) (fun _ => idle505) := by
  have he : emptyService505 idle505 := by
    intro i k ω t _
    rfl
  intro n
  refine ⟨eligibleIdle505 P n, Or.inl he, Or.inl ?_⟩
  exact ⟨he, rfl, singleMode505 P, fun _ _ => left505,
    fun _ _ _ => rfl⟩

theorem allCostsNonneg505 (P : Measure Paths505) (n : ℕ)
    (y : FiniteReference.Plan Queue505) :
    0 ≤ scaledCost (family505 P) n y := by
  unfold scaledCost
  exact positiveIntegralNonneg505 P default _

def charge505 (n : ℕ) (ω : Paths505) (t : ℝ) : ℝ :=
  Real.exp (-1 * t) *
    (∑ i : Fin 2,
      (count505 (ω.1 i) (((n + 1 : ℕ) : ℝ) * rate505 i * t) : ℝ) /
        Real.sqrt ((n + 1 : ℕ) : ℝ))

theorem idleCost505 (P : Measure Paths505) (n : ℕ) :
    scaledCost (family505 P) n idle505 =
      positiveIntegral505 P default
        (fun ω => positiveIntegral505
          (volume.restrict (Set.Ici (0 : ℝ))) 3 (charge505 n ω)) := by
  simp [scaledCost, family505, FiniteReference.model, input505,
    idle505, countZero505, Queue505]
  apply congrArg (positiveIntegral505 P default)
  funext ω
  apply congrArg
    (positiveIntegral505 (volume.restrict (Set.Ici (0 : ℝ))) 3)
  funext t
  simp [charge505, Fin.sum_univ_two]

-- 在整个 [3,4] 上，一类到达的原始时钟至少走过 3(n+1)/2。
-- 每个间隔至多为 3/2，所以至少已经到达 n+1 人。
theorem chargeLower505 (n : ℕ) (ω : Paths505) (t : ℝ)
    (ht : t ∈ Set.Icc (3 : ℝ) 4) :
    Real.exp (-4) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ charge505 n ω t := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn
  have hclock :
      ((n + 1 : ℕ) : ℝ) * (3 / 2) ≤
        ((n + 1 : ℕ) : ℝ) * rate505 0 * t := by
    norm_num [rate505]
    nlinarith [ht.1]
  have hc := countLower505 (ω.1 0)
    (((n + 1 : ℕ) : ℝ) * rate505 0 * t) (n + 1) hclock
  have hfirst :
      Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        (count505 (ω.1 0)
          (((n + 1 : ℕ) : ℝ) * rate505 0 * t) : ℝ) /
            Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    apply (le_div_iff hp).mpr
    rw [← sq, Real.sq_sqrt hn.le]
    exact_mod_cast hc
  unfold charge505
  rw [Fin.sum_univ_two]
  apply mul_le_mul _ _ hp.le (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    linarith [ht.2]
  · exact hfirst.trans (le_add_of_nonneg_right (by positivity))

theorem timeMass505 :
    (volume.restrict (Set.Ici (0 : ℝ))) (Set.Icc 3 4) = 1 := by
  have hi : Set.Icc (3 : ℝ) 4 ∩ Set.Ici 0 = Set.Icc 3 4 := by
    ext t
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, show 0 ≤ t by linarith [h.1]⟩
  rw [Measure.restrict_apply measurableSet_Icc, hi, Real.volume_Icc]
  norm_num

theorem idleLower505 (P : Measure Paths505) [IsProbabilityMeasure P]
    (n : ℕ) :
    Real.exp (-4) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      scaledCost (family505 P) n idle505 := by
  rw [idleCost505]
  apply positiveIntegralLower505 P default _ Set.univ
    MeasurableSet.univ measure_univ (Set.mem_univ _) _ (by positivity)
  intro ω _
  exact positiveIntegralLower505
    (volume.restrict (Set.Ici (0 : ℝ))) 3 (charge505 n ω)
    (Set.Icc 3 4) measurableSet_Icc timeMass505
    (by norm_num) _ (by positivity) (chargeLower505 n ω)

theorem idleGrows505 (P : Measure Paths505) [IsProbabilityMeasure P]
    (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b < scaledCost (family505 P) n idle505 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b / Real.exp (-4)) ^ 2)
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  apply lt_of_lt_of_le _ (idleLower505 P n)
  have hcast : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_succ_of_le hn)
  rw [mul_comm, ← div_lt_iff (Real.exp_pos (-4))]
  apply lt_of_not_ge
  intro h
  have hs := mul_self_le_mul_self
    (Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)) h
  have he := Real.sq_sqrt
    (show 0 ≤ ((n + 1 : ℕ) : ℝ) by positivity)
  nlinarith

theorem idleUpperCost505 (P : Measure Paths505) [IsProbabilityMeasure P] :
    upperCost (family505 P) (fun _ => idle505) = ⊤ := by
  apply top_unique
  change (⊤ : ℝ≥0∞) ≤
    sInf {a : ℝ≥0∞ | ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (scaledCost (family505 P) n idle505) ≤ a}
  apply le_sInf
  intro a ha
  change ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (scaledCost (family505 P) n idle505) ≤ a at ha
  by_cases ht : a = ⊤
  · exact ht.ge
  · obtain ⟨n, hn, hg⟩ := (ha.and (idleGrows505 P a.toReal)).exists
    have hle := ENNReal.toReal_mono ht hn
    rw [ENNReal.toReal_ofReal (allCostsNonneg505 P n idle505)] at hle
    exact (not_lt_of_ge hle hg).elim

-- f42 的成本按共享有限系统计算。π、J、V 都允许是候选模型的私有提升。
-- f60 明确要求收敛到一个实数 V，不能仅保留扩展实数的上极限。
def fragment4260505 (p : WholeReference.Parameter)
    (m : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p)) : Prop :=
  ∀ (f : Family p.queue) (u : m.Raw ⟨.asymptotic f⟩),
    m.feasible ⟨.asymptotic f⟩ u →
    ∃ (π : ℕ → FiniteReference.Plan p.queue) (J : ℕ → ℝ) (V : ℝ),
      m.observe ⟨.asymptotic f⟩ u = ⟨.policies π⟩ ∧
      (∀ n, J n = scaledCost f n (π n)) ∧
      0 ≤ V ∧ Tendsto J atTop (𝓝 V)

theorem fragmentExcludesIdle505
    (P : Measure Paths505) [IsProbabilityMeasure P]
    (o : StochasticOps) (r : PolicyRules Queue505) (w : Basis)
    (m : ModelJudge.Model
      (WholeReference.Input (parameter505 o r w))
      (WholeReference.Plan (parameter505 o r w))
      (WholeReference.Value (parameter505 o r w)))
    (hm : fragment4260505 (parameter505 o r w) m)
    (v : WholeReference.Value (parameter505 o r w)) :
    ¬ PlanGraph.Reachable m
      ⟨.asymptotic (family505 P)⟩
      ⟨.policies (fun _ => idle505)⟩ v := by
  rintro ⟨u, hu, hobs, _⟩
  obtain ⟨π, J, V, hπ, hJ, _, hlim⟩ := hm (family505 P) u hu
  have he := congrArg WholeReference.Plan.decision (hπ.symm.trans hobs)
  change @WholeReference.Decision.policies (parameter505 o r w) π =
    @WholeReference.Decision.policies (parameter505 o r w)
      (fun _ => idle505) at he
  injection he with heq
  subst π
  have hsmall : ∀ᶠ n : ℕ in atTop, J n < V + 1 :=
    hlim.eventually (Iio_mem_nhds (show V < V + 1 by linarith))
  obtain ⟨n, hs, hg⟩ := (hsmall.and (idleGrows505 P (V + 1))).exists
  rw [hJ n] at hs
  exact lt_asymm hs hg

theorem verified :
    ∀ (P : Measure Paths505) [IsProbabilityMeasure P]
      (o : StochasticOps) (r : PolicyRules Queue505) (w : Basis),
    ModelJudge.Attains (WholeReference.model (parameter505 o r w))
      ⟨.asymptotic (family505 P)⟩
      ⟨.policies (fun _ => idle505)⟩
      ((⊤ : ℝ≥0∞) : EReal) ∧
    ∀ m : ModelJudge.Model
        (WholeReference.Input (parameter505 o r w))
        (WholeReference.Plan (parameter505 o r w))
        (WholeReference.Value (parameter505 o r w)),
      fragment4260505 (parameter505 o r w) m →
      ¬ PlanGraph.Equivalent
        (WholeReference.model (parameter505 o r w)) m := by
  intro P hP o r w
  have ha : ModelJudge.Attains
      (WholeReference.model (parameter505 o r w))
      ⟨.asymptotic (family505 P)⟩
      ⟨.policies (fun _ => idle505)⟩
      ((⊤ : ℝ≥0∞) : EReal) := by
    apply (WholeReference.attained_iff _ _ _).mpr
    refine ⟨⟨compatible505 P, ?_⟩, allowedIdle505 P r, ?_⟩
    · intro n y _
      exact allCostsNonneg505 P n y
    · change (upperCost (family505 P) (fun _ => idle505) : EReal) =
        ((⊤ : ℝ≥0∞) : EReal)
      rw [idleUpperCost505 P]
  refine ⟨ha, ?_⟩
  intro m hm he
  have hr := (he.2 ⟨.asymptotic (family505 P)⟩ ha.1
    ⟨.policies (fun _ => idle505)⟩ ((⊤ : ℝ≥0∞) : EReal)).mp ha.2
  exact fragmentExcludesIdle505 P o r w m hm _ hr

end
#check _root_.verified
#print axioms verified
