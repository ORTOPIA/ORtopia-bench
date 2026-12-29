import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: f_dims, f_hist, f_meas, f_int, f_range, f_res, f_link, f_Ydef, f_recur, f_compact, f_Z, f_integ, f_adm, f_exist, f_obj
-- CLAIM: 两阶段，第二阶段信息以概率 2^(-(n+1)) 取值 2^(n+1)，第二阶段单位费用为信息的绝对值。
-- 常值安排 (1,1) 在实际参考模型中可行且目标为正无穷，原稿的绝对可积约束排除其所有提升。
-- LINK: 固定两阶段允许范围均为 [0,1]，由两条资源规则同时实现，整数分量数为零，状态等式恒成立。
-- 初始安排固定为零。零策略满足业务规则和绝对可积要求，故见证不依赖原稿可行集为空。
-- 原稿第一阶段历史唯一，第二阶段历史由第二个信息坐标确定。下述片段保留两阶段历史决策的存在量词、
-- 与公开安排的几乎处处一致性、f_Z 的逐路径费用及 f_integ 的严格有限性。
-- 这是题面允许的完整联合分布，使用无限可数支持，不涉及抽样树。参考的有定义条件允许单侧无穷。
-- 对一切实现该必要片段的模型证明整张公开图不等价，不要求其内部变量类型或其他约束与参考相同。

open MeasureTheory WholeReference
open scoped BigOperators ENNReal

noncomputable section

abbrev par82 : Parameter :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 2⟩

abbrev World82 := Fin 2 → Fin 1 → ℝ

def weight82 (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * (1 / 2)

theorem weight82_pos (n : ℕ) : 0 < weight82 n := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  exact mul_pos (pow_pos h n) h

theorem weight82_sum :
    (∑' n : ℕ, ENNReal.ofReal (weight82 n)) = 1 := by
  have hg := hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hw : HasSum weight82 (((1 : ℝ) - 1 / 2)⁻¹ * (1 / 2)) :=
    hg.mul_right (1 / 2 : ℝ)
  have hs : (∑' n : ℕ, weight82 n) = 1 :=
    hw.tsum_eq.trans (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => (weight82_pos n).le) hw.summable, hs, ENNReal.ofReal_one]

def atom82 (n : ℕ) : World82 :=
  fun t _ => if t = 0 then 1 else (weight82 n)⁻¹

def law82 : Measure World82 :=
  Measure.sum (fun n : ℕ =>
    ENNReal.ofReal (weight82 n) • Measure.dirac (atom82 n))

theorem mass82 (U : Set World82) (hU : MeasurableSet U) :
    law82 U =
      ∑' n : ℕ, ENNReal.ofReal (weight82 n) * Measure.dirac (atom82 n) U := by
  simp only [law82, Measure.sum_apply _ hU, Measure.smul_apply, smul_eq_mul]

theorem probability82 : IsProbabilityMeasure law82 := by
  constructor
  rw [mass82 Set.univ MeasurableSet.univ]
  simpa [Measure.dirac_apply] using weight82_sum

theorem coordinate82 (t : Fin 2) (i : Fin 1) :
    Continuous (fun ω : World82 => ω t i) := by
  have h₁ : Continuous (fun ω : World82 => ω t) := continuous_apply t
  have h₂ : Continuous (fun v : Fin 1 → ℝ => v i) := continuous_apply i
  exact h₂.comp h₁

theorem first_null82 (i : Fin 1) :
    law82 {ω : World82 | ω 0 i = 1}ᶜ = 0 := by
  have hc : IsClosed {ω : World82 | ω 0 i = 1} :=
    isClosed_eq (coordinate82 0 i) continuous_const
  rw [mass82 _ hc.isOpen_compl.measurableSet]
  have hz (n : ℕ) :
      Measure.dirac (atom82 n) {ω : World82 | ω 0 i = 1}ᶜ = 0 := by
    have hn : atom82 n ∉ {ω : World82 | ω 0 i = 1}ᶜ := by
      simp [atom82]
    rw [Measure.dirac_apply, Set.indicator_of_not_mem hn]
  simp [hz]

def data82 : Input par82 where
  law := law82
  support := {ω | ∀ U : Set World82, IsOpen U → ω ∈ U → law82 U ≠ 0}
  cost := fun t ω _ => if t = 0 then 0 else |ω t 0|
  rhs := fun _ _ _ => 0
  minimum := fun _ _ r => if r = 0 then 0 else -1
  stateMatrix := fun _ _ _ _ => 0
  previousMatrix := fun _ _ _ _ _ => 0
  resourceMatrix := fun _ _ r _ => if r = 0 then 1 else -1

theorem first_support82 (ω : World82) (hω : ω ∈ data82.support)
    (i : Fin 1) : ω 0 i = 1 := by
  change ∀ U : Set World82, IsOpen U → ω ∈ U → law82 U ≠ 0 at hω
  have hc : IsClosed {v : World82 | v 0 i = 1} :=
    isClosed_eq (coordinate82 0 i) continuous_const
  by_contra hn
  exact hω _ hc.isOpen_compl hn (first_null82 i)

theorem measurable82 : measurableData data82 := by
  intro t
  constructor
  · intro i
    change Measurable (fun ω : World82 =>
      if t = 0 then (0 : ℝ) else |(if t ≤ t then ω t 0 else 0)|)
    by_cases ht : t = 0
    · simp only [if_pos ht]
      exact measurable_const
    · simp only [if_neg ht, if_pos (le_refl t)]
      exact (coordinate82 t 0).abs.measurable
  · simp only [data82]
    exact ⟨fun _ => ⟨measurable_const, fun _ => measurable_const⟩,
      fun _ _ _ _ => measurable_const,
      fun _ => ⟨measurable_const, fun _ => measurable_const⟩⟩

-- 原稿独立输入 X_t 取常值闭区间。这里明确证明它与本例的资源规则恰好一致。

def box82 : Set (Fin 1 → ℝ) :=
  (fun a : ℝ => fun _ : Fin 1 => a) '' Set.Icc 0 1

theorem box82_compact : IsCompact box82 := by
  have hc : Continuous (fun a : ℝ => fun _ : Fin 1 => a) :=
    continuous_pi (fun _ => continuous_id)
  exact isCompact_Icc.image hc

theorem local82 (t : T par82) (ω : World82) :
    localSet data82 t ω = box82 := by
  apply Set.ext
  intro v
  change
    ((∀ i : Fin 1, i.val < 0 → ∃ z : ℤ, v i = (z : ℝ)) ∧
      ∀ r : Fin 2, (if r = 0 then (0 : ℝ) else -1) ≤
        ∑ i : Fin 1, (if r = 0 then (1 : ℝ) else -1) * v i) ↔
      v ∈ box82
  simp only [Fin.sum_univ_one]
  constructor
  · intro h
    refine ⟨v 0, ⟨?_, ?_⟩, ?_⟩
    · simpa using h.2 0
    · have hn : (1 : Fin 2) ≠ 0 := by decide
      simpa [hn] using h.2 1
    · funext i
      exact congrArg v (Subsingleton.elim 0 i)
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    refine ⟨fun i hi => (Nat.not_lt_zero i.val hi).elim, ?_⟩
    intro r
    by_cases hr : r = 0
    · simpa [hr] using ha
    · simpa [hr] using hb

-- 任意过去安排均可延续，因而也覆盖 f_Ydef 所生成的所有过去取值。

theorem stage82 (ω : World82) (y : (s : T par82) → D par82 s)
    (t : T par82) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    stage data82 ω y t (fun _ => a) := by
  constructor
  · rw [local82]
    exact ⟨a, ha, rfl⟩
  · intro r
    simp [data82]

theorem accepted82 : (WholeReference.model par82).accepts data82 := by
  letI : IsProbabilityMeasure data82.law := probability82
  refine ⟨probability82, rfl, fun _ => Nat.zero_le _, measurable82,
    fun _ => Iff.rfl, first_support82, ?_, ?_⟩
  · intro t
    constructor
    · apply Filter.eventually_of_forall
      intro ω
      rw [local82]
      exact box82_compact
    · simp only [local82]
      exact integrable_const _
  · intro ω _ t y _
    exact ⟨fun _ => 0, stage82 ω y t 0 ⟨le_rfl, zero_le_one⟩⟩

def plan82 (a : ℝ) : Plan par82 where
  action := fun _ _ _ => a

theorem policy82 (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    feasiblePolicy data82 (plan82 a) := by
  constructor
  · intro t
    refine ⟨fun _ => rfl, ?_⟩
    intro i
    change Measurable (fun _ : World82 => a)
    exact measurable_const
  · apply Filter.eventually_of_forall
    intro ω t
    exact stage82 ω (fun _ _ => a) t a ha

theorem total82 (a : ℝ) (ω : World82) :
    total data82 (plan82 a) ω = |ω 1 0| * a := by
  change
    (∑ t : Fin 2, ∑ _i : Fin 1,
      (if t = 0 then (0 : ℝ) else |past (p := par82) t ω t 0|) * a) =
      |ω 1 0| * a
  have hn : (1 : Fin 2) ≠ 0 := by decide
  simp [Fin.sum_univ_two, Fin.sum_univ_one, past, hn]

-- 每个原子对常值安排一的正部积分贡献恰为一。

theorem atom_contribution82 (n : ℕ) :
    ENNReal.ofReal (weight82 n) * ENNReal.ofReal |atom82 n 1 0| = 1 := by
  have hp := weight82_pos n
  have hn : (1 : Fin 2) ≠ 0 := by decide
  have he : atom82 n 1 0 = (weight82 n)⁻¹ := by
    simp [atom82, hn]
  rw [he, abs_of_pos (inv_pos.mpr hp), ← ENNReal.ofReal_mul hp.le,
    ← div_eq_mul_inv, div_self hp.ne', ENNReal.ofReal_one]

theorem infinite_sum82 : (∑' _n : ℕ, (1 : ℝ≥0∞)) = ⊤ := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑' _n : ℕ, (1 : ℝ≥0∞)).toReal)
  have hle :
      (∑ _i in Finset.range n, (1 : ℝ≥0∞)) ≤
        ∑' _i : ℕ, (1 : ℝ≥0∞) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact le_iSup (fun k : ℕ => ∑ _i in Finset.range k, (1 : ℝ≥0∞)) n
  have hr := ENNReal.toReal_mono h hle
  exact (not_le_of_gt hn) (by simpa [nsmul_eq_mul] using hr)

theorem infinite_cost82 :
    (∫⁻ ω : World82, ENNReal.ofReal |ω 1 0| ∂law82) = ⊤ := by
  unfold law82
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    atom_contribution82]
  exact infinite_sum82

theorem positive82 :
    SignedIntegral.pos data82.law (total data82 (plan82 1)) = ⊤ := by
  change (∫⁻ ω : World82,
    ENNReal.ofReal (total data82 (plan82 1) ω) ∂law82) = ⊤
  simp only [total82, mul_one]
  exact infinite_cost82

theorem negative82 :
    SignedIntegral.neg data82.law (total data82 (plan82 1)) = 0 := by
  have hz (ω : World82) :
      ENNReal.ofReal (-total data82 (plan82 1) ω) = 0 := by
    rw [total82, mul_one]
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (abs_nonneg _))
  simp [SignedIntegral.neg, hz]

theorem reference_point82 :
    PlanGraph.Reachable (WholeReference.model par82) data82
      (plan82 1) (⊤ : EReal) := by
  refine ⟨plan82 1, ?_, rfl, ?_⟩
  · change feasiblePolicy data82 (plan82 1) ∧
      SignedIntegral.defined data82.law (total data82 (plan82 1))
    refine ⟨policy82 1 ⟨zero_le_one, le_rfl⟩, Or.inr ?_⟩
    rw [negative82]
    exact ENNReal.zero_ne_top
  · change SignedIntegral.integral data82.law (total data82 (plan82 1)) =
      (⊤ : EReal)
    simp [SignedIntegral.integral, positive82, negative82,
      SignedIntegral.difference]

-- 原稿的必要片段。u 为唯一第一阶段历史的安排，v 为第二阶段历史安排。
-- 第二阶段历史 (1,r) 用 r 参数化。允许内部安排仅几乎处处等于公开安排，
-- 因而下述排除证明也适用于具有额外隐藏变量或更强逐点一致性要求的实现。
-- 费用公式保留第一阶段零费用项，绝对可积性直接写成非负积分严格小于无穷。

def fragment82 (x : Plan par82) : Prop :=
  ∃ (u : ℝ) (v : ℝ → ℝ),
    Measurable v ∧
    (∀ᵐ ω : World82 ∂law82,
      u = x.action 0 (past (p := par82) 0 ω) 0 ∧
      v (ω 1 0) = x.action 1 (past (p := par82) 1 ω) 0) ∧
    (∫⁻ ω : World82,
      ENNReal.ofReal (abs (0 * u + |ω 1 0| * v (ω 1 0))) ∂law82) < ⊤

-- 零策略给出共同业务约束、独立允许范围和原稿可积性约束的同时实现。

theorem zero_witness82 :
    feasiblePolicy data82 (plan82 0) ∧
    (∀ t : T par82, ∀ ω : World82, (plan82 0).action t ω ∈ box82) ∧
    fragment82 (plan82 0) := by
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨policy82 0 hz, ?_, ?_⟩
  · intro t ω
    exact ⟨0, hz, rfl⟩
  · refine ⟨0, fun _ => 0, measurable_const, ?_, ?_⟩
    · exact Filter.eventually_of_forall (fun _ => ⟨rfl, rfl⟩)
    · simp

-- 对任意隐藏历史策略使用几乎处处相等的积分守恒，排除全部可能的提升。

theorem no_fragment82 : ¬ fragment82 (plan82 1) := by
  rintro ⟨u, v, _, hagree, hfinite⟩
  have he :
      (∫⁻ ω : World82,
        ENNReal.ofReal (abs (0 * u + |ω 1 0| * v (ω 1 0))) ∂law82) =
      (∫⁻ ω : World82, ENNReal.ofReal |ω 1 0| ∂law82) := by
    apply lintegral_congr_ae
    refine hagree.mono ?_
    intro ω hω
    have hv : v (ω 1 0) = 1 := hω.2
    simp [hv]
  rw [he, infinite_cost82] at hfinite
  exact (lt_irrefl _) hfinite

theorem verified :
    (WholeReference.model par82).accepts data82 ∧
    PlanGraph.Reachable (WholeReference.model par82) data82
      (plan82 1) (⊤ : EReal) ∧
    (feasiblePolicy data82 (plan82 0) ∧
      (∀ t : T par82, ∀ ω : World82, (plan82 0).action t ω ∈ box82) ∧
      fragment82 (plan82 0)) ∧
    ∀ m : ModelJudge.Model (Input par82) (Plan par82) (Value par82),
      (∀ r : m.Raw data82, m.feasible data82 r →
        fragment82 (m.observe data82 r)) →
      (∀ w : Value par82, ¬ PlanGraph.Reachable m data82 (plan82 1) w) ∧
      ¬ PlanGraph.Equivalent (WholeReference.model par82) m := by
  refine ⟨accepted82, reference_point82, zero_witness82, ?_⟩
  intro m hm
  have hexclude :
      ∀ w : Value par82, ¬ PlanGraph.Reachable m data82 (plan82 1) w := by
    intro w
    rintro ⟨r, hr, hp, _⟩
    have hf := hm r hr
    rw [hp] at hf
    exact no_fragment82 hf
  refine ⟨hexclude, ?_⟩
  intro hequiv
  exact hexclude (⊤ : EReal)
    ((hequiv.2 data82 accepted82 (plan82 1) (⊤ : EReal)).mp
      reference_point82)

end
#check _root_.verified
#print axioms verified
