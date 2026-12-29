import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- TYPE: necessary
-- IDS: in_basic, in_unif, in_cases, in_N, def_G, def_W, def_Qpi, con_info, con_pibounds, def_pp
-- CLAIM: 取 q=1，λ=t=1，估值均匀于 [0,1]。参考模型接受累计路径 Π(s)=s-1
-- （非负时间上）及收入 some 0。原稿逐时要求同一确定性密度等于随机库存反馈，
-- 这使该路径不可能实现。任何满足此必要片段的模型均与实际参考模型不等价。
-- LINK: 该实例属于公开输入域，参考参数 0 表示售出一件后的库存为零。
-- 显式量化概率空间、泊松计数、库存、反馈及密度，仅保留原公式的必要部分。
-- in_N 只用半时刻零计数概率及计数单调性，con_info 甚至允许逐时各有概率零例外。
-- 若另设独立的在线概率变量而取消原式的密度等式，以下图结论不涵盖该改写。
-- 另独立证明 def_pp 在同一均匀分布上自相矛盾，图反例不依赖该辅助矛盾。

open MeasureTheory Set

noncomputable section

def p466Law : WholeReference.Law where
  rate := 1
  duration := 1
  lower := 0
  upper := some 1
  density := (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  quantile := fun a => some a

theorem p466Length (a b : ℝ) (hab : a ≤ b) :
    (∫ _x in Icc a b, (1 : ℝ)) = b - a := by
  rw [setIntegral_const]
  change (volume (Icc a b)).toReal * (1 : ℝ) = b - a
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_one]

theorem p466Support (x : ℝ) :
    WholeReference.support p466Law x ↔ x ∈ Icc (0 : ℝ) 1 := by
  change (0 ≤ x ∧ ∀ u : ℝ, some (1 : ℝ) = some u → x ≤ u) ↔
    0 ≤ x ∧ x ≤ 1
  constructor
  · intro h
    exact ⟨h.1, h.2 1 rfl⟩
  · intro h
    exact ⟨h.1, fun _ hu => h.2.trans (le_of_eq (Option.some.inj hu))⟩

theorem p466Cdf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    WholeReference.cdf p466Law x = x := by
  have hcap : Icc (0 : ℝ) 1 ∩ Iic x = Icc 0 x := by
    ext y
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩
  change (∫ y in Iic x,
    (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y) = x
  rw [integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, hcap,
    p466Length 0 x hx.1, sub_zero]

theorem p466Legal : WholeReference.legal p466Law := by
  refine ⟨zero_lt_one, zero_le_one, le_rfl, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, ?_⟩
  · intro u hu
    change some (1 : ℝ) = some u at hu
    have he : (1 : ℝ) = u := Option.some.inj hu
    subst u
    exact zero_lt_one
  · have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    change Integrable ((Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) volume
    exact (integrable_indicator_iff measurableSet_Icc).mpr hi
  · have hi : IntegrableOn (fun x : ℝ => x) (Icc 0 1) volume :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    have he :
        (fun x : ℝ => x * p466Law.density x) =
          (Icc (0 : ℝ) 1).indicator (fun x => x) := by
      funext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · simp only [p466Law, Set.indicator_of_mem hx, mul_one]
      · simp only [p466Law, Set.indicator_of_not_mem hx, mul_zero]
    rw [he]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hi
  · change (∫ x : ℝ,
      (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x) = 1
    rw [integral_indicator measurableSet_Icc,
      p466Length 0 1 zero_le_one, sub_zero]
  · intro x
    rw [p466Support x]
    constructor
    · intro hx
      simp only [p466Law, Set.indicator_of_mem hx]
      exact zero_lt_one
    · intro hx
      simp only [p466Law, Set.indicator_of_not_mem hx]
  · intro a ha
    refine ⟨by simp [p466Law], ?_⟩
    intro x
    change some a = some x ↔
      WholeReference.support p466Law x ∧ WholeReference.cdf p466Law x = a
    constructor
    · intro h
      have he : a = x := Option.some.inj h
      subst x
      exact ⟨(p466Support a).mpr ha, p466Cdf a ha⟩
    · rintro ⟨hs, hc⟩
      rw [p466Cdf x ((p466Support x).mp hs)] at hc
      exact congrArg some hc.symm

def p466Path : WholeReference.Path where
  cumulative := fun s => s - 1
  purchase := fun _ => 1

def p466Plan (s : ℝ) : ℝ :=
  if 0 ≤ s then s - 1 else 0

theorem p466Feasible :
    (WholeReference.model 0).feasible p466Law p466Path := by
  change BoundedPricing.pathOK 1 p466Path
  refine ⟨sub_self _, ?_, ?_, ?_⟩
  · change Measurable (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0)
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  · intro x _
    exact ⟨zero_le_one, le_rfl⟩
  · intro u v _ huv
    change v - 1 - (u - 1) = ∫ _x in Icc u v, (1 : ℝ)
    rw [p466Length u v huv]
    ring

theorem p466Revenue :
    (WholeReference.model 0).value p466Law p466Path = some 0 := by
  have he :
      (fun s : ℝ => WholeReference.term p466Law.rate
        (p466Path.cumulative s) (p466Path.purchase s)
        (p466Law.quantile (1 - p466Path.purchase s))
        (WholeReference.best p466Law 0 s)) =
        (fun _ : ℝ => some (0 : ℝ)) := by
    funext s
    simp [p466Law, p466Path, WholeReference.best, WholeReference.term]
  change WholeReference.income p466Law (WholeReference.best p466Law 0)
    1 p466Path = some 0
  unfold WholeReference.income
  rw [he]
  simp only [WholeReference.evaluate]
  split
  · change some (∫ _s in Icc (0 : ℝ) 1, (0 : ℝ)) = some 0
    simp
  · rename_i hbad
    exfalso
    apply hbad
    refine ⟨?_, ?_⟩
    · filter_upwards [] with s
      rfl
    · change IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) volume
      exact continuousOn_const.integrableOn_compact isCompact_Icc

theorem p466ReferencePoint :
    (WholeReference.model 0).accepts p466Law ∧
    PlanGraph.Reachable (WholeReference.model 0) p466Law p466Plan (some 0) := by
  exact ⟨p466Legal, p466Path, p466Feasible, rfl, p466Revenue⟩

-- 固定到达率为一，b k r 表示原反馈规则在该到达率处的截面。
def p466Use {Ω : Type} (b : ℕ → ℝ → ℝ)
    (Q : ℝ → Ω → ℕ) (w : Ω) (u : ℝ) : ℝ :=
  b (Q u w) (1 - u)

-- def_Qpi 的自然数库存等式写成库存加计数等于期初库存。
-- 计时积分是普通有限实积分，保留其可积性。
def p466Evolution {Ω : Type} (b : ℕ → ℝ → ℝ)
    (N Q : ℝ → Ω → ℕ) (w : Ω) : Prop :=
  (∀ u v : ℝ, 0 ≤ u → u ≤ v → N u w ≤ N v w) ∧
  ∀ s ∈ Icc (0 : ℝ) 1,
    IntegrableOn (p466Use b Q w) (Icc 0 s) volume ∧
    Q s w + N (∫ u in Icc 0 s, p466Use b Q w u) w = 1

-- 仅抽取必要等式，省去其余分布、反馈、适应性和最优性要求。
-- 时间参数 s 在 con_info 中严格沿用原稿，反馈的剩余时间为 1-s。
def p466Clauses {Ω : Type} [MeasurableSpace Ω] (plan : ℝ → ℝ) : Prop :=
  ∃ (μ : Measure Ω) (N Q : ℝ → Ω → ℕ)
    (b : ℕ → ℝ → ℝ) (rho : ℝ → ℝ),
    μ univ = 1 ∧
    (μ {w | N (1 / 2) w = 0}).toReal = Real.exp (-(1 / 2 : ℝ)) ∧
    (∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → 0 ≤ b k r) ∧
    (∀ r : ℝ, 0 ≤ r → b 0 r = 0) ∧
    (∀ s : ℝ, 0 ≤ s →
      plan s = plan 0 + ∫ u in Icc 0 s, rho u) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      plan s = -(∫ u in Icc s 1, rho u)) ∧
    (∀ᵐ w ∂μ, p466Evolution b N Q w) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      ∀ᵐ w ∂μ, rho s = p466Use b Q w s)

def p466Fragment (plan : ℝ → ℝ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), @p466Clauses Ω m plan

theorem p466IntegralEq {a b : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, f x = g x) :
    (∫ x in Icc a b, f x) = ∫ x in Icc a b, g x := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact h x hx

-- 从非负计时速率推导计时过程单调，不预设计数后的库存轨迹。
theorem p466ClockOrder {f : ℝ → ℝ} {u s : ℝ}
    (hus : u ≤ s) (hi : IntegrableOn f (Icc 0 s) volume)
    (hf : ∀ x ∈ Icc 0 s, 0 ≤ f x) :
    0 ≤ (∫ x in Icc 0 u, f x) ∧
    (∫ x in Icc 0 u, f x) ≤ ∫ x in Icc 0 s, f x := by
  have hsub : Icc (0 : ℝ) u ⊆ Icc 0 s :=
    fun _ hx => ⟨hx.1, hx.2.trans hus⟩
  have hb : ∀ x : ℝ, 0 ≤ (Icc 0 u).indicator f x ∧
      (Icc 0 u).indicator f x ≤ (Icc 0 s).indicator f x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) u
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
      exact ⟨hf x (hsub hx), le_rfl⟩
    · rw [Set.indicator_of_not_mem hx]
      by_cases hy : x ∈ Icc (0 : ℝ) s
      · rw [Set.indicator_of_mem hy]
        exact ⟨le_rfl, hf x hy⟩
      · rw [Set.indicator_of_not_mem hy]
        exact ⟨le_rfl, le_rfl⟩
  have hiu : Integrable ((Icc 0 u).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hi.mono_set hsub)
  have his : Integrable ((Icc 0 s).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hi
  have hn : 0 ≤ ∫ x, (Icc 0 u).indicator f x :=
    integral_nonneg (fun x => (hb x).1)
  have hm : (∫ x, (Icc 0 u).indicator f x) ≤
      ∫ x, (Icc 0 s).indicator f x :=
    integral_mono hiu his (fun x => (hb x).2)
  rw [integral_indicator measurableSet_Icc] at hn
  rw [integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc] at hm
  exact ⟨hn, hm⟩

-- 库存一时，若在 s 仍有库存，则此前每个时刻的库存均为一。
theorem p466Earlier {Ω : Type} {b : ℕ → ℝ → ℝ}
    {N Q : ℝ → Ω → ℕ} {w : Ω} {s u : ℝ}
    (hb : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → 0 ≤ b k r)
    (hw : p466Evolution b N Q w)
    (hq : Q s w ≠ 0)
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) s) :
    Q u w = 1 := by
  have hnonneg : ∀ x ∈ Icc (0 : ℝ) s, 0 ≤ p466Use b Q w x := by
    intro x hx
    exact hb (Q x w) (1 - x) (sub_nonneg.mpr (hx.2.trans hs.2))
  have hc := p466ClockOrder hu.2 (hw.2 s hs).1 hnonneg
  have hn := hw.1 _ _ hc.1 hc.2
  have he := (hw.2 s hs).2
  have he' := (hw.2 u ⟨hu.1, hu.2.trans hs.2⟩).2
  omega

-- 泊松零计数概率严格小于一，故每个满测度事件都含有半时刻已跳的样本。
theorem p466Pick {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℝ → Ω → ℕ}
    (hm : μ univ = 1)
    (hp : (μ {w | N (1 / 2) w = 0}).toReal =
      Real.exp (-(1 / 2 : ℝ)))
    (E : Ω → Prop) (hE : ∀ᵐ w ∂μ, E w) :
    ∃ w, E w ∧ N (1 / 2) w ≠ 0 := by
  by_contra h
  have hz : ∀ᵐ w ∂μ, N (1 / 2) w = 0 := by
    filter_upwards [hE] with w hw
    by_contra hn
    exact h ⟨w, hw, hn⟩
  have he : μ {w | N (1 / 2) w = 0} = μ univ := by
    apply measure_congr
    filter_upwards [hz] with w hw
    change (N (1 / 2) w = 0) = True
    exact propext (iff_true_intro hw)
  have hone : ENNReal.toReal 1 = 1 := by simp
  rw [he, hm, hone] at hp
  have hlt : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    calc
      Real.exp (-(1 / 2 : ℝ)) < Real.exp 0 :=
        Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  exact (ne_of_lt hlt) hp.symm

theorem p466Impossible : ¬ p466Fragment p466Plan := by
  rintro ⟨Ω, m, hc⟩
  letI : MeasurableSpace Ω := m
  obtain ⟨μ, N, Q, b, rho, hm, hp, hb, hb0, hg, hend, hdyn, hinfo⟩ := hc
  have hplan : ∀ s : ℝ, 0 ≤ s → p466Plan s = s - 1 := by
    intro s hs
    exact if_pos hs
  -- 若某个后半段时刻的密度非零，则该时刻几乎必然仍有库存。
  have hgap : ∀ s ∈ Icc (1 / 2 : ℝ) 1, rho s = 0 := by
    intro s hs
    have hs0 : s ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hs.1, hs.2⟩
    by_contra hne
    have hstock : ∀ᵐ w ∂μ, p466Evolution b N Q w ∧ Q s w ≠ 0 := by
      filter_upwards [hdyn, hinfo s hs0] with w hw he
      refine ⟨hw, ?_⟩
      intro hq
      apply hne
      unfold p466Use at he
      rw [hq, hb0 (1 - s) (sub_nonneg.mpr hs.2)] at he
      exact he
    obtain ⟨w, ⟨hw, hqw⟩, hnw⟩ := p466Pick hm hp _ hstock
    -- 各时刻可以选用不同的满测度样本，避免交换不可数全称量词。
    have hident : ∀ u ∈ Icc (0 : ℝ) s, p466Use b Q w u = rho u := by
      intro u hu
      have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs.2⟩
      obtain ⟨v, ⟨⟨hv, hqv⟩, he⟩, _⟩ :=
        p466Pick hm hp _ (hstock.and (hinfo u hu1))
      unfold p466Use at he ⊢
      rw [p466Earlier hb hv hqv hs0 hu] at he
      rw [p466Earlier hb hw hqw hs0 hu]
      exact he.symm
    -- 全购买累计路径迫使该样本的计时时刻恰好为 s。
    have hclock : (∫ u in Icc 0 s, p466Use b Q w u) = s := by
      rw [p466IntegralEq hident]
      have he := hg s hs0.1
      rw [hplan s hs0.1, hplan 0 le_rfl] at he
      linarith only [he]
    have hsum := (hw.2 s hs0).2
    rw [hclock] at hsum
    have hcount := hw.1 (1 / 2) s (by norm_num) hs.1
    omega
  -- 后半段密度恒零与原累计路径在该段增加二分之一直接矛盾。
  have htail : (∫ u in Icc (1 / 2 : ℝ) 1, rho u) = 0 := by
    rw [p466IntegralEq (g := fun _ => 0) hgap]
    simp
  have he := hend (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [htail, hplan (1 / 2) (by norm_num)] at he
  norm_num at he

-- 独立检查 in_unif 与 def_pp。允许所有非负价格的双向等式在 p=2、π=0 失败。
def p466PriceFragment : Prop :=
  ∃ F G : ℝ → ℝ,
    (∀ x : ℝ, 1 < x → F x = 1) ∧
    G 1 = 1 ∧
    ∀ a ∈ Icc (0 : ℝ) 1, ∀ p : ℝ, 0 ≤ p →
      (p = G (1 - a) ↔ a = 1 - F p)

theorem p466PriceContradiction : ¬ p466PriceFragment := by
  rintro ⟨F, G, hF, hG, hpp⟩
  have h := hpp 0 ⟨le_rfl, zero_le_one⟩ 2 (by norm_num)
  have hr : (0 : ℝ) = 1 - F 2 := by
    rw [hF 2 (by norm_num), sub_self]
  have he := h.mpr hr
  rw [sub_zero, hG] at he
  norm_num at he

-- 条件只要求原模型在此输入的每个可行提升满足已展开的原稿必要片段。
-- 不限制其私有变量类型、目标值实现或输入接受谓词。
theorem verified :
    ∀ M : ModelJudge.Model (WholeReference.Input 0)
      (WholeReference.Plan 0) (WholeReference.Value 0),
      (∀ x : M.Raw p466Law, M.feasible p466Law x →
        p466Fragment (M.observe p466Law x)) →
      ¬ PlanGraph.Equivalent (WholeReference.model 0) M := by
  intro M hfaithful hequiv
  have href := p466ReferencePoint
  obtain ⟨x, hx, hobs, _⟩ :=
    (hequiv.2 p466Law href.1 p466Plan (some 0)).mp href.2
  have h := hfaithful x hx
  rw [hobs] at h
  exact p466Impossible h

end
#check _root_.verified
#print axioms verified
