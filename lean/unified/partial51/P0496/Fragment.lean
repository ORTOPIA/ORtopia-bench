import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: in_alpha, in_mode, in_price, def_sig1, def_sig2, def_theta, def_q,
--      con_bayes_atom, con_bayes_off, con_seq1, con_seq2, con_nosep,
--      semi_pbar, semi_W, semi_post, semi_post_off
-- CLAIM: 在一般模式的合法先验 α=0，参考模型接受两家受限型均报 3、
--        不受限型均报 0、续期恒报 0、后验为集合 {3} 的示性函数的方案，
--        四项收益均为 0。任何排除这种完全揭示类型的定价的模型均与参考图不等价。
--        独立地，任何要求首期分布集中于不含 3 的价格域的模型亦与参考图不等价。
--        另证半分离模式 α=1/2、上端点 3/4 时，原稿两条后验条件在 1/4 处矛盾。
-- LINK: con_nosep 的必要片段采用同一可测价格集合准确识别双方类型，
--       且观察者后验也完全识别类型。原稿该约束为全局约束，没有排除端点先验。
--       即使零先验类型不实际出现，def_sig1 和参考模型仍要求其策略及最优性。
--       价格域结论单独适用于例如 P=[-1,2]，不假定公共陈述唯一确定了 P。
--       α=0 用于允许端点的一般模式，不充当十个内部混同先验之一。
--       半分离矛盾保留 semi_post 原写的全部正价格作用域，不据此推断混同分支不可行。
--       主结论直接比较实际参考模型的公开方案及原始四维收益，允许候选模型任意私有提升。

open WholeReference MeasureTheory Set

noncomputable def p496Plan : Strategies where
  first := fun _ c => Measure.dirac (if c then (3 : ℝ) else 0)
  second := fun _ _ _ _ => Measure.dirac (0 : ℝ)
  posterior := fun _ => ({3} : Set ℝ).indicator (fun _ => (1 : ℝ))

-- 一个足以完全区分类型的定价与信念片段。
def p496Revealing (s : Strategies) : Prop :=
  ∃ B : Set ℝ, MeasurableSet B ∧
    ∀ i : Firm,
      s.first i true B = 1 ∧
      s.first i false B = 0 ∧
      s.posterior (!i) = B.indicator (fun _ => (1 : ℝ))

-- 将 P 上的概率分布视为实数上的价格分布后，必须保留其在 P 上的总质量。
def p496PriceMass (P : Set ℝ) (s : Strategies) : Prop :=
  ∀ i : Firm, ∀ c : Short, s.first i c P = 1

theorem p496RevealingWitness : p496Revealing p496Plan := by
  refine ⟨{3}, measurableSet_singleton _, ?_⟩
  intro i
  refine ⟨?_, ?_, rfl⟩
  · simp [p496Plan, Measure.dirac_apply]
  · norm_num [p496Plan, Measure.dirac_apply, Set.indicator]

theorem p496OutsidePrice {P : Set ℝ} (hP : (3 : ℝ) ∉ P) :
    ¬ p496PriceMass P p496Plan := by
  intro h
  have hm := h false true
  change Measure.dirac (3 : ℝ) P = 1 at hm
  simp [Measure.dirac_apply, Set.indicator, hP] at hm

theorem p496ConcretePriceDomain :
    ¬ p496PriceMass (Icc (-1 : ℝ) 2) p496Plan := by
  apply p496OutsidePrice
  norm_num

theorem p496DiracIntegrable (f : ℝ → ℝ) (x : ℝ) :
    Integrable f (Measure.dirac x) := by
  refine (integrable_const (μ := Measure.dirac x) (f x)).congr ?_
  change ∀ᵐ y ∂Measure.dirac x, f x = f y
  rw [ae_iff]
  simp [Measure.dirac_apply, Set.indicator]

theorem p496Probability : probabilityStrategies p496Plan := by
  refine ⟨?_, ?_, ?_⟩
  · intro i c
    simp [p496Plan]
  · intro i p q w
    simp [p496Plan]
  · intro i w A _
    change Measurable (fun _ : ℝ × ℝ => Measure.dirac (0 : ℝ) A)
    exact measurable_const

theorem p496Bayes : consistent 0 p496Plan := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · change Measurable (({3} : Set ℝ).indicator (fun _ => (1 : ℝ)))
    exact measurable_const.indicator (measurableSet_singleton _)
  · intro p
    by_cases hp : p = 3 <;> simp [p496Plan, Set.indicator, hp]
  · intro A _
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    change (∫ q in A, p496Plan.posterior i q ∂Measure.dirac (0 : ℝ)) = 0
    have hzero : ∀ᵐ q ∂Measure.dirac (0 : ℝ), p496Plan.posterior i q = 0 := by
      rw [ae_iff]
      norm_num [Measure.dirac_apply, Set.indicator, p496Plan]
    calc
      _ = ∫ _q in A, (0 : ℝ) ∂Measure.dirac (0 : ℝ) := by
        apply integral_congr_ae
        exact ae_restrict_of_ae hzero
      _ = 0 := by simp

-- 报价 3 的企业不可能成为销售者，所以在任何相关历史中竞争者都确定仍有容量。
theorem p496Competition (i : Firm) (p q : ℝ) (w : Winner)
    (hw : supportHistory i p q w) :
    competition p496Plan i q w = 1 := by
  by_cases h : w = some (!i)
  · subst w
    have hq : q ≠ 3 := by
      intro he
      subst q
      cases i <;> norm_num [supportHistory, sale] at hw
    simp [competition, p496Plan, Set.indicator, hq]
  · simp [competition, h]

-- 同时覆盖负报价、零报价、正报价及高于支付意愿的报价。
theorem p496AgainstZero (v : ℝ) : sale v 0 * v ≤ 0 := by
  by_cases h : v > 1
  · simp [sale, h]
  by_cases k : v < 0
  · rw [sale, if_neg h, if_pos k, one_mul]
    exact k.le
  by_cases z : v = 0
  · subst v
    simp
  · simp [sale, h, k, z]

theorem p496Return (i : Firm) (p q : ℝ) (w : Winner) (v : ℝ) :
    returnAt p496Plan i p q w 1 v = v * sale v 0 := by
  simp [returnAt, p496Plan, integral_dirac]

theorem p496Second (i : Firm) (p q : ℝ) (w : Winner) (a : ℝ) :
    secondValue p496Plan i p q w a = 0 := by
  change (∫ v, returnAt p496Plan i p q w a v ∂Measure.dirac (0 : ℝ)) = 0
  rw [integral_dirac]
  simp [returnAt, monopoly]

theorem p496Continuation : continuationOptimal p496Plan := by
  intro i p q w hw
  simp only [p496Competition i p q w hw, p496Second]
  constructor
  · exact p496DiracIntegrable _ 0
  · intro v
    rw [p496Return, mul_comm]
    exact p496AgainstZero v

theorem p496After (i : Firm) (c t : Short) (p q : ℝ) (w : Winner) :
    afterSale p496Plan i c t p q w = 0 := by
  simp [afterSale, p496Second]

theorem p496TwoPeriods (i : Firm) (c t : Short) (p q : ℝ) :
    twoPeriods p496Plan i c t p q = sale p q * p := by
  simp [twoPeriods, p496After]

theorem p496First (i : Firm) (c : Short) (p : ℝ) :
    firstReturn 0 p496Plan i c p = sale p 0 * p := by
  simp only [firstReturn, zero_mul, zero_add, sub_zero, one_mul]
  change (∫ q, twoPeriods p496Plan i c false p q
    ∂Measure.dirac (0 : ℝ)) = sale p 0 * p
  rw [integral_dirac, p496TwoPeriods]

theorem p496Interim (i : Firm) (c : Short) :
    interim 0 p496Plan i c = 0 := by
  change (∫ p, firstReturn 0 p496Plan i c p
    ∂Measure.dirac (if c then (3 : ℝ) else 0)) = 0
  rw [integral_dirac, p496First]
  cases c <;> norm_num [sale]

theorem p496Initial : initialOptimal 0 p496Plan := by
  intro i c
  constructor
  · exact p496DiracIntegrable _ (if c then 3 else 0)
  · intro p
    constructor
    · intro t
      exact p496DiracIntegrable _ (if t then 3 else 0)
    · rw [p496First, p496Interim]
      exact p496AgainstZero p

theorem p496Feasible : (WholeReference.model ()).feasible 0 p496Plan := by
  refine ⟨p496Probability, p496Bayes, p496Continuation, ?_, p496Initial⟩
  intro i p q w b _ _
  exact p496DiracIntegrable _ 0

theorem p496ReferencePoint :
    (WholeReference.model ()).accepts 0 ∧
    PlanGraph.Reachable (WholeReference.model ()) 0 p496Plan
      (fun _ _ => (0 : ℝ)) := by
  refine ⟨⟨le_rfl, zero_le_one⟩, p496Plan, p496Feasible, rfl, ?_⟩
  funext i c
  exact p496Interim i c

-- 独立核查半分离解析片段。W 的定义域直接采用原稿指定的实分支定义域。
-- 每次求值显式保留定义域内的自变量见证，不将未定义的求值补成零。
def p496SemiFragment (P : Set ℝ) (a b : ℝ) : Prop :=
  ∃ (θ : ℝ → ℝ) (W : Ico ((-1 : ℝ) / Real.exp 1) 0 → ℝ),
    (∀ x, W x * Real.exp (W x) = x.val ∧ W x ≤ -1) ∧
    (∀ p ∈ P, 0 < p → p < b →
      ∃ x : Ico ((-1 : ℝ) / Real.exp 1) 0,
        x.val = -(2 * p) / (Real.exp 1 ^ 2 * b) ∧
        θ p = p / (-(W x))) ∧
    (∀ p ∈ P, p < a → θ p = 0)

theorem p496SemiConflict {P : Set ℝ} {a b p : ℝ}
    (hp : p ∈ P) (hp0 : 0 < p) (hpa : p < a) (hab : a < b) :
    ¬ p496SemiFragment P a b := by
  rintro ⟨θ, W, hW, hpost, hoff⟩
  obtain ⟨x, _, heq⟩ := hpost p hp hp0 (lt_trans hpa hab)
  have hw : W x < 0 :=
    lt_of_le_of_lt (hW x).2 (by norm_num)
  have hpos : 0 < θ p := by
    rw [heq]
    exact div_pos hp0 (neg_pos.mpr hw)
  exact (ne_of_gt hpos) (hoff p hp hpa)

theorem p496SemiConcrete :
    (WholeReference.model ()).accepts (1 / 2) ∧
    (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) ≤ 1 ∧
    ¬ p496SemiFragment (Icc (-1) 2) (1 / 2) (3 / 4) := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · change (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1
    norm_num
  · apply p496SemiConflict (p := (1 / 4 : ℝ)) <;> norm_num

-- 两个独立的充分排除理由。第一个只取 con_nosep 的必要后果，
-- 第二个只取指定价格域上的 def_sig1。候选的隐藏变量及收益函数完全任意。
theorem verified :
    ∀ m : ModelJudge.Model ℝ Strategies (Firm → Short → ℝ),
      ((∀ x : m.Raw 0, m.feasible 0 x →
          ¬ p496Revealing (m.observe 0 x)) ∨
        (∃ P : Set ℝ, (3 : ℝ) ∉ P ∧
          ∀ x : m.Raw 0, m.feasible 0 x →
            p496PriceMass P (m.observe 0 x))) →
      ¬ PlanGraph.Equivalent (WholeReference.model ()) m := by
  intro m hm hequiv
  obtain ⟨ha, hr⟩ := p496ReferencePoint
  obtain ⟨x, hx, hplan, _⟩ :=
    (hequiv.2 0 ha p496Plan (fun _ _ => (0 : ℝ))).mp hr
  rcases hm with hsep | ⟨P, hP, hmass⟩
  · apply hsep x hx
    rw [hplan]
    exact p496RevealingWitness
  · have h := hmass x hx
    rw [hplan] at h
    exact p496OutsidePrice hP h
#check _root_.verified
#print axioms verified
