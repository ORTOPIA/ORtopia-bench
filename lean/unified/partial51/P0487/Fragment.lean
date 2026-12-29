import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: in_T, in_Y, in_B, def_P, in_mu, in_W, def_lam, in_lam_props, def_G, con_no_relax
-- CLAIM: 取 T=Y=1，B=0，价格区间 [-2,-1]，支付意愿以相同概率取 0 和 1。
-- 参考模型接受该输入，恒报 -1 的公开策略可行且目标值为 0。
-- 原稿 def_G 在正库存状态强制 G₁(1)=-1，与 G_t 声明的非负值域矛盾。
-- 因而任何可行提升必须满足该原稿片段的模型都不与实际参考模型图等价。
-- LINK: 该输入属于公开问题允许的有界负价格、非退化离散分布情形。
-- 直接形式化 def_lam、def_G 的终端等式及其 t=1,y=1 的上确界等式，
-- 并存在量化销售概率函数和收入价值函数，保留 G_t 的非负值域要求。
-- 不使用零库存递推、均匀分布专属树约束或任何额外的并列选择假设。
-- 矛盾对所有确定性选择函数均成立，且不依赖原稿其他辅助变量的取值。

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

def p487Par : WholeReference.Parameter := ⟨1⟩

def p487Law {α : Type} [MeasurableSpace α] (x y : α) : Measure α :=
  ENNReal.ofReal ((1 : ℝ) / 2) • Measure.dirac x +
  ENNReal.ofReal ((1 : ℝ) / 2) • Measure.dirac y

theorem p487LawFull {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x y : α} {s : Set α}
    (hx : x ∈ s) (hy : y ∈ s) : p487Law x y s = 1 := by
  simp only [p487Law, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hy,
    Pi.one_apply, mul_one]
  have hh : 0 ≤ (1 : ℝ) / 2 := by norm_num
  rw [← ENNReal.ofReal_add hh hh,
    show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]

theorem p487Probability {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x y : α) :
    IsProbabilityMeasure (p487Law x y) := by
  exact ⟨p487LawFull (Set.mem_univ x) (Set.mem_univ y)⟩

def p487Data : WholeReference.Input p487Par where
  units := 1
  debt := 0
  minimum := -2
  maximum := some (-1)
  single := p487Law (0 : ℝ) 1
  joint := p487Law (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1)
  finalInventory := fun n p w => n - (if p ≤ w then 1 else 0)

def p487Plan : WholeReference.Plan p487Par where
  price := fun _ _ => -1

theorem p487Tail {p : ℝ} (hp : p ≤ -1) :
    p487Data.single (Set.Ici p) = 1 := by
  change p487Law (0 : ℝ) 1 (Set.Ici p) = 1
  apply p487LawFull
  · exact le_trans hp (by norm_num : (-1 : ℝ) ≤ 0)
  · exact le_trans hp (by norm_num : (-1 : ℝ) ≤ 1)

theorem p487AtomRectangle (r : ℝ) (H : Fin 1 → Set ℝ) :
    Measure.dirac (fun _ : Fin 1 => r)
      {w : Fin 1 → ℝ | ∀ i, w i ∈ H i} =
    Measure.dirac r (H 0) := by
  have hall : (∀ i : Fin 1, r ∈ H i) ↔ r ∈ H 0 := by
    constructor
    · exact fun h => h 0
    · intro h i
      rw [Subsingleton.elim i 0]
      exact h
  simp only [Measure.dirac_apply, Set.indicator, Set.mem_setOf_eq,
    hall, Pi.one_apply]

theorem p487Rectangle (H : Fin 1 → Set ℝ) :
    p487Law (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1)
      {w : Fin 1 → ℝ | ∀ i, w i ∈ H i} =
    ∏ i, p487Law (0 : ℝ) 1 (H i) := by
  rw [Fin.prod_univ_one]
  simp only [p487Law, Measure.add_apply, Measure.smul_apply,
    p487AtomRectangle]

theorem p487Accepted :
    (WholeReference.model p487Par).accepts p487Data := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, True.intro⟩, ?_, ?_⟩
  · exact Nat.zero_lt_succ 0
  · intro b hb
    change some (-1 : ℝ) = some b at hb
    change (-2 : ℝ) ≤ b
    rw [← Option.some.inj hb]
    norm_num
  · exact p487Probability (0 : ℝ) 1
  · exact p487Probability (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1)
  · intro z _ hz
    have h : z < -1 := hz (-1) rfl
    change 0 < p487Data.single (Set.Ici z)
    rw [p487Tail h.le]
    exact zero_lt_one
  · intro H _
    exact p487Rectangle H
  · exact Nat.zero_lt_succ 0
  · exact le_rfl

theorem p487Feasible :
    (WholeReference.model p487Par).feasible p487Data p487Plan := by
  intro t
  constructor
  · exact measurable_const
  · intro w
    change (-2 : ℝ) ≤ -1 ∧
      ∀ b : ℝ, some (-1 : ℝ) = some b → (-1 : ℝ) ≤ b
    refine ⟨by norm_num, ?_⟩
    intro b hb
    exact le_of_eq (Option.some.inj hb)

theorem p487ZeroIntegral {α : Type} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) (hf : ∀ a, f a = 0) :
    (∫⁻ a, f a ∂μ) = 0 := by
  have he : f = fun _ : α => (0 : ℝ≥0∞) := funext hf
  simp [he]

-- 参考模型的最后一期采用 finalSale，故两个时间分支均扣减需求指示量。
theorem p487RevenueTerm (P : Prop) [Decidable P] (n k : ℕ) :
    (-1 : ℝ) * ((n : ℝ) -
      ((if P then n - k else n - k : ℕ) : ℝ)) ≤ 0 := by
  have h : (if P then n - k else n - k) ≤ n := by
    split <;> exact Nat.sub_le _ _
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (sub_nonneg.mpr (Nat.cast_le.mpr h))

theorem p487Value :
    (WholeReference.model p487Par).value p487Data p487Plan = 0 := by
  refine p487ZeroIntegral p487Data.joint _ ?_
  intro w
  refine ENNReal.ofReal_eq_zero.mpr ?_
  refine max_le le_rfl ?_
  refine sub_nonpos.mpr ?_
  refine Finset.sum_nonpos ?_
  intro t _
  exact p487RevenueTerm (t.val + 1 < 1) _
    (if (-1 : ℝ) ≤ w t then 1 else 0)

theorem p487ReferencePoint :
    PlanGraph.Reachable (WholeReference.model p487Par)
      p487Data p487Plan 0 := by
  exact ⟨p487Plan, p487Feasible, rfl, p487Value⟩

-- 以下为固定公开输入上原稿收入价值递推的必要片段。
def p487Prices : Set ℝ := Set.Icc (-2) (-1)

def p487RevenueAction (lam : ℝ → ℝ) (G : ℕ → ℕ → ℝ) (p : ℝ) : ℝ :=
  lam p * (p + G 2 (1 - 1)) + (1 - lam p) * G 2 1

-- 用 IsLUB 表示实数上确界，保留整个连续价格区间。
def p487Fragment : Prop :=
  ∃ (lam : ℝ → ℝ) (G : ℕ → ℕ → ℝ),
    (∀ p ∈ p487Prices, lam p = (p487Data.single (Set.Ici p)).toReal) ∧
    (∀ y : ℕ, G 2 y = 0) ∧
    IsLUB (p487RevenueAction lam G '' p487Prices) (G 1 1) ∧
    0 ≤ G 1 1

-- 直接求出原稿 def_G 在该正库存状态的精确上确界。
theorem p487ForcedRevenue (lam : ℝ → ℝ) (G : ℕ → ℕ → ℝ)
    (hlam : ∀ p ∈ p487Prices,
      lam p = (p487Data.single (Set.Ici p)).toReal)
    (ht : ∀ y : ℕ, G 2 y = 0)
    (hs : IsLUB (p487RevenueAction lam G '' p487Prices) (G 1 1)) :
    G 1 1 = -1 := by
  have heval : ∀ p ∈ p487Prices, p487RevenueAction lam G p = p := by
    intro p hp
    have hprob : lam p = 1 := by
      rw [hlam p hp, p487Tail hp.2, ← ENNReal.ofReal_one,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1)]
    simp [p487RevenueAction, hprob, ht]
  have hend : (-1 : ℝ) ∈ p487Prices := by
    exact ⟨by norm_num, le_rfl⟩
  have hmem : (-1 : ℝ) ∈ p487RevenueAction lam G '' p487Prices := by
    exact ⟨-1, hend, heval (-1) hend⟩
  have hub : (-1 : ℝ) ∈ upperBounds
      (p487RevenueAction lam G '' p487Prices) := by
    rintro z ⟨p, hp, rfl⟩
    rw [heval p hp]
    exact hp.2
  exact le_antisymm (hs.2 hub) (hs.1 hmem)

theorem p487Impossible : ¬ p487Fragment := by
  rintro ⟨lam, G, hlam, ht, hs, hnonneg⟩
  rw [p487ForcedRevenue lam G hlam ht hs] at hnonneg
  norm_num at hnonneg

-- 任意私有提升类型均可。忠实性只要求可行提升提供上述原稿必要片段。
-- 参考图中的具体公开策略与目标值因此没有任何可行的原稿提升。
theorem verified :
    (WholeReference.model p487Par).accepts p487Data ∧
    PlanGraph.Reachable (WholeReference.model p487Par)
      p487Data p487Plan 0 ∧
    (¬ p487Fragment) ∧
    ∀ m : ModelJudge.Model (WholeReference.Input p487Par)
        (WholeReference.Plan p487Par) (WholeReference.Value p487Par),
      (∀ x : m.Raw p487Data, m.feasible p487Data x → p487Fragment) →
      ¬ PlanGraph.Equivalent (WholeReference.model p487Par) m := by
  refine ⟨p487Accepted, p487ReferencePoint, p487Impossible, ?_⟩
  intro m hfaithful hequiv
  obtain ⟨x, hx, _, _⟩ :=
    (hequiv.2 p487Data p487Accepted p487Plan 0).mp p487ReferencePoint
  exact p487Impossible (hfaithful x hx)

end
#check _root_.verified
#print axioms verified
