import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- TYPE: contradiction
-- IDS: T_values, param_domain, domain_x1, domain_u3w, domain_price,
-- domain_c_ell, domain_excess, G_def, J_def, theta_def, targets_closed,
-- Pi_ssp_def, pi_star_domain, demand_real, inv_dyn, profit_def, tau_def,
-- I_def, r_star_closed, rbar_constraint, RT_star_closed
-- CLAIM: 取首店 T=100，x₁=1/8，u=1，b=1/2，w=1/8，k=1/16，
-- c=1/4，h₀=5/16，ℓ=1。参考模型接受此输入，平稳策略 s=S=p=1
-- 的公开值为 (5/16,1001/3200)。原稿要求首周期的 I=13/32，
-- 同时又要求 I=3/8。任何保留这些必要条款的模型均与参考图不等价。
-- LINK: 该输入满足首店的公开期数、参数域、适用域及长期收益数值。
-- 由平稳策略结构和库存递推证明所有首期扰动下前两期均进货，
-- 因而 I_def 中 n=1 的周期恰含首期，必须计入期初库存采购抵扣。
-- 仅投影出这一周期所需的隐藏量及进货事件，未预设隐藏最优策略
-- 等于公开见证策略，也未假定其他门店、在线算法或其他周期的补全方式。
-- 参考可行性、递归期望、周期收益和公开值均直接使用给定定义证明。

open MeasureTheory UniformStock

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable def p465Data : UniformStock.Input where
  task := .repeating
  periods := 100
  opening := 1 / 8
  demandAtOne := 1
  slope := 1 / 2
  halfWidth := 1 / 8
  fixedCost := 1 / 16
  purchaseCost := 1 / 4
  closingBase := 5 / 16
  closingRate := 1

noncomputable def p465Cycle : UniformStock.Cycle where
  threshold := 1
  level := 1
  price := fun _ => 1

noncomputable def p465G (d : UniformStock.Input) (z : ℝ) : ℝ :=
  d.closingBase + d.closingRate *
    (if |z| ≤ d.halfWidth then
      (z ^ 2 + d.halfWidth ^ 2) / (2 * d.halfWidth)
    else |z|)

noncomputable def p465J (d : UniformStock.Input) (z : ℝ) : ℝ :=
  p465G d z + d.purchaseCost * z

def p465Scope (d : UniformStock.Input) : Prop :=
  let θ := (d.demandAtOne - d.halfWidth) / 2
  let z := -(d.purchaseCost * d.halfWidth) / d.closingRate
  d.task = .repeating ∧
  d.periods = 100 ∧
  0 < d.demandAtOne ∧
  0 < d.slope ∧
  0 < d.halfWidth ∧
  0 ≤ d.fixedCost ∧
  0 ≤ d.purchaseCost ∧ d.purchaseCost < 1 ∧
  0 ≤ d.closingBase ∧ 0 < d.closingRate ∧
  0 < d.demandAtOne - d.halfWidth ∧
  |d.opening| ≤ d.halfWidth ∧
  3 * d.halfWidth < d.demandAtOne ∧
  d.halfWidth ≤ θ ∧
  d.slope * (1 - d.purchaseCost) < d.demandAtOne ∧
  d.purchaseCost < d.closingRate ∧
  -d.halfWidth ≤ z ∧ z ≤ 0 ∧
  2 * d.fixedCost ≤ p465G d θ - p465G d 0 ∧
  2 * d.fixedCost ≤ min (p465J d θ) (p465J d (-θ)) - p465J d z ∧
  (1 - d.purchaseCost) * d.demandAtOne - d.fixedCost -
    d.closingBase - d.closingRate * d.halfWidth / 2 = 5 / 16

private theorem p465_scope_ok : p465Scope p465Data := by
  norm_num [p465Scope, p465G, p465J, p465Data, abs_eq_max_neg,
    max_def, min_def]

-- 在仿射区间上直接用微积分基本定理，随后分割均匀分布的积分。
private theorem p465_affine_integral
    (a b m q : ℝ) (f : ℝ → ℝ) (hc : Continuous f)
    (hab : a ≤ b) (he : ∀ x ∈ Set.Icc a b, f x = m * x + q) :
    (∫ x in a..b, f x) =
      (m / 2 * (b * b) + q * b) - (m / 2 * (a * a) + q * a) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => m / 2 * (t * t) + q * t) (f x) x := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    have hi : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
    have ht := ((hi.mul hi).const_mul (m / 2)).add (hi.const_mul q)
    rw [he x hx]
    convert ht using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable a b)

private theorem p465_average
    (f : ℝ → ℝ) (A B C : ℝ)
    (hf : ∀ e ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8),
      f e = A + B * e - C * |e|) :
    IntegrableOn f (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) ∧
    UniformStock.avg p465Data f = A - C / 16 := by
  let g : ℝ → ℝ := fun e => A + B * e - C * |e|
  have hc : Continuous g := by
    dsimp only [g]
    exact (continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul continuous_id.abs)
  have hm : ∀ᵐ e ∂(volume.restrict (Set.Icc (-(1 / 8 : ℝ)) (1 / 8))),
      e ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) :=
    ae_restrict_mem measurableSet_Icc
  have hfg : f =ᵐ[volume.restrict (Set.Icc (-(1 / 8 : ℝ)) (1 / 8))] g :=
    hm.mono fun e he => hf e he
  have hg : Integrable g
      (volume.restrict (Set.Icc (-(1 / 8 : ℝ)) (1 / 8))) :=
    hc.integrableOn_Icc
  refine ⟨hg.congr hfg.symm, ?_⟩
  have hl := p465_affine_integral (-(1 / 8)) 0 (B + C) A g hc
    (by norm_num) (by
      intro e he
      dsimp only [g]
      rw [abs_of_nonpos he.2]
      ring)
  have hr := p465_affine_integral 0 (1 / 8) (B - C) A g hc
    (by norm_num) (by
      intro e he
      dsimp only [g]
      rw [abs_of_nonneg he.1]
      ring)
  have hil : IntervalIntegrable g volume (-(1 / 8)) 0 :=
    hc.intervalIntegrable _ _
  have hir : IntervalIntegrable g volume 0 (1 / 8) :=
    hc.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hil hir
  change (∫ e in Set.Icc (-(1 / 8 : ℝ)) (1 / 8), f e) /
    (2 * (1 / 8 : ℝ)) = A - C / 16
  rw [integral_congr_ae hfg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 8 : ℝ) ≤ 1 / 8),
    ← hadd, hl, hr]
  ring

private theorem p465_mean :
    UniformStock.mean p465Data 1 = 1 := by
  norm_num [UniformStock.mean, p465Data]

private theorem p465_next (e : ℝ)
    (he : e ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) :
    1 - (1 + e) ≤ (1 / 8 : ℝ) := by
  linarith only [he.1]

private theorem p465_profit (x e : ℝ) (hx : x < 1) :
    UniformStock.profit p465Data x ⟨1, 1⟩ (1 + e) =
      3 / 8 + x / 4 + e - |e| := by
  have hz : 1 - (1 + e) = -e := by ring
  simp only [UniformStock.profit, UniformStock.realCost, p465Data,
    if_pos hx, hz, abs_neg]
  ring

-- 任意有限长度的递归期望。零期时没有期初库存抵扣。
private theorem p465_run (n : ℕ) (h : List UniformStock.Record)
    (x : ℝ) (hx : x < 1) :
    UniformStock.implementable p465Data (stationary p465Cycle) n h x ∧
    UniformStock.expected p465Data (stationary p465Cycle) n h x =
      (n : ℝ) * (5 / 16) + (if n = 0 then 0 else 1 / 4) * x := by
  induction n generalizing h x with
  | zero =>
      simp [UniformStock.implementable, UniformStock.expected]
  | succ n ih =>
      have ha : stationary p465Cycle h x = (⟨1, 1⟩ : UniformStock.Order) := by
        simp only [stationary, p465Cycle, if_pos hx]
      let H : ℝ → List UniformStock.Record :=
        fun e => h ++ [⟨⟨1, 1⟩, 1 + e⟩]
      let F : ℝ → ℝ := fun e =>
        UniformStock.profit p465Data x ⟨1, 1⟩ (1 + e) +
        UniformStock.expected p465Data (stationary p465Cycle) n
          (H e) (1 - (1 + e))
      have hF := p465_average F
        (3 / 8 + x / 4 + (n : ℝ) * (5 / 16))
        (1 - (if n = 0 then 0 else 1 / 4)) 1 (by
          intro e he
          have hnext : 1 - (1 + e) < 1 :=
            lt_of_le_of_lt (p465_next e he) (by norm_num)
          dsimp only [F]
          rw [p465_profit x e hx, (ih (H e) _ hnext).2]
          ring)
      simp only [UniformStock.implementable, UniformStock.expected,
        ha, p465_mean]
      refine ⟨⟨hx.le, zero_le_one, le_rfl, hF.1, ?_⟩, ?_⟩
      · intro e he
        have hnext : 1 - (1 + e) < 1 :=
          lt_of_le_of_lt (p465_next e he) (by norm_num)
        exact (ih (H e) _ hnext).1
      · change UniformStock.avg p465Data F = _
        simp only [hF.2, Nat.cast_succ, if_false]
        ring

private theorem p465_total :
    UniformStock.total p465Data (stationary p465Cycle) = 1001 / 32 := by
  have h := (p465_run 100 [] (1 / 8) (by norm_num)).2
  exact h.trans (by norm_num)

private theorem p465_cycle_sum (b : Bool) :
    UniformStock.cycleSum p465Data p465Cycle b 1 1 =
      (if b then 1 else 3 / 8) := by
  have hn : ¬ (1 : ℝ) < p465Cycle.threshold := lt_irrefl _
  have hp : p465Cycle.price 1 = 1 := rfl
  simp only [UniformStock.cycleSum, if_neg hn, hp, p465_mean, add_zero]
  cases b with
  | false =>
      change UniformStock.avg p465Data
        (fun e => (1 - p465Data.purchaseCost) * 1 -
          UniformStock.realCost p465Data (1 - 1 - e)) = 3 / 8
      have hv := (p465_average
        (fun e => (1 - p465Data.purchaseCost) * 1 -
          UniformStock.realCost p465Data (1 - 1 - e))
        (7 / 16) 0 1 (by
          intro e _
          simp only [UniformStock.realCost, p465Data, sub_self,
            zero_sub, abs_neg]
          ring)).2
      exact hv.trans (by norm_num)
  | true =>
      change UniformStock.avg p465Data (fun _ => (1 : ℝ)) = 1
      have hv := (p465_average (fun _ => 1) 1 0 0 (by
        intro e _
        ring)).2
      exact hv.trans (by norm_num)

private theorem p465_rate :
    UniformStock.rate p465Data p465Cycle = 5 / 16 := by
  have hl : UniformStock.lengthBound p465Data p465Cycle = 1 := by
    simp [UniformStock.lengthBound, p465Cycle, p465Data]
  unfold UniformStock.rate
  rw [hl]
  change (UniformStock.cycleSum p465Data p465Cycle false 1 1 - 1 / 16) /
    UniformStock.cycleSum p465Data p465Cycle true 1 1 = 5 / 16
  rw [p465_cycle_sum false, p465_cycle_sum true]
  norm_num

private theorem p465_reference :
    (WholeReference.model ()).accepts p465Data ∧
    PlanGraph.Reachable (WholeReference.model ()) p465Data
      (.fixedCycle p465Cycle) (5 / 16, 1001 / 3200) := by
  constructor
  · change 0 < p465Data.periods ∧ 0 < p465Data.halfWidth ∧
      0 ≤ p465Data.slope ∧ p465Data.halfWidth < p465Data.demandAtOne ∧
      0 ≤ p465Data.fixedCost ∧ 0 ≤ p465Data.purchaseCost ∧
      0 ≤ p465Data.closingRate
    norm_num [p465Data]
  · refine ⟨UniformStock.Plan.fixedCycle p465Cycle, ?_, rfl, ?_⟩
    · change p465Cycle.threshold ≤ p465Cycle.level ∧
        Measurable p465Cycle.price ∧
        (∀ x, 0 ≤ p465Cycle.price x ∧ p465Cycle.price x ≤ 1) ∧
        UniformStock.implementable p465Data (stationary p465Cycle)
          p465Data.periods [] p465Data.opening
      refine ⟨le_rfl, ?_, fun _ => ⟨zero_le_one, le_rfl⟩,
        (p465_run 100 [] (1 / 8) (by norm_num)).1⟩
      change Measurable (fun _ : ℝ => (1 : ℝ))
      exact measurable_const
    · change (UniformStock.rate p465Data p465Cycle,
        UniformStock.total p465Data (stationary p465Cycle) /
          (p465Data.periods : ℝ)) =
        ((5 / 16 : ℝ), (1001 / 3200 : ℝ))
      rw [p465_rate, p465_total]
      norm_num [p465Data]

-- first 表示 τ₁=1，second e 表示首期扰动为 e 时 τ₂=2。
-- 两个等价式是 tau_def 在头两期的精确事件投影。
-- 周期收益等式只在这两个进货事件覆盖全部扰动时使用，
-- 此时 I_def 的求和上下限都是 1，未来扰动不再进入被积函数。
def p465Fragment (d : UniformStock.Input) : Prop :=
  ∃ (θ z y : ℝ) (s : UniformStock.Cycle) (a : UniformStock.Order)
    (first : Prop) (second : ℝ → Prop) (I : ℝ),
    θ = (d.demandAtOne - d.halfWidth) / 2 ∧
    z = 0 ∧
    y = d.demandAtOne + z ∧
    s.level = y ∧
    d.demandAtOne - θ ≤ s.threshold ∧
    s.threshold ≤ s.level ∧
    (∀ x, s.price x = 1) ∧
    a = stationary s [] d.opening ∧
    (first ↔ d.opening < a.target) ∧
    (∀ e ∈ Set.Icc (-d.halfWidth) d.halfWidth,
      second e ↔ first ∧
        (a.target - (UniformStock.mean d a.price + e)) <
          (stationary s [⟨a, UniformStock.mean d a.price + e⟩]
            (a.target - (UniformStock.mean d a.price + e))).target) ∧
    ((first ∧ ∀ e ∈ Set.Icc (-d.halfWidth) d.halfWidth, second e) →
      I = UniformStock.avg d
        (fun e => UniformStock.profit d d.opening a
          (UniformStock.mean d a.price + e)) + d.fixedCost) ∧
    I = (1 - d.purchaseCost) * d.demandAtOne - p465G d z

private theorem p465_first_profit :
    UniformStock.avg p465Data
      (fun e => UniformStock.profit p465Data (1 / 8) ⟨1, 1⟩ (1 + e)) =
      11 / 32 := by
  have hv := (p465_average
    (fun e => UniformStock.profit p465Data (1 / 8) ⟨1, 1⟩ (1 + e))
    (3 / 8 + (1 / 8) / 4) 1 1 (by
      intro e _
      change UniformStock.profit p465Data (1 / 8) ⟨1, 1⟩ (1 + e) =
        3 / 8 + (1 / 8) / 4 + 1 * e - 1 * |e|
      rw [p465_profit (1 / 8) e (by norm_num)]
      ring)).2
  exact hv.trans (by norm_num)

private theorem p465_impossible : ¬ p465Fragment p465Data := by
  rintro ⟨θ, z, y, s, a, first, second, I,
    hθ, hz, hy, hs, hlow, _, hp, ha, hτ₁, hτ₂, hcycle, hclosed⟩
  change θ = ((1 : ℝ) - 1 / 8) / 2 at hθ
  change (1 : ℝ) - θ ≤ s.threshold at hlow
  have hth : (1 / 8 : ℝ) < s.threshold := by
    linarith only [hθ, hlow]
  have hlevel : s.level = 1 := by
    rw [hs, hy, hz]
    norm_num [p465Data]
  have hact : ∀ (h : List UniformStock.Record) (x : ℝ), x ≤ 1 / 8 →
      stationary s h x = (⟨1, 1⟩ : UniformStock.Order) := by
    intro h x hx
    simp only [stationary, if_pos (lt_of_le_of_lt hx hth), hlevel, hp]
  have ha₁ : a = (⟨1, 1⟩ : UniformStock.Order) :=
    ha.trans (hact [] p465Data.opening le_rfl)
  rw [ha₁] at hτ₁ hτ₂ hcycle
  have hfirst : first := by
    apply hτ₁.mpr
    change (1 / 8 : ℝ) < 1
    norm_num
  have hsecond : ∀ e ∈ Set.Icc (-p465Data.halfWidth) p465Data.halfWidth,
      second e := by
    intro e he
    apply (hτ₂ e he).mpr
    refine ⟨hfirst, ?_⟩
    change 1 - (UniformStock.mean p465Data 1 + e) <
      (stationary s [⟨⟨1, 1⟩, UniformStock.mean p465Data 1 + e⟩]
        (1 - (UniformStock.mean p465Data 1 + e))).target
    rw [p465_mean]
    have hx := p465_next e he
    rw [hact _ _ hx]
    change 1 - (1 + e) < 1
    exact lt_of_le_of_lt hx (by norm_num)
  have hpay := hcycle ⟨hfirst, hsecond⟩
  change I = UniformStock.avg p465Data
    (fun e => UniformStock.profit p465Data (1 / 8) ⟨1, 1⟩
      (UniformStock.mean p465Data 1 + e)) + 1 / 16 at hpay
  rw [p465_mean, p465_first_profit] at hpay
  have hi₁ : I = 13 / 32 := by
    linarith only [hpay]
  have hi₂ : I = 3 / 8 := by
    rw [hclosed, hz]
    norm_num [p465G, p465Data]
  linarith only [hi₁, hi₂]

theorem verified :
    p465Scope p465Data ∧
    (WholeReference.model ()).accepts p465Data ∧
    PlanGraph.Reachable (WholeReference.model ()) p465Data
      (.fixedCycle p465Cycle) (5 / 16, 1001 / 3200) ∧
    ¬ p465Fragment p465Data ∧
    ∀ m : ModelJudge.Model (WholeReference.Input ())
        (WholeReference.Plan ()) (WholeReference.Value ()),
      (∀ x : m.Raw p465Data,
        m.feasible p465Data x →
        m.observe p465Data x = .fixedCycle p465Cycle →
        p465Fragment p465Data) →
      ¬ PlanGraph.Equivalent (WholeReference.model ()) m := by
  obtain ⟨hd, href⟩ := p465_reference
  refine ⟨p465_scope_ok, hd, href, p465_impossible, ?_⟩
  intro m hfaith heq
  obtain ⟨x, hx, hobs, _⟩ :=
    (heq.2 p465Data hd (.fixedCycle p465Cycle)
      (5 / 16, 1001 / 3200)).mp href
  exact p465_impossible (hfaith x hx hobs)
#check _root_.verified
#print axioms verified
