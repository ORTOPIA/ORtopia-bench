import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: T、Y、B、价格端点、μ及联合律对应参考参数与输入，公开策略为逐路径报价；按此前需求次数计算库存，逐期成交收入求和扣债取正部后积分。另在单期负价输入上计算收入递推的上确界。
-- ROWS: in_T,in_Y,in_B,in_p_lo,in_p_hi,def_P,in_mu,in_W,def_lam,in_lam_props,def_F_t,def_Q,con_p_in_Q,def_Y1_B1,def_chi,def_Y_next,def_Y_next_T,def_B_next,def_R,def_Pi,obj,def_G,con_no_relax
-- CAVEAT: 主问题使用参考共同输入域及规范路径空间。逐点价格域下证明主问题对应，几乎处处价格域且逐点观察策略时证明零测路径分离。最终定理限于全部声明同时实现的解释，辅助收入矛盾不单独限制主问题。

open MeasureTheory SourceKernel
open scoped BigOperators ENNReal Classical

abbrev P487Model :=
  ModelJudge.Model (WholeReference.Input p487Par)
    (WholeReference.Plan p487Par) (WholeReference.Value p487Par)

-- 严格早于当前期的坐标保留，其余坐标填零。
def p487History {p : WholeReference.Parameter}
    (t : DebtPricingScopes.T p) (w : DebtPricingScopes.Path p) :
    DebtPricingScopes.Path p :=
  fun k => if k < t then w k else 0

def p487Allowed {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (z : ℝ) : Prop :=
  d.minimum ≤ z ∧ ∀ b, d.maximum = some b → z ≤ b

-- 自然数减法截断此前累计需求超过初始库存的部分。
def p487Stock {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (u : WholeReference.Plan p)
    (t : DebtPricingScopes.T p) (w : DebtPricingScopes.Path p) : ℕ :=
  d.units - ∑ k : DebtPricingScopes.T p,
    if k < t ∧ u.price k w ≤ w k then 1 else 0

def p487Chi (n : ℕ) (z w : ℝ) : ℝ :=
  (if z ≤ w then (1 : ℝ) else 0) *
  (if 1 ≤ n then (1 : ℝ) else 0)

def p487Equity {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (u : WholeReference.Plan p) :
    WholeReference.Value p :=
  ∫⁻ w, ENNReal.ofReal
    (max ((∑ t : DebtPricingScopes.T p,
       u.price t w *
         p487Chi (p487Stock d u t w) (u.price t w) (w t)) - d.debt) 0)
    ∂d.joint

-- 末期同样扣减需求。库存为零时实际成交量为零。
theorem p487SaleIdentity (n : ℕ) (z w : ℝ)
    (P : Prop) [Decidable P] :
    p487Chi n z w =
      (n : ℝ) -
        ((if P then n - (if z ≤ w then 1 else 0)
          else n - (if z ≤ w then 1 else 0) : ℕ) : ℝ) := by
  rw [ite_self]
  by_cases h : z ≤ w
  · cases n with
    | zero => simp [p487Chi, h]
    | succ n => simp [p487Chi, h, Nat.cast_succ]
  · simp [p487Chi, h]

-- 对任意期限、输入及报价，成交指示与参考库存差逐项相等。
theorem p487EquityExact (p : WholeReference.Parameter)
    (d : WholeReference.Input p) (u : WholeReference.Plan p) :
    p487Equity d u = (WholeReference.model p).value d u := by
  unfold p487Equity
  apply congrArg
    (fun f : DebtPricingScopes.Path p → ℝ≥0∞ =>
      ∫⁻ w, f w ∂d.joint)
  funext w
  apply congrArg ENNReal.ofReal
  rw [max_comm]
  apply congrArg (max (0 : ℝ))
  apply congrArg (fun r : ℝ => r - d.debt)
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun r : ℝ => u.price t w * r)
  exact p487SaleIdentity (p487Stock d u t w)
    (u.price t w) (w t) (t.val + 1 < p.periods)

-- 两种价格域解释共享输入、信息、公开报价和股东收益。
-- aeOnly=true 使用def_Q的几乎处处限制，实数报价自动有限。
def p487Main (p : WholeReference.Parameter) (aeOnly : Bool) :
    ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p) where
  Raw := fun _ => WholeReference.Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d u => ∀ t,
    @Measurable _ _
      (MeasurableSpace.comap (p487History t) inferInstance) _
      (u.price t) ∧
    if aeOnly then
      ∀ᵐ w ∂d.joint, p487Allowed d (u.price t w)
    else
      ∀ w, p487Allowed d (u.price t w)
  observe := fun _ u => u
  value := fun d u => p487Equity d u
  sense := indexedSheet.sense

-- 若p_t声明域Ω→𝒫解释为逐点取值，主问题在共同输入域上完全对应。
theorem p487PointwiseMain (p : WholeReference.Parameter) :
    p487Main p false = WholeReference.model p := by
  have hv :
      (fun (d : WholeReference.Input p) (u : WholeReference.Plan p) =>
        p487Equity d u) = (WholeReference.model p).value := by
    funext d u
    exact p487EquityExact p d u
  unfold p487Main
  rw [hv]
  rfl

theorem p487PointwiseStrict (p : WholeReference.Parameter) :
    PlanGraph.Strict.AllFeasible (WholeReference.model p)
      (p487Main p false) := by
  rw [p487PointwiseMain]
  apply PlanGraph.Strict.allFeasible_iff.mpr
  constructor
  · intros
    rfl
  · intros
    rfl

-- 两期、库存一件、零债务、价格区间[-1,0]。
-- 支付意愿恒为零，联合律为零路径的点质量。
def p487Two : WholeReference.Parameter := ⟨2⟩

def p487ZeroPath : DebtPricingScopes.Path p487Two :=
  fun _ => 0

def p487TwoData : WholeReference.Input p487Two where
  units := 1
  debt := 0
  minimum := -1
  maximum := some 0
  single := Measure.dirac (0 : ℝ)
  joint := Measure.dirac p487ZeroPath
  finalInventory := fun n z w => n - (if z ≤ w then 1 else 0)

theorem p487TwoRectangle (H : Fin 2 → Set ℝ) :
    Measure.dirac p487ZeroPath
      {w : Fin 2 → ℝ | ∀ i, w i ∈ H i} =
      ∏ i, Measure.dirac (0 : ℝ) (H i) := by
  have hall :
      p487ZeroPath ∈ {w : Fin 2 → ℝ | ∀ i, w i ∈ H i} ↔
      (0 : ℝ) ∈ H 0 ∧ (0 : ℝ) ∈ H 1 := by
    constructor
    · intro h
      exact ⟨h 0, h 1⟩
    · intro h
      change ∀ i : Fin 2, p487ZeroPath i ∈ H i
      intro i
      refine Fin.cases h.1 ?_ i
      intro j
      rw [Subsingleton.elim j 0]
      exact h.2
  rw [Fin.prod_univ_two]
  simp only [Measure.dirac_apply]
  by_cases h₀ : (0 : ℝ) ∈ H 0
  · by_cases h₁ : (0 : ℝ) ∈ H 1
    · have hm := hall.mpr ⟨h₀, h₁⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem h₀,
        Set.indicator_of_mem h₁]
      simp
    · have hm : p487ZeroPath ∉
          {w : Fin 2 → ℝ | ∀ i, w i ∈ H i} :=
        fun h => h₁ (hall.mp h).2
      rw [Set.indicator_of_not_mem hm, Set.indicator_of_not_mem h₁,
        mul_zero]
  · have hm : p487ZeroPath ∉
        {w : Fin 2 → ℝ | ∀ i, w i ∈ H i} :=
      fun h => h₀ (hall.mp h).1
    rw [Set.indicator_of_not_mem hm, Set.indicator_of_not_mem h₀,
      zero_mul]

theorem p487TwoAccepted :
    (WholeReference.model p487Two).accepts p487TwoData := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, True.intro⟩, ?_, ?_⟩
  · exact Nat.zero_lt_succ 1
  · intro b hb
    change some (0 : ℝ) = some b at hb
    change (-1 : ℝ) ≤ b
    rw [← Option.some.inj hb]
    norm_num
  · change IsProbabilityMeasure (Measure.dirac (0 : ℝ))
    infer_instance
  · change IsProbabilityMeasure (Measure.dirac p487ZeroPath)
    infer_instance
  · intro z _ hz
    have h : z < 0 := hz 0 rfl
    change 0 < Measure.dirac (0 : ℝ) (Set.Ici z)
    rw [Measure.dirac_apply, Set.indicator_of_mem
      (show (0 : ℝ) ∈ Set.Ici z from h.le)]
    exact zero_lt_one
  · intro H _
    exact p487TwoRectangle H
  · exact Nat.zero_lt_succ 0
  · exact le_rfl

-- 第一期恒报零，第二期仅在此前观测非零时才报一。
-- 该事件属于第二期期初信息，且在给定联合律下为零测集。
def p487Exceptional : WholeReference.Plan p487Two where
  price := fun t w =>
    if p487History t w (0 : Fin 2) = 0 then 0 else 1

theorem p487ExceptionalMeasurable (t : DebtPricingScopes.T p487Two) :
    @Measurable _ _
      (MeasurableSpace.comap (p487History t) inferInstance) _
      (p487Exceptional.price t) := by
  have hm : Measurable
      (fun w : DebtPricingScopes.Path p487Two => w (0 : Fin 2)) :=
    measurable_pi_apply (0 : Fin 2)
  have hs :
      @MeasurableSet (DebtPricingScopes.Path p487Two)
        (MeasurableSpace.comap (p487History t) inferInstance)
        {w | p487History t w (0 : Fin 2) = 0} := by
    refine ⟨(fun w : DebtPricingScopes.Path p487Two =>
      w (0 : Fin 2)) ⁻¹' ({0} : Set ℝ), ?_, rfl⟩
    exact hm (measurableSet_singleton (0 : ℝ))
  exact Measurable.ite hs measurable_const measurable_const

theorem p487ExceptionalAE :
    (p487Main p487Two true).feasible p487TwoData p487Exceptional := by
  intro t
  refine ⟨p487ExceptionalMeasurable t, ?_⟩
  change ∀ᵐ w ∂Measure.dirac p487ZeroPath,
    p487Allowed p487TwoData (p487Exceptional.price t w)
  have hz : p487Exceptional.price t p487ZeroPath = 0 := by
    simp [p487Exceptional, p487History, p487ZeroPath]
  have ha : p487Allowed p487TwoData
      (p487Exceptional.price t p487ZeroPath) := by
    rw [hz]
    change (-1 : ℝ) ≤ 0 ∧
      ∀ b : ℝ, some (0 : ℝ) = some b → (0 : ℝ) ≤ b
    exact ⟨by norm_num, fun _ hb => le_of_eq (Option.some.inj hb)⟩
  apply ae_iff.mpr
  rw [Measure.dirac_apply]
  exact Set.indicator_of_not_mem
    (show p487ZeroPath ∉
      {w | ¬ p487Allowed p487TwoData (p487Exceptional.price t w)}
      from fun h => h ha) _

theorem p487ExceptionalNotPointwise :
    ¬ (WholeReference.model p487Two).feasible
      p487TwoData p487Exceptional := by
  intro hf
  let w : DebtPricingScopes.Path p487Two := fun _ => 1
  have h := (hf (1 : Fin 2)).2 w
  have hu : p487Exceptional.price (1 : Fin 2) w ≤ 0 := h.2 0 rfl
  have hlt : (0 : Fin 2) < 1 := by decide
  norm_num [p487Exceptional, p487History, w, hlt] at hu

-- 分离方向为原稿到参考，目标保留原始积分。
-- 若公开策略按几乎处处相等取商，此反例不再分离。
theorem p487AEMainStrict :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p487Two)
      (p487Main p487Two true) := by
  apply PlanGraph.Strict.refuted_iff.mpr
  intro he
  have hr : PlanGraph.Reachable (p487Main p487Two true)
      p487TwoData p487Exceptional
      (p487Equity p487TwoData p487Exceptional) :=
    ⟨p487Exceptional, p487ExceptionalAE, rfl, rfl⟩
  obtain ⟨x, hx, ho, _⟩ :=
    (he.2 p487TwoData p487TwoAccepted p487Exceptional
      (p487Equity p487TwoData p487Exceptional)).mpr hr
  change x = p487Exceptional at ho
  subst x
  exact p487ExceptionalNotPointwise hx

-- 以下单独处理全部声明须同时实现的解释。
-- G_t在每个有效期号的声明值域均为非负实数。
-- 仅使用正库存递推，避免对零库存处的y-1作额外解释。
def p487DeclaredRevenue : Prop :=
  ∃ G : Fin 2 → ℕ → {r : ℝ // 0 ≤ r},
    (∀ y : ℕ, (G 1 y).val = 0) ∧
    (G 0 0).val = 0 ∧
    ∀ y : ℕ, 1 ≤ y →
      IsLUB
        ((fun z : ℝ =>
          (p487Data.single (Set.Ici z)).toReal *
            (z + (G 1 (y - 1)).val) +
          (1 - (p487Data.single (Set.Ici z)).toReal) *
            (G 1 y).val) '' p487Prices)
        (G 0 y).val

-- Fin 2的两个期号对应第一期与终端第二期。
-- 扩展至片段的自然数索引时，未使用的期号均填终端值。
theorem p487DeclaredNecessary
    (h : p487DeclaredRevenue) : p487Fragment := by
  obtain ⟨G, ht, _, hs⟩ := h
  let g : ℕ → ℕ → ℝ :=
    fun t y => if t = 1 then (G 0 y).val else (G 1 y).val
  refine ⟨fun z => (p487Data.single (Set.Ici z)).toReal,
    g, ?_, ?_, ?_, ?_⟩
  · intro z _
    rfl
  · intro y
    exact ht y
  · exact hs 1 le_rfl
  · exact (G 0 1).property

-- 尾概率在整个闭区间为一，终端两个后继价值均为零。
-- 每个动作值因而恰为报价，实数上确界为负一。
theorem p487DeclaredImpossible : ¬ p487DeclaredRevenue := by
  intro h
  exact p487Impossible (p487DeclaredNecessary h)

-- 同一负价输入上，主问题确实实现恒报负一、收益零。
theorem p487MainNegativePoint :
    PlanGraph.Reachable (p487Main p487Par false)
      p487Data p487Plan 0 := by
  rw [p487PointwiseMain]
  exact p487ReferencePoint

-- 全声明解释要求存在同一输入的辅助收入函数。
-- 它不属于公开报价，也不要求公开报价本身达到最优值。
def p487AllRows (u : WholeReference.Plan p487Par)
    (v : WholeReference.Value p487Par) : Prop :=
  v = p487Equity p487Data u ∧ p487DeclaredRevenue

def p487Candidate (m : P487Model) : P487Model :=
  Bound.atInput m p487Data p487AllRows

theorem strictResult : ∀ m : P487Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p487Par)
      (p487Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2.2 (p487Candidate m)
  intro x hx
  have hr := Bound.rowHolds m p487Data p487AllRows x hx
  exact p487DeclaredNecessary hr.2

end
#print axioms strictResult
