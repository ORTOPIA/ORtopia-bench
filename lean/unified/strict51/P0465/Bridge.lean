import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 首店取 p465Data 的 finite 任务，π_off 首期截面对应 adaptive r 的 r [] x，十店目标为各店期望总利润除以各自期数后求和，首店公开值为平均利润与累积遗憾；另在 repeating 下按均匀积分核验隐藏平稳策略的首周期。
-- ROWS: T_values,param_domain,demand_positive,domain_x1,domain_u3w,domain_price,domain_c_ell,domain_excess,hist_def,Pi_def,decision_timing,D0_def,mu0_def,demand_real,inv_dyn,h_def,profit_def,RT_def,Reg_def,objective,G_def,J_def,theta_def,DG_def,DJ_def,targets_closed,targets_def,Pi_ssp_def,pi_star_domain,tau_def,I_def,r_star_closed,rbar_constraint
-- CAVEAT: 主证按 Pi_def 比较完整策略函数，仅比较给定初值下可达行为时该反例可以延拓。平稳辅助行独立核验。数值输入按列明参数域解释，宿主生成映射未给出；另证任意已有可行有限期规则的宿主输入均有同类完整函数反例。

abbrev P465Model := ModelJudge.Model (WholeReference.Input ())
  (WholeReference.Plan ()) (WholeReference.Value ())

noncomputable def p465Finite : UniformStock.Input :=
  { p465Data with task := .finite }

-- 参考观察整个 Rule，可实施性从给定初值开始递归。
-- 保留实际首期行动和全部非空历史上的行动。
noncomputable def p465Alter (d : UniformStock.Input)
    (r : UniformStock.Rule) : UniformStock.Rule :=
  fun h x =>
    match h with
    | [] => if x = d.opening then r [] x else ⟨x - 1, 1⟩
    | a :: l => r (a :: l) x

theorem p465AlterAgreement (d : UniformStock.Input)
    (r : UniformStock.Rule) (h : List UniformStock.Record) (x : ℝ)
    (hx : h ≠ [] ∨ x = d.opening) :
    p465Alter d r h x = r h x := by
  cases h with
  | nil =>
      have he := hx.resolve_left (fun hn => hn rfl)
      simp only [p465Alter, if_pos he]
  | cons a l => rfl

-- 递归推进后历史必非空。逐点相同的被积函数保留可积性与期望。
theorem p465AlterTransfer (d : UniformStock.Input)
    (r : UniformStock.Rule) (n : ℕ)
    (h : List UniformStock.Record) (x : ℝ)
    (hx : h ≠ [] ∨ x = d.opening) :
    UniformStock.expected d (p465Alter d r) n h x =
      UniformStock.expected d r n h x ∧
    (UniformStock.implementable d (p465Alter d r) n h x ↔
      UniformStock.implementable d r n h x) := by
  induction n generalizing h x with
  | zero =>
      simp only [UniformStock.expected, UniformStock.implementable,
        iff_self, and_self]
  | succ n ih =>
      have ha := p465AlterAgreement d r h x hx
      have hn : ∀ a : UniformStock.Record, h ++ [a] ≠ [] := by
        intro a
        cases h <;> simp
      have he : ∀ (a : UniformStock.Record) (z : ℝ),
          UniformStock.expected d (p465Alter d r) n (h ++ [a]) z =
            UniformStock.expected d r n (h ++ [a]) z :=
        fun a z => (ih (h ++ [a]) z (Or.inl (hn a))).1
      have hi : ∀ (a : UniformStock.Record) (z : ℝ),
          UniformStock.implementable d (p465Alter d r) n (h ++ [a]) z ↔
            UniformStock.implementable d r n (h ++ [a]) z :=
        fun a z => (ih (h ++ [a]) z (Or.inl (hn a))).2
      constructor
      · simp only [UniformStock.expected, ha, he]
      · simp only [UniformStock.implementable, ha, he, hi, iff_self]

theorem p465AlterTotal (d : UniformStock.Input) (r : UniformStock.Rule) :
    UniformStock.total d (p465Alter d r) = UniformStock.total d r :=
  (p465AlterTransfer d r d.periods [] d.opening (Or.inr rfl)).1

-- hist_def 给出 H₁=ℝ、x₁(h)=h。
-- Pi_def 明确对每个历史要求价格在闭区间内且目标不低于库存。
-- 可测性与其他时期的条件保留在剩余模型中。
def p465InitialSection (a : ℝ → UniformStock.Order) : Prop :=
  ∀ h : ℝ, 0 ≤ (a h).price ∧ (a h).price ≤ 1 ∧ h ≤ (a h).target

theorem p465AlterViolates (d : UniformStock.Input)
    (r : UniformStock.Rule) :
    ¬ p465InitialSection (p465Alter d r []) := by
  intro h
  have hn : d.opening + 1 ≠ d.opening := by linarith
  have hh := (h (d.opening + 1)).2.2
  simp only [p465Alter, if_neg hn] at hh
  linarith

-- 对任意宿主参数，已有可行规则即可构造同值的完整函数反例。
theorem p465AnyFiniteWitness (d : UniformStock.Input)
    (r : UniformStock.Rule) (ht : d.task = .finite)
    (hf : UniformStock.implementable d r d.periods [] d.opening) :
    PlanGraph.Reachable (WholeReference.model ()) d
      (.adaptive (p465Alter d r))
      (UniformStock.total d r / (d.periods : ℝ),
        UniformStock.benchmark d - UniformStock.total d r) ∧
    ¬ p465InitialSection (p465Alter d r []) := by
  refine ⟨⟨UniformStock.Plan.adaptive (p465Alter d r), ?_, rfl, ?_⟩,
    p465AlterViolates d r⟩
  · change UniformStock.model.feasible d (.adaptive (p465Alter d r))
    simp only [UniformStock.model, ht]
    exact (p465AlterTransfer d r d.periods [] d.opening
      (Or.inr rfl)).2.mpr hf
  · change (UniformStock.total d (p465Alter d r) / (d.periods : ℝ),
        UniformStock.benchmark d - UniformStock.total d (p465Alter d r)) =
      (UniformStock.total d r / (d.periods : ℝ),
        UniformStock.benchmark d - UniformStock.total d r)
    rw [p465AlterTotal]

-- 任务标签不进入需求、费用、利润、均匀积分及递归期望。
theorem p465TaskTransfer (r : UniformStock.Rule)
    (n : ℕ) (h : List UniformStock.Record) (x : ℝ) :
    UniformStock.expected p465Finite r n h x =
      UniformStock.expected p465Data r n h x ∧
    (UniformStock.implementable p465Finite r n h x ↔
      UniformStock.implementable p465Data r n h x) := by
  induction n generalizing h x with
  | zero =>
      simp only [UniformStock.expected, UniformStock.implementable,
        iff_self, and_self]
  | succ n ih =>
      have he : ∀ (l : List UniformStock.Record) (z : ℝ),
          UniformStock.expected p465Finite r n l z =
            UniformStock.expected p465Data r n l z :=
        fun l z => (ih l z).1
      have hi : ∀ (l : List UniformStock.Record) (z : ℝ),
          UniformStock.implementable p465Finite r n l z ↔
            UniformStock.implementable p465Data r n l z :=
        fun l z => (ih l z).2
      constructor
      · simp only [UniformStock.expected, he]
        rfl
      · simp only [UniformStock.implementable, he, hi]
        exact Iff.rfl

noncomputable def p465BaseRule : UniformStock.Rule :=
  UniformStock.stationary p465Cycle

noncomputable def p465OfflineRule : UniformStock.Rule :=
  p465Alter p465Finite p465BaseRule

-- 从实际参考图取出规则的有限期可实施性及百期平均利润。
-- 此处只用平稳规则提供一个参考见证，离线决策仍允许一般规则。
theorem p465StationaryWitness :
    UniformStock.implementable p465Data p465BaseRule
      p465Data.periods [] p465Data.opening ∧
    UniformStock.total p465Data p465BaseRule /
      (p465Data.periods : ℝ) = 1001 / 3200 := by
  obtain ⟨a, hf, ho, hv⟩ := verified.2.2.1
  change UniformStock.Plan at a
  change a = UniformStock.Plan.fixedCycle p465Cycle at ho
  subst a
  change p465Cycle.threshold ≤ p465Cycle.level ∧
    Measurable p465Cycle.price ∧
    (∀ x, 0 ≤ p465Cycle.price x ∧ p465Cycle.price x ≤ 1) ∧
    UniformStock.implementable p465Data p465BaseRule
      p465Data.periods [] p465Data.opening at hf
  change (UniformStock.rate p465Data p465Cycle,
    UniformStock.total p465Data p465BaseRule /
      (p465Data.periods : ℝ)) =
      ((5 / 16 : ℝ), (1001 / 3200 : ℝ)) at hv
  exact ⟨hf.2.2.2, congrArg Prod.snd hv⟩

theorem p465FiniteRun :
    UniformStock.implementable p465Finite p465BaseRule
      p465Finite.periods [] p465Finite.opening ∧
    UniformStock.total p465Finite p465BaseRule = 1001 / 32 := by
  have ht := p465TaskTransfer p465BaseRule
    p465Data.periods [] p465Data.opening
  obtain ⟨hf, hv⟩ := p465StationaryWitness
  refine ⟨ht.2.mpr hf, ?_⟩
  have he : UniformStock.total p465Finite p465BaseRule =
      UniformStock.total p465Data p465BaseRule := ht.1
  rw [he]
  have hn : (p465Data.periods : ℝ) = 100 := by norm_num [p465Data]
  rw [hn] at hv
  linarith only [hv]

-- 第二坐标保留参考定义的真实上确界，不预设原稿上界正确。
noncomputable def p465FiniteValue : ℝ × ℝ :=
  (1001 / 3200, UniformStock.benchmark p465Finite - 1001 / 32)

theorem p465FiniteReference :
    (WholeReference.model ()).accepts p465Finite ∧
    PlanGraph.Reachable (WholeReference.model ()) p465Finite
      (.adaptive p465OfflineRule) p465FiniteValue := by
  refine ⟨verified.2.1, ?_⟩
  have hr := (p465AnyFiniteWitness p465Finite p465BaseRule
    rfl p465FiniteRun.1).1
  rw [p465FiniteRun.2] at hr
  have he : (1001 / 32 : ℝ) / (p465Finite.periods : ℝ) =
      1001 / 3200 := by
    norm_num [p465Finite, p465Data]
  rw [he] at hr
  exact hr

-- Fin 10 的下标加一对应原稿门店编号。
def p465Periods (e : Fin 10) : ℕ :=
  match e.val with
  | 0 => 100
  | 1 => 108
  | 2 => 120
  | 3 => 128
  | 4 => 128
  | 5 => 256
  | 6 => 256
  | 7 => 512
  | 8 => 512
  | _ => 1024

noncomputable def p465Store (e : Fin 10) : UniformStock.Input :=
  { p465Finite with
    periods := p465Periods e
    opening := if e = 0 then 1 / 8 else 0 }

theorem p465FirstStore : p465Store 0 = p465Finite := by
  simp [p465Store, p465Periods, p465Finite, p465Data]

def p465BusinessDomain (d : UniformStock.Input) : Prop :=
  let θ := (d.demandAtOne - d.halfWidth) / 2
  let z := -(d.purchaseCost * d.halfWidth) / d.closingRate
  0 < d.periods ∧
  0 < d.demandAtOne ∧ 0 < d.slope ∧ 0 < d.halfWidth ∧
  0 ≤ d.fixedCost ∧ 0 ≤ d.purchaseCost ∧ d.purchaseCost < 1 ∧
  0 ≤ d.closingBase ∧ 0 < d.closingRate ∧
  0 < d.demandAtOne - d.halfWidth ∧
  |d.opening| ≤ d.halfWidth ∧
  3 * d.halfWidth < d.demandAtOne ∧ d.halfWidth ≤ θ ∧
  d.slope * (1 - d.purchaseCost) < d.demandAtOne ∧
  d.purchaseCost < d.closingRate ∧
  -d.halfWidth ≤ z ∧ z ≤ 0 ∧
  2 * d.fixedCost ≤ p465G d θ - p465G d 0 ∧
  2 * d.fixedCost ≤ min (p465J d θ) (p465J d (-θ)) - p465J d z

theorem p465AllStoresValid (e : Fin 10) :
    p465BusinessDomain (p465Store e) := by
  have ht : 0 < p465Periods e := by
    unfold p465Periods
    split <;> norm_num
  by_cases he : e = 0
  · norm_num [p465BusinessDomain, p465Store, p465Finite, p465Data,
      p465G, p465J, he, p465Periods, abs_eq_max_neg, max_def, min_def]
  · norm_num [p465BusinessDomain, p465Store, p465Finite, p465Data,
      p465G, p465J, he, ht, abs_eq_max_neg, max_def, min_def]

-- 独立核验数值输入。标识可取门店下标，种子取下标加一。
-- θ=7/16，末期偏差为 −1/32，两项超额成本分别为 3/8 和 69/256。
-- 未给出的宿主生成函数及假想分布比较不参与本次数值推导。
theorem p465NumericInput :
    p465Store 0 = p465Finite ∧
    (∀ e : Fin 10, (p465Store e).periods = p465Periods e ∧
      0 < e.val + 1 ∧ p465BusinessDomain (p465Store e)) ∧
    (1 - p465Finite.purchaseCost) * p465Finite.demandAtOne -
      p465Finite.fixedCost - p465Finite.closingBase -
      p465Finite.closingRate * p465Finite.halfWidth / 2 = 5 / 16 := by
  refine ⟨p465FirstStore, fun e =>
    ⟨rfl, Nat.succ_pos _, p465AllStoresValid e⟩, ?_⟩
  norm_num [p465Finite, p465Data]

-- 主问题投影。a 是各店完整策略在 H₁ 上的截面。
-- L 为各店期望总利润，R 为其平均利润，U 为各店离线最优平均利润。
-- 十店目标按 objective 求和，首店第二坐标按 Reg_def 投影。
-- L、U 的求值、可测性及后续历史条件留给剩余模型。
-- 存在量化这些隐藏量只削弱必要条件，不附加最优性要求。
def p465OfflineProjection (p : WholeReference.Plan ())
    (v : WholeReference.Value ()) : Prop :=
  match p with
  | .fixedCycle _ => True
  | .adaptive r =>
      ∃ (a : Fin 10 → ℝ → UniformStock.Order)
        (L R U : Fin 10 → ℝ) (objectiveValue : ℝ),
        (∀ e, p465InitialSection (a e)) ∧
        (∀ h : ℝ, a 0 h = r [] h) ∧
        (∀ e, R e = L e / ((p465Store e).periods : ℝ)) ∧
        objectiveValue = ∑ e : Fin 10, R e ∧
        v.1 = R 0 ∧
        v.2 = ((p465Store 0).periods : ℝ) * (U 0 - R 0)

theorem p465InitialNecessary (r : UniformStock.Rule)
    (v : WholeReference.Value ())
    (h : p465OfflineProjection (.adaptive r) v) :
    p465InitialSection (r []) := by
  obtain ⟨a, L, R, U, obj, hall, hpublic, _, _, _, _⟩ := h
  intro x
  rw [← hpublic x]
  exact hall 0 x

-- 对任何其余九店、隐藏变量和收益补全，首店截面都须满足 Pi_def。
theorem p465OfflineSeparation (v : WholeReference.Value ()) :
    ¬ p465OfflineProjection (.adaptive p465OfflineRule) v := by
  intro h
  exact p465AlterViolates p465Finite p465BaseRule
    (p465InitialNecessary p465OfflineRule v h)

-- 单独给出与数值实例无关的宿主结论。
-- 只使用 Pi_def 在首期的全称限制，不依赖 U 或任何平稳辅助命题。
def p465PolicyRow (p : WholeReference.Plan ())
    (_v : WholeReference.Value ()) : Prop :=
  match p with
  | .adaptive r => p465InitialSection (r [])
  | .fixedCycle _ => True

theorem p465HostSeparation (d : UniformStock.Input)
    (r : UniformStock.Rule) (ht : d.task = .finite)
    (hd : (WholeReference.model ()).accepts d)
    (hf : UniformStock.implementable d r d.periods [] d.opening)
    (m : P465Model) :
    ¬ PlanGraph.Equivalent (WholeReference.model ())
      (Bound.atInput m d p465PolicyRow) := by
  intro heq
  obtain ⟨href, hbad⟩ := p465AnyFiniteWitness d r ht hf
  obtain ⟨x, hx, ho, _⟩ :=
    (heq.2 d hd (.adaptive (p465Alter d r))
      (UniformStock.total d r / (d.periods : ℝ),
        UniformStock.benchmark d - UniformStock.total d r)).mp href
  have hr := Bound.rowHolds m d p465PolicyRow x hx
  change m.observe d x = UniformStock.Plan.adaptive (p465Alter d r) at ho
  rw [ho] at hr
  exact hbad hr

-- 若仅比较可达行为，原平稳规则给出同一运行的延拓。
-- 它在所有库存上满足首期库存下界，并保留可达行动与期望总利润。
theorem p465ReachableExtension :
    p465InitialSection (p465BaseRule []) ∧
    (∀ (h : List UniformStock.Record) (x : ℝ),
      h ≠ [] ∨ x = p465Finite.opening →
      p465OfflineRule h x = p465BaseRule h x) ∧
    UniformStock.total p465Finite p465OfflineRule =
      UniformStock.total p465Finite p465BaseRule := by
  refine ⟨?_, fun h x hx =>
    p465AlterAgreement p465Finite p465BaseRule h x hx,
    p465AlterTotal p465Finite p465BaseRule⟩
  intro x
  refine ⟨zero_le_one, le_rfl, ?_⟩
  change x ≤ if x < (1 : ℝ) then 1 else x
  split
  · exact le_of_lt (by assumption)
  · exact le_rfl

-- 以下独立核验平稳辅助命题，不将其加入离线主问题。
-- 按 D0_def、demand_real、inv_dyn、h_def、profit_def 展开逐期利润。
noncomputable def p465SourceProfit (d : UniformStock.Input)
    (x : ℝ) (a : UniformStock.Order) (β : ℝ) : ℝ :=
  let q := d.demandAtOne + d.slope * (1 - a.price) + β
  let next := a.target - q
  a.price * q - d.fixedCost * (if x < a.target then 1 else 0) -
    d.purchaseCost * (a.target - x) -
    (d.closingBase + d.closingRate * |next|)

theorem p465SourceProfit_eq (d : UniformStock.Input)
    (x : ℝ) (a : UniformStock.Order) (β : ℝ) :
    p465SourceProfit d x a β =
      UniformStock.profit d x a (UniformStock.mean d a.price + β) := by
  by_cases h : x < a.target
  · simp only [p465SourceProfit, UniformStock.profit, UniformStock.mean,
      UniformStock.realCost, if_pos h]
    ring
  · simp only [p465SourceProfit, UniformStock.profit, UniformStock.mean,
      UniformStock.realCost, if_neg h]
    ring

-- tau_def 取严格晚于上次进货的最小进货期，首次从零开始。
def p465Arrival (orders : ℕ → Prop) (previous t : ℕ) : Prop :=
  IsLeast {j : ℕ | previous < j ∧ orders j} t

theorem p465Arrival_next (orders : ℕ → Prop) (n : ℕ) :
    p465Arrival orders n (n + 1) ↔ orders (n + 1) := by
  constructor
  · intro h
    exact h.1.2
  · intro h
    exact ⟨⟨Nat.lt_succ_self n, h⟩, fun _ hj => Nat.succ_le_of_lt hj.1⟩

-- 隐藏 π* 独立于公开方案，保留原稿允许的全部阈值。
-- I_def 明列 n=1。若前两期必进货，则首周期区间为 [1,2)。
-- 此时只有首期利润进入期望，均匀边际分布足以求值。
def p465SourceRows (d : UniformStock.Input) : Prop :=
  ∃ (θ z y I : ℝ) (s : UniformStock.Cycle)
    (orders : ℝ → ℕ → Prop),
    θ = (d.demandAtOne - d.halfWidth) / 2 ∧
    z = 0 ∧ y = d.demandAtOne + z ∧
    s.level = y ∧
    d.demandAtOne - θ ≤ s.threshold ∧ s.threshold ≤ s.level ∧
    (∀ x, s.price x = 1) ∧
    (let a := UniformStock.stationary s [] d.opening
     (∀ β, orders β 1 ↔ d.opening < a.target) ∧
     (∀ β ∈ Set.Icc (-d.halfWidth) d.halfWidth,
       let q := d.demandAtOne + d.slope * (1 - a.price) + β
       let x₂ := a.target - q
       orders β 2 ↔
         x₂ < (UniformStock.stationary s [⟨a, q⟩] x₂).target) ∧
     ((∀ β ∈ Set.Icc (-d.halfWidth) d.halfWidth,
         p465Arrival (orders β) 0 1 ∧ p465Arrival (orders β) 1 2) →
       I = UniformStock.avg d
         (fun β => ∑ _t in Finset.Ico (1 : ℕ) 2,
           p465SourceProfit d d.opening a β) + d.fixedCost)) ∧
    I = (1 - d.purchaseCost) * d.demandAtOne - p465G d z

theorem p465SourceRows_fragment (d : UniformStock.Input)
    (h : p465SourceRows d) : p465Fragment d := by
  obtain ⟨θ, z, y, I, s, orders, hθ, hz, hy, hs, hlo, hhi,
    hp, hrun, hI⟩ := h
  let a := UniformStock.stationary s [] d.opening
  obtain ⟨ho₁, ho₂, hpay⟩ := hrun
  let first := p465Arrival (orders 0) 0 1
  let second := fun β => first ∧ p465Arrival (orders β) 1 2
  have hf : first ↔ d.opening < a.target :=
    (p465Arrival_next (orders 0) 0).trans (ho₁ 0)
  refine ⟨θ, z, y, s, a, first, second, I,
    hθ, hz, hy, hs, hlo, hhi, hp, rfl, hf, ?_, ?_, hI⟩
  · intro β hβ
    exact and_congr Iff.rfl
      ((p465Arrival_next (orders β) 1).trans (ho₂ β hβ))
  · intro hτ
    have harr : ∀ β ∈ Set.Icc (-d.halfWidth) d.halfWidth,
        p465Arrival (orders β) 0 1 ∧ p465Arrival (orders β) 1 2 := by
      intro β hβ
      exact ⟨(p465Arrival_next (orders β) 0).mpr
        ((ho₁ β).mpr (hf.mp hτ.1)), (hτ.2 β hβ).2⟩
    have hi := hpay harr
    have hone : Finset.Ico (1 : ℕ) 2 = {1} := by decide
    simp only [hone, Finset.sum_singleton, p465SourceProfit_eq] at hi
    exact hi

-- θ=7/16，故 s*≥9/16。初始库存和次期库存都至多为 1/8。
-- 首期利润期望 11/32 加回固定费得到 13/32，闭式要求 3/8。
theorem p465AuxiliaryImpossible : ¬ p465SourceRows p465Data := by
  intro h
  exact verified.2.2.2.1 (p465SourceRows_fragment p465Data h)

noncomputable def p465AuxiliaryCandidate (m : P465Model) : P465Model :=
  Bound.atInput m p465Data (fun _ _ => p465SourceRows p465Data)

theorem p465AuxiliaryResult : ∀ m : P465Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model ())
      (p465AuxiliaryCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2.2.2 (p465AuxiliaryCandidate m)
  intro x hx _
  exact p465SourceRows_fragment p465Data
    (Bound.rowHolds m p465Data (fun _ _ => p465SourceRows p465Data) x hx)

-- 主证只接入离线决策空间及其收益投影。
-- 保留其余模型的输入接受条件、隐藏变量、公开观察及精确目标。
-- Bound.atInput 使用冻结表的最大化方向。
noncomputable def p465Candidate (m : P465Model) : P465Model :=
  Bound.atInput m p465Finite p465OfflineProjection

theorem strictResult : ∀ m : P465Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model ()) (p465Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  intro heq
  obtain ⟨hd, href⟩ := p465FiniteReference
  obtain ⟨x, hx, ho, hv⟩ :=
    (heq.2 p465Finite hd (.adaptive p465OfflineRule) p465FiniteValue).mp href
  have hr := Bound.rowHolds m p465Finite p465OfflineProjection x hx
  change m.observe p465Finite x = UniformStock.Plan.adaptive p465OfflineRule at ho
  change m.value p465Finite x = p465FiniteValue at hv
  rw [ho, hv] at hr
  exact p465OfflineSeparation p465FiniteValue hr

end
#print axioms strictResult
