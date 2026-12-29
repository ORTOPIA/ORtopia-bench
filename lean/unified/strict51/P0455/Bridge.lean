import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 主生产商共同域的解释。 Ω→p.Outcome，ℚ→d.law，Āτ→d.forecast d.procurement，(w,λ)→y.plan，逐状态计算截断采购量、付款及利润，按初始可测事件积分记录预算和最大化收益。
-- ROWS: f02,f07,f08,f09,f31,f01,f06,f10,f13,f14,f15,f16,f17,f18,f19,f20,f22,f23,f24,f32,f37
-- CAVEAT: 采用一般金融输入域及参考模型的可积性约定。f37 是独立的零售商断言，四状态反例否定其共同标量结论，不能将它或最优性刻画强加为生产商可行条件。

open MeasureTheory

def p455SourceQuantity {p : Parameter} (d : Input p) (x : Plan p)
    (w : p.Outcome) : ℝ :=
  max ((d.forecast d.procurement w - (1 + x.multiplier) * x.price w) /
    (2 * d.slope)) 0

def p455SourceBudgetValue {p : Parameter} (d : Input p)
    (x : Plan p) (v : Value p) : Prop :=
  ∀ a : Set p.Outcome, @MeasurableSet _ (history d 0) a →
    (∫ w in a, x.price w * p455SourceQuantity d x w ∂d.law) ≤
      (∫ _w in a, d.budget ∂d.law) ∧
    v a = ∫ w in a,
      (x.price w - d.cost d.procurement) *
        p455SourceQuantity d x w ∂d.law

theorem p455SourceDerivation {p : Parameter} (d : Input p)
    (y : P455Lift p) (hy : p455PricingClauses d y) :
    p455SourceBudgetValue d y.plan ((p455Producer p).value d y) := by
  classical
  rcases hy with ⟨_, _, _, hr, _, _, hb⟩
  have he : ∀ᵐ w ∂d.law,
      y.bill w = y.plan.price w * p455SourceQuantity d y.plan w ∧
      y.gain w = (y.plan.price w - d.cost d.procurement) *
        p455SourceQuantity d y.plan w := by
    refine hr.mono ?_
    intro w hw
    rcases hw with ⟨hz, hq, hbill, _, hgain⟩
    have hqty : y.q w = p455SourceQuantity d y.plan w := by
      rw [hq, hz, p455SourceQuantity]
    constructor
    · rw [hbill, hqty]
    · rw [hgain, hqty]
  intro a ha
  constructor
  · have hpay :
        (∫ w in a, y.plan.price w * p455SourceQuantity d y.plan w ∂d.law) =
          ∫ w in a, y.bill w ∂d.law := by
      apply integral_congr_ae
      apply ae_restrict_of_ae
      exact he.mono fun _ h => h.1.symm
    exact hpay.le.trans (hb a ha)
  · have hprofit :
        (∫ w in a, y.gain w ∂d.law) =
          ∫ w in a, (y.plan.price w - d.cost d.procurement) *
            p455SourceQuantity d y.plan w ∂d.law := by
      apply integral_congr_ae
      apply ae_restrict_of_ae
      exact he.mono fun _ h => h.2
    simpa only [p455Producer, if_pos ha] using hprofit

def p455WholeCandidate (p : Parameter) :
    ModelJudge.Model (Input p) (Plan p) (Value p) :=
  Bound.restrict (p455Producer p) p455SourceBudgetValue

theorem p455WholeCandidate_eq (p : Parameter) :
    p455WholeCandidate p = p455Producer p := by
  have hf : (p455WholeCandidate p).feasible =
      (p455Producer p).feasible := by
    funext d y
    apply propext
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, p455SourceDerivation d y h⟩
  change ModelJudge.Model.mk (p455Producer p).Raw
    (p455Producer p).accepts (p455WholeCandidate p).feasible
    (p455Producer p).observe (p455Producer p).value
    (p455WholeCandidate p).sense = p455Producer p
  rw [hf]
  rfl

-- f32 在两个初始原子上的无约束付款为 3/2、5/2，均严格超过预算 1。
-- f37 若成立，两个原子的条件付款均为 1，截断前的数量也必须为 1。
-- 因而共同零售标量分别被迫为 1、3。该矛盾不改变 f23 明列的可行域。
theorem p455SeparateRetailFailure :
    validInput p455Data ∧
    (model p455Parameter).feasible p455Data p455Menu ∧
    (model p455Parameter).value p455Data p455Menu =
      (fun _ => (0 : ℝ)) ∧
    p455Binding p455Data p455Menu ∧
    ¬p455RetailBranch p455Data p455Menu := by
  exact ⟨p455Valid, p455Feasible, p455Value, p455Active, p455Impossible⟩

theorem sharedPricedProducer : ∀ p : Parameter,
    PlanGraph.Strict.AllFeasible (WholeReference.model p)
      (p455WholeCandidate p) := by
  intro p
  apply PlanGraph.Strict.allFeasible_iff.mpr
  rw [p455WholeCandidate_eq p]
  exact p455PricingGraph p

-- 下面比较带合法原输入见证的整图。只将 f31 用于输入有效性检查。
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

namespace Market455

def price (t : ℝ) : P455State → ℝ :=
  if t < 1 then fun _ => 5 else p455Last

def predicted (t : ℝ) : P455State → ℝ :=
  if t < 1 then fun _ => 5 else p455Base

def data : Input p455Parameter where
  law := p455Law
  market := price
  size := p455Size
  cost := fun t => t
  forecast := predicted
  finish := 1
  procurement := 1
  budget := 1
  slope := 1

theorem sees {p : Parameter} (d : Input p) (t z : ℝ) (hz : 0 ≤ z) (h : z ≤ t) :
    @Measurable _ _ (history d t) _ (d.market z) := by
  intro a ha
  have hl : MeasurableSpace.comap (d.market z) (inferInstance : MeasurableSpace ℝ) ≤
      history d t :=
    le_iSup (fun y : {s : ℝ // 0 ≤ s ∧ s ≤ t} =>
      MeasurableSpace.comap (d.market y.val) (inferInstance : MeasurableSpace ℝ))
        ⟨z,hz,h⟩
  exact hl _ ⟨a, ha, rfl⟩

theorem lastSeen : @Measurable P455State ℝ (history data 1) _ p455Last := by
  have h := sees data 1 1 zero_le_one le_rfl
  simpa only [data,price,if_neg (lt_irrefl _)] using h

theorem asBase : p455Base = fun w => if p455Last w = 4 then 4 else 6 := by
  funext w
  cases w <;> norm_num [p455Base,p455Last]

theorem baseSeen : @Measurable P455State ℝ (history data 1) _ p455Base := by
  rw [asBase]
  letI := history data 1
  exact Measurable.ite (lastSeen (measurableSet_singleton (4:ℝ)))
    measurable_const measurable_const

theorem information : history data 1 = history p455Data 2 := by
  apply le_antisymm
  · apply iSup_le
    intro z a ha
    obtain ⟨b, hb, rfl⟩ := ha
    change @MeasurableSet _ (history p455Data 2) (price z.val ⁻¹' b)
    unfold price
    split
    · exact measurable_const hb
    · have h := sees p455Data 2 2 (by norm_num) le_rfl
      have h' : @Measurable P455State ℝ (history p455Data 2) _ p455Last := by
        simpa only [p455Data,p455Market,if_neg (lt_irrefl _)] using h
      exact h' hb
  · apply iSup_le
    intro z a ha
    obtain ⟨b, hb, rfl⟩ := ha
    change @MeasurableSet _ (history data 1) (p455Market z.val ⁻¹' b)
    unfold p455Market
    split
    · exact baseSeen hb
    · exact lastSeen hb

theorem early {t : ℝ} (ht : t < 1) (a : Set P455State)
    (ha : @MeasurableSet _ (history data t) a) :
    a = Set.univ ∨ a = ∅ := by
  have hp : ∀ i j, i ∈ a ↔ j ∈ a := by
    intro i j
    have hle : history data t ≤ p455PairSpace i j := by
      unfold history
      apply iSup_le
      intro z b hb
      rcases hb with ⟨s, _, rfl⟩
      change (price z.val i ∈ s ↔ price z.val j ∈ s)
      simp [price,lt_of_le_of_lt z.property.2 ht]
    exact hle a ha
  by_cases hu : P455State.u ∈ a
  · exact Or.inl (Set.eq_univ_of_forall (fun w => (hp _ w).mp hu))
  · right
    ext w
    simp [(mt (hp w _).mp hu)]

theorem forecastIntegral {t : ℝ} (ht : t ≤ 1) (a : Set P455State)
    (ha : @MeasurableSet _ (history data t) a) :
    (∫ w in a, predicted t w ∂p455Law) = ∫ w in a, p455Size w ∂p455Law := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [information] at ha
    simpa only [predicted, if_neg (lt_irrefl _)] using p455ForecastIntegral 2 a ha
  · rcases early ht' a ha with rfl | rfl <;>
      rw [p455Integral,p455Integral] <;> norm_num [predicted,ht',p455Size]

theorem marketIntegral (s t : ℝ) (hst : s ≤ t)
    (a : Set P455State) (ha : @MeasurableSet _ (history data s) a) :
    (∫ w in a, price t w ∂p455Law) = ∫ w in a, price s w ∂p455Law := by
  by_cases hs : s < 1
  · by_cases ht : t < 1
    · simp [price, hs, ht]
    · rcases early hs a ha with rfl | rfl <;>
        rw [p455Integral,p455Integral] <;> norm_num [price,ht,hs,p455Last]
  · have ht : ¬ t < 1 := fun h => hs (lt_of_le_of_lt hst h)
    simp [price,hs,ht]

theorem accepted : validInput data := by
  refine ⟨p455Probability, zero_lt_one, zero_le_one, le_rfl, zero_lt_one, ?_,
    p455FullMeasurable p455Size, p455Integrable p455Law p455Size, ?_, ?_, ?_, ?_⟩
  · intro w
    change 0 ≤ p455Size w
    cases w <;> norm_num [p455Size]
  · change ¬@Measurable P455State ℝ (history data 1) _ p455Size
    rw [information]
    exact p455NotRevealed
  · intro t _ ht
    change t ≤ 1 at ht
    refine ⟨?_, p455Integrable p455Law (predicted t), ?_, forecastIntegral ht,
      p455FullMeasurable (price t), p455Integrable p455Law (price t)⟩
    · change @Measurable P455State ℝ (history data t) _ (predicted t)
      rcases ht.eq_or_lt with rfl | ht'
      · simpa [predicted] using baseSeen
      · simp only [predicted,if_pos ht']
        exact measurable_const
    · intro w
      change t ≤ predicted t w
      unfold predicted
      split
      · change t ≤ (5:ℝ)
        linarith
      · cases w <;> simp only [p455Base] <;> linarith
  · intro s t _ hst _
    exact ⟨hst, marketIntegral s t hst⟩
  · change ¬(∀ a : Set P455State, @MeasurableSet _ (history data 1) a →
      ∀ b : Set ℝ, MeasurableSet b →
        p455Law (a ∩ p455Size ⁻¹' b) = p455Law a * p455Law (p455Size ⁻¹' b))
    rw [information]
    exact p455Dependent

theorem feasible : (model p455Parameter).feasible data p455Menu := by
  have he : data.forecast data.procurement = p455Base := by norm_num [data,predicted]
  have hp : payment data p455Menu = payment p455Data p455Menu := by
    funext w
    unfold payment ordered
    rw [he]
    rfl
  refine ⟨p455Feasible.1, p455Feasible.2.1, measurable_const,
      p455Integrable p455Law _, p455Integrable p455Law _, ?_⟩
  intro a ha
  rw [hp]
  rcases early (show (0:ℝ) < 1 from zero_lt_one) a ha with rfl | rfl
  · exact p455Feasible.2.2.2.2.2 Set.univ (@MeasurableSet.univ _ (history p455Data 0))
  · exact p455Feasible.2.2.2.2.2 ∅ (@MeasurableSet.empty _ (history p455Data 0))

/-- The conditional mean is tested on *all* initial events. -/
def claimClass {p : Parameter} (d : Input p) (g : p.Outcome → ℝ) : Prop :=
  @Measurable _ _ (history d d.procurement) _ g ∧ Integrable g d.law ∧
  ∀ a : Set p.Outcome, @MeasurableSet _ (history d 0) a →
    (∫ w in a, g w ∂d.law) = 0

/-- Permit even path-dependent dates and anticipative holdings. Starting from
    zero capital, every finite trading gain is a sum of price increments. -/
def gain {p : Parameter} (d : Input p) (n : ℕ)
    (date lots : ℕ → p.Outcome → ℝ) (w : p.Outcome) :=
  ∑ i in Finset.range n,
    lots i w * (d.market (date (i+1) w) w - d.market (date i w) w)

/-- Closure in probability. Approximation may use different finite calendars
    for each requested accuracy. The original predictable integrals form a
    smaller class than this relaxation. -/
def approximable {p : Parameter} (d : Input p) (g : p.Outcome → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ENNReal, 0 < δ →
    ∃ (n : ℕ) (date lots : ℕ → p.Outcome → ℝ),
      d.law {w | ε ≤ |gain d n date lots w - g w|} < δ

def complete {p : Parameter} (d : Input p) : Prop :=
  ∀ g : p.Outcome → ℝ, claimClass d g → approximable d g

def payoff (w : P455State) : ℝ := if p455Last w = 5 then -3 else 1

theorem qualifies : claimClass data payoff := by
  refine ⟨?_,p455Integrable p455Law _,?_⟩
  · letI := history data 1
    exact Measurable.ite (lastSeen (measurableSet_singleton (5:ℝ)))
      measurable_const measurable_const
  · intro a ha
    change (∫ w in a, payoff w ∂p455Law) = _
    rcases early zero_lt_one a ha with rfl | rfl <;>
      rw [p455Integral] <;> norm_num [payoff,p455Last]

theorem atom : 0 < p455Law {P455State.r} := by
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  have hi := p455Integral {P455State.r} (fun _ => 1)
  rw [integral_const, Measure.restrict_apply_univ, hz] at hi
  norm_num [Set.indicator] at hi

theorem constantPath (t : ℝ) : data.market t P455State.r = 5 := by
  unfold data
  simp [price,p455Last]
  split <;> rfl

theorem pathGain (n : ℕ) (date lots : ℕ → P455State → ℝ) :
    gain data n date lots P455State.r = 0 := by
  unfold gain
  apply Finset.sum_eq_zero
  intro i _
  rw [constantPath,constantPath,sub_self,mul_zero]

theorem notComplete : ¬ complete data := by
  intro hc
  obtain ⟨n,t,h,ht⟩ := hc payoff qualifies 1 zero_lt_one _ atom
  apply not_lt_of_ge _ ht
  change p455Law {P455State.r} ≤ p455Law {w | (1:ℝ) ≤ |gain data n t h w - payoff w|}
  apply measure_mono
  intro w hw
  change w = P455State.r at hw
  subst w
  change (1:ℝ) ≤ |gain data n t h P455State.r - payoff P455State.r|
  rw [pathGain]
  norm_num [payoff,p455Last]

/-- The original four-state market from Fragment is a positive check for f31.
    Its procurement claims of conditional mean zero vanish identically. -/
theorem commonExample : complete p455Data := by
  intro g hg ε he δ hd
  have hz := p455ZeroClaim g hg.1 hg.2.2
  subst g
  refine ⟨0,fun _ _ => 0,fun _ _ => 0, ?_⟩
  simpa [gain,not_le.mpr he] using hd

open Filter
open scoped Topology

/-- The terminal payoff and its almost-sure version need not agree pointwise.
    In probability, any sequence of simple stochastic integrals is admitted. -/
def integralVersion {p : Parameter} (d : Input p) (g : p.Outcome → ℝ) : Prop :=
  ∃ (v : p.Outcome → ℝ) (n : ℕ → ℕ)
    (t θ : ℕ → ℕ → p.Outcome → ℝ), v =ᵐ[d.law] g ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => d.law {w | ε ≤ |gain d (n k) (t k) (θ k) w - v w|}) atTop (𝓝 0)

def f31 {p : Parameter} (d : Input p) : Prop :=
  ∀ g : p.Outcome → ℝ, claimClass d g → integralVersion d g

theorem limitApprox {p : Parameter} (d : Input p) (hf : f31 d) : complete d := by
  intro g hg ε he δ hd
  obtain ⟨v,n,t,θ,hv,ht⟩ := hf g hg
  obtain ⟨k,hk⟩ := ((ht ε he).eventually (gt_mem_nhds hd)).exists
  refine ⟨n k,t k,θ k,?_⟩
  have hEq : {w | ε ≤ |gain d (n k) (t k) (θ k) w - g w|} =ᵐ[d.law]
             {w | ε ≤ |gain d (n k) (t k) (θ k) w - v w|} := by
    refine hv.mono ?_
    intro w hw
    change (ε ≤ |gain d (n k) (t k) (θ k) w - g w|) =
           (ε ≤ |gain d (n k) (t k) (θ k) w - v w|)
    rw [show v w = g w from hw]
  rw [measure_congr hEq]
  exact hk

theorem noMarket : ¬ f31 data := fun h => notComplete (limitApprox data h)

theorem jointMarket : f31 p455Data := by
  intro g hg
  have hz := p455ZeroClaim g hg.1 hg.2.2
  subst g
  refine ⟨fun _ => 0,fun _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,
    Filter.EventuallyEq.rfl,?_⟩
  intro ε he
  simp [gain,not_le.mpr he]

/-- Transport complete *legal* inputs along the public input projection. An
    arbitrary private witness must retain its input. No restriction is imposed
    on the pricing decisions by a statement about the financial market. -/
def transport {p : Parameter} {I : Type} (project : I → Input p)
    (m : ModelJudge.Model I (Plan p) (Value p)) :
    ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => Σ i : {i : I // m.accepts i ∧ project i = d}, m.Raw i.val
  accepts := fun d => ∃ i, m.accepts i ∧ project i = d
  feasible := fun _ z => m.feasible z.1.val z.2
  observe := fun _ z => m.observe z.1.val z.2
  value := fun _ z => m.value z.1.val z.2
  sense := m.sense

open SourceKernel
variable {I X D : Type}
abbrev Sem (I X D : Type) :=
  Contract I X (Plan p455Parameter) (Value p455Parameter) D

def interpret (project : I → Input p455Parameter) (k : Sem I X D) : Sem I X D :=
  { k with valid := fun i j x => k.valid i j x ∧ (j = 30 → f31 (project i)) }

theorem occurrence : (30, Role.domain, c30) ∈ indexedSheet.rows := by
  simp only [indexedSheet, List.cons_append, List.nil_append]
  repeat' first | exact List.Mem.head _ | apply List.Mem.tail

theorem noInput (project : I → Input p455Parameter) (k : Sem I X D) (i : I)
    (ha : (executable (interpret project k) indexedSheet).accepts i) :
    project i ≠ data := by
  have h : f31 (project i) := (ha.2 _ occurrence rfl).2 rfl
  intro hi
  rw [hi] at h
  exact noMarket h

theorem pair : PlanGraph.Reachable (WholeReference.model p455Parameter)
    data p455Menu (fun _ => 0) := by
  refine ⟨p455Menu, feasible, rfl, ?_⟩
  funext a
  simp [WholeReference.model,profit,data,p455Menu]

theorem differs (project : I → Input p455Parameter) (k : Sem I X D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p455Parameter)
      (transport project (executable (interpret project k) indexedSheet)) := by
  intro he
  obtain ⟨z,_⟩ := ((PlanGraph.Strict.allFeasible_iff.mp he).2 data accepted _ _).mp pair
  exact noInput project k z.1.val z.1.property.1 z.1.property.2

theorem namedStrict (project : I → Input p455Parameter) (k : Sem I X D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p455Parameter)
      (transport project (source (interpret project k) namedSheet)) := by
  have h := differs project k
  rw [← checkedSlots, equivalentModel] at h
  exact h


/-- Same outcome space and full sigma-field as the reference; financial
    histories are generated by the recorded security process. The forecasting
    version is public, extra original input coordinates remain private. -/
structure Original (E : Type) where
  probability : Measure P455State
  security : ℝ → P455State → ℝ
  demand : P455State → ℝ
  productionCost : ℝ → ℝ
  prediction : ℝ → P455State → ℝ
  liquidation : ℝ
  purchase : ℝ
  limit : ℝ
  coefficient : ℝ
  extra : E

def project {E : Type} (i : Original E) : Input p455Parameter where
  law := i.probability
  market := i.security
  size := i.demand
  cost := i.productionCost
  forecast := i.prediction
  finish := i.liquidation
  procurement := i.purchase
  budget := i.limit
  slope := i.coefficient

theorem fieldsAvailable {E : Type} (e : E) (d : Input p455Parameter) :
    ∃ i : Original E, project i = d :=
  ⟨⟨d.law,d.market,d.size,d.cost,d.forecast,d.finish,d.procurement,d.budget,d.slope,e⟩,rfl⟩


end Market455

theorem sharedProducer (p : Parameter) :
    PlanGraph.Strict.AllFeasible (WholeReference.model p) (p455Producer p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (p455PricingGraph p)

def legalProducer (p : Parameter) :
    ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { p455Producer p with accepts := fun d => validInput d ∧ Market455.f31 d }

theorem sharedLegalGraph {p : Parameter} (d : Input p)
    (hd : validInput d) (hf : Market455.f31 d) (x : Plan p) (v : Value p) :
    PlanGraph.Reachable (WholeReference.model p) d x v ↔
      PlanGraph.Reachable (Market455.transport id (legalProducer p)) d x v := by
  rw [(p455PricingGraph p).2 d hd x v]
  constructor
  · rintro ⟨y,hy,ho,hv⟩
    exact ⟨⟨⟨d, ⟨hd,hf⟩,rfl⟩, y⟩, hy, ho, hv⟩
  · rintro ⟨⟨⟨i,_,hi⟩,y⟩,hy,ho,hv⟩
    change i = d at hi
    subst i
    exact ⟨y,hy,ho,hv⟩

theorem strictResult :
  ∀ (E X D : Type)
    (k : SourceKernel.Contract (Market455.Original E) X (WholeReference.Plan p455Parameter)
      (WholeReference.Value p455Parameter) D),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p455Parameter)
      (Market455.transport Market455.project
        (SourceKernel.executable (Market455.interpret Market455.project k) indexedSheet)) :=
    fun _ _ _ k => Market455.differs Market455.project k
end
#print axioms strictResult
#print axioms Market455.namedStrict
#print axioms Market455.accepted
#print axioms Market455.jointMarket
#print axioms sharedProducer
#print axioms sharedLegalGraph
