import Bound
import Fragment

open WholeReference MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace History496

/-- Fully pooling at zero. Change only the second price at the product
    history (0,0,none), which the reference never tests. -/
def quote (p q : ℝ) (w : Winner) : ℝ :=
  if w = none ∧ p = 0 ∧ q = 0 then -1 else 0

def plan : Strategies where
  first := fun _ _ => Measure.dirac (0 : ℝ)
  second := fun _ p q w => Measure.dirac (quote p q w)
  posterior := fun _ _ => 0

theorem probability : probabilityStrategies plan := by
  refine ⟨?_, ?_, ?_⟩
  · intro i c
    simp [plan]
  · intro i p q w
    simp [plan]
  · intro i w A _
    have hw : MeasurableSet {z : ℝ × ℝ | w = none} := by
      by_cases hw : w = none <;> simp [hw]
    have h : MeasurableSet {z : ℝ × ℝ | w = none ∧ z.1 = 0 ∧ z.2 = 0} :=
      hw.inter
        ((measurable_fst (measurableSet_singleton (0 : ℝ))).inter
          (measurable_snd (measurableSet_singleton (0 : ℝ))))
    simp only [plan, quote, apply_ite (fun t => Measure.dirac t A)]
    exact Measurable.ite h measurable_const measurable_const

theorem bayes : consistent 0 plan := by
  intro i
  refine ⟨measurable_const, ?_, ?_⟩
  · intro p
    exact ⟨le_rfl, zero_le_one⟩
  · intro A _
    simp [plan]

theorem proper (i : Firm) (p q : ℝ) (w : Winner) (h : supportHistory i p q w) :
    ¬ (w = none ∧ p = 0 ∧ q = 0) := by
  rintro ⟨rfl, rfl, rfl⟩
  norm_num [supportHistory] at h

theorem second (i : Firm) (p q : ℝ) (w : Winner) (a : ℝ)
    (h : ¬ (w = none ∧ p = 0 ∧ q = 0)) : secondValue plan i p q w a = 0 := by
  change (∫ v, returnAt plan i p q w a v ∂Measure.dirac (quote p q w)) = 0
  rw [integral_dirac, quote, if_neg h]
  simp [returnAt, monopoly]

theorem cont : continuationOptimal plan := by
  intro i p q w hw
  have h := proper i p q w hw
  have h' : ¬ (w = none ∧ q = 0 ∧ p = 0) := fun e => h ⟨e.1, e.2.2, e.2.1⟩
  have hc : competition plan i q w = 1 := by simp [competition, plan]
  simp only [hc, second i p q w 1 h]
  refine ⟨p496DiracIntegrable _ _, ?_⟩
  intro v
  have hv : returnAt plan i p q w 1 v = v * sale v 0 := by
    simp [returnAt, plan, quote, h', integral_dirac]
  rw [hv, mul_comm]
  exact p496AgainstZero _

theorem after (i : Firm) (c t : Short) (p q : ℝ) (w : Winner)
    (h : ¬ (w = none ∧ p = 0 ∧ q = 0)) : afterSale plan i c t p q w = 0 := by
  simp [afterSale, fun a => second i p q w a h]

theorem total (i : Firm) (c t : Short) (p : ℝ) :
    twoPeriods plan i c t p 0 = sale p 0 * p := by
  have hw (j : Firm) : afterSale plan i c t p 0 (some j) = 0 :=
    after _ _ _ _ _ _ (by simp)
  by_cases hp : p = 0
  · subst p
    norm_num [twoPeriods, hw, sale]
  · have hn := after i c t p 0 none (by simp [hp])
    simp [twoPeriods, hw, hn]

theorem first (i : Firm) (c : Short) (p : ℝ) :
    firstReturn 0 plan i c p = sale p 0 * p := by
  simp only [firstReturn, zero_mul, zero_add, sub_zero, one_mul]
  change (∫ q, twoPeriods plan i c false p q ∂Measure.dirac (0 : ℝ)) = _
  rw [integral_dirac, total]

theorem profits (i : Firm) (c : Short) : interim 0 plan i c = 0 := by
  change (∫ p, firstReturn 0 plan i c p ∂Measure.dirac (0 : ℝ)) = 0
  rw [integral_dirac, first, mul_zero]

theorem initial : initialOptimal 0 plan := by
  intro i c
  refine ⟨p496DiracIntegrable _ 0, ?_⟩
  intro p
  refine ⟨fun t => p496DiracIntegrable _ 0, ?_⟩
  rw [first, profits]
  exact p496AgainstZero p

theorem feasible : (WholeReference.model ()).feasible 0 plan := by
  refine ⟨probability, bayes, cont, ?_, initial⟩
  intro i p q w b _ _
  exact p496DiracIntegrable _ _

theorem point : ModelJudge.Attains (WholeReference.model ()) 0 plan
    (fun _ _ => (0 : ℝ)) :=
  ⟨⟨le_rfl, zero_le_one⟩, plan, feasible, rfl, funext fun i => funext (profits i)⟩

/-- def_sig1. Preserve each first law under inclusion of P into the reals. -/
def p496FirstLaws (P : Set ℝ) (s : Strategies) : Prop :=
  ∀ i : Firm, ∀ c : Short, ∃ μ : Measure P,
    μ univ = 1 ∧
    ∀ B : Set ℝ, MeasurableSet B →
      s.first i c B = μ ((fun x : P => x.val) ⁻¹' B)

theorem p496DiracInDomain {P : Set ℝ} {s : Strategies}
    (h : p496FirstLaws P s) (i : Firm) (c : Short) (p : ℝ)
    (hp : s.first i c = Measure.dirac p) : p ∈ P := by
  obtain ⟨μ, _, hpush⟩ := h i c
  have he := hpush {p} (measurableSet_singleton p)
  by_contra hout
  have hempty : (fun x : P => x.val) ⁻¹' ({p} : Set ℝ) = ∅ := by
    ext x
    constructor
    · intro hx
      have hx' : x.val = p := hx
      exact (hout (hx' ▸ x.property)).elim
    · intro hx
      exact False.elim hx
  rw [hp, hempty] at he
  simp [Measure.dirac_apply] at he


/-- def_sig2, restricted to the same no-sale histories. -/
def secondLaws (P : Set ℝ) (s : Strategies) : Prop :=
  ∀ i p q, p ∈ P → q ∈ P → ∃ μ : Measure P, μ univ = 1 ∧
    ∀ B : Set ℝ, MeasurableSet B →
      s.second i p q none B = μ ((fun x : P => x.val) ⁻¹' B)

theorem priced (P : Set ℝ) (h₀ : (0 : ℝ) ∈ P) (h : secondLaws P plan) :
    (-1 : ℝ) ∈ P := by
  obtain ⟨μ, _, push⟩ := h false 0 0 h₀ h₀
  have eq := push {-1} (measurableSet_singleton _)
  by_contra hn
  have he : (fun x : P => x.val) ⁻¹' ({-1} : Set ℝ) = ∅ := by
    ext x
    constructor
    · intro hx
      have hx' : x.val = -1 := hx
      exact (hn (hx' ▸ x.property)).elim
    · intro hx
      exact False.elim hx
  rw [he] at eq
  simp [plan, quote, Measure.dirac_apply] at eq

/-- def_q and the no-sale case of def_U for firm 1. Both capacities are
    untouched. No posterior is involved in this case. -/
def proceeds (μ ν : Measure ℝ) : ℝ :=
  ∫ p, (∫ q, p * sale p q ∂ν) ∂μ

/-- H = P × P × O. An empty seller leaves both capacities intact.
    On this branch con_seq2 includes pure deviations to every price in P.
    Keep only instances at which both displayed expectations exist. -/
def bestNoSale (P : Set ℝ) (s : Strategies) : Prop :=
  ∀ p q v : ℝ, p ∈ P → q ∈ P → v ∈ P →
    let μ := s.second false p q none
    let ν := s.second true q p none
    Integrable (fun x => ∫ y, x * sale x y ∂ν) μ →
    (∀ x, Integrable (fun y => x * sale x y) ν) →
    proceeds (Measure.dirac v) ν ≤ proceeds μ ν

theorem profitable :
    proceeds (plan.second false 0 0 none) (plan.second true 0 0 none) = -(1/2) ∧
    proceeds (Measure.dirac 0) (plan.second true 0 0 none) = 0 := by
  norm_num [proceeds, plan, quote, integral_dirac, sale]

theorem denied (P : Set ℝ) (h₁ : p496FirstLaws P plan) (hs : secondLaws P plan) (h₂ : bestNoSale P plan) :
    False := by
  have h₀ : (0 : ℝ) ∈ P := p496DiracInDomain h₁ false false _ rfl
  by_cases hm : (-1 : ℝ) ∈ P
  case neg => exact hm (priced P h₀ hs)
  have e := h₂ 0 0 0 h₀ h₀ h₀ (p496DiracIntegrable _ _) (fun x => p496DiracIntegrable _ _)
  rw [profitable.1, profitable.2] at e
  norm_num at e

abbrev Residual (X D : Type) :=
  SourceKernel.Contract (WholeReference.Input ()) X
    (WholeReference.Plan ()) (WholeReference.Value ()) D

variable {X D : Type}

def mapped (P : Set ℝ) (k : Residual X D) : Residual X D := { k with
  definitionHolds := fun a x i v => k.definitionHolds a x i v ∧
    (i = 9 → p496FirstLaws P (k.observe a x)) ∧ (i = 10 → secondLaws P (k.observe a x))
  holds := fun a x i v => k.holds a x i v ∧
    (i = 26 → bestNoSale P (k.observe a x))
}

theorem sig1 : (9, SourceKernel.Role.definition, t9) ∈ namedSheet.rows :=
  List.get_mem namedSheet.rows 9 (by decide)
theorem sig2 : (10, SourceKernel.Role.definition, t10) ∈ namedSheet.rows :=
  List.get_mem namedSheet.rows 10 (by decide)
theorem seq2 : (26, SourceKernel.Role.constraint, t26) ∈ namedSheet.rows :=
  List.get_mem namedSheet.rows 26 (by decide)

theorem absent (P : Set ℝ) (k : Residual X D) (v : WholeReference.Value ()) :
    ¬ PlanGraph.Reachable (SourceKernel.source (mapped P k) namedSheet) 0 plan v := by
  rintro ⟨x, hx, ho, _⟩
  have h₁ := (hx.2.1 _ sig1 rfl).2.1 rfl
  have hs := (hx.2.1 _ sig2 rfl).2.2 rfl
  have h₂ := (hx.2.2 _ seq2 rfl).2 rfl
  change k.observe 0 x = plan at ho
  rw [ho] at h₁ hs h₂
  exact denied P h₁ hs h₂

end History496

theorem strictResult : ∀ (P : Set ℝ) (X D : Type) (k : History496.Residual X D),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model ())
      (SourceKernel.source (History496.mapped P k) namedSheet) := by
  intro P X D k he
  have h := (PlanGraph.Strict.allFeasible_iff.mp he).2 0 History496.point.1
    History496.plan (fun _ _ => (0 : ℝ))
  exact History496.absent P k _ (h.mp History496.point.2)

#print axioms History496.point
#print axioms History496.profitable
#print axioms strictResult
end
