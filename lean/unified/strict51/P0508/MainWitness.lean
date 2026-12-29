import Bridge
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open WholeReference MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Main508

/-- Full effort has rate zero. Its support consists of precisely the empty
    event history at each nonnegative time. This official parameter choice
    does not encode histories that are possible only after a deviation. -/
abbrev Quiet := {h : P508History // h.events = ∅}
abbrev par : Parameter := ⟨1, Quiet⟩

def emptyAt (h : P508History) : Quiet :=
  ⟨p508Cut p508Start h.time, by simp [p508Cut, p508Start]⟩

def extend (f : Quiet → ℝ) (h : P508History) := f (emptyAt h)

/-- Restrict the existing history operators to the support of the effort
    measure. In particular the counting integral is still the sum over the
    observed events, and discounted flow is computed on the infinite horizon. -/
def data : Input par where
  discount := 1
  platformRevenue := 2
  agentRevenue := 1
  lowRate := 0
  highRate := 1
  loss := 1
  benefit := 1
  upper := 1
  start := ⟨p508Start, rfl⟩
  precedes := fun a b => p508Data.precedes a.val b.val
  predictable := fun f => p508Predictable (extend f)
  adapted := fun f => p508Adapted (extend f)
  rightContinuous := fun f => p508RightContinuous (extend f)
  jumpsAndDensity := fun f => p508Decomposition (extend f)
  pre := fun f h => p508Pre (extend f) h.val
  integrateTo := fun h f => p508Data.integrateTo h.val (extend f)
  countIntegralTo := fun i h f => p508Data.countIntegralTo i h.val (extend f)
  discountedPayment := fun a r f => p508Data.discountedPayment a r (extend f)
  discountedFlow := fun a r f => p508Data.discountedFlow a r (extend f)

def contract : Plan par := ⟨fun _ _ => 1, fun _ _ => 0⟩

theorem accepted : (model par).accepts data := by
  norm_num [model, par, data]

theorem quietCount (i : Fin 1) (h : Quiet) (f : Quiet → ℝ) :
    data.countIntegralTo i h f = 0 := by
  change (∑ t in h.val.events, extend f (p508Cut h.val t)) = 0
  rw [h.property, Finset.sum_empty]

theorem feasible : (model par).feasible data contract := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨p508PredictableConst 1, p508PredictableConst 0, p508ZeroDecomposition⟩
  · intro h
    refine ⟨?_, fun _ => ⟨zero_le_one, le_rfl, fun _ _ => le_rfl⟩⟩
    change (∑ _i : Fin 1, (1 : ℝ)) = 1
    simp
  · refine ⟨fun _ _ => 1, fun _ _ _ => 1, ?_⟩
    intro i
    refine ⟨?_, ?_, ?_, ?_, fun _ => p508PredictableConst 1, ?_⟩
    · intro a b _ _
      rfl
    · intro h
      exact continuous_const.continuousWithinAt
    · exact (p508PreConst 1 p508Start).symm
    · change (1 : ℝ) = p508DiscountedPayment 1 (fun _ => 0) +
        1 * p508DiscountedFlow 1 (fun _ => 1)
      rw [p508PaymentZero, p508FlowOne]
      norm_num
    · intro h
      refine ⟨zero_le_one, le_rfl, ?_, ?_, ?_⟩
      · change (1 : ℝ) ≥ 1 / (1 - 0) * 1
        norm_num
      · intro j
        exact (p508PreConst 1 h.val).symm.le
      · have he (t : Quiet) : data.pre (fun _ => 1) t = 1 := p508PreConst 1 t.val
        have hz : data.integrateTo h (fun _ => 0) = 0 := by
          simp [data, p508Data, extend]
        have hr : data.discount = 1 := rfl
        have ha : data.agentRevenue = 1 := rfl
        have hl : data.lowRate = 0 := rfl
        simp only [hr, ha, hl, contract, he, quietCount, one_mul, zero_mul,
          Finset.sum_const_zero, sub_self, add_zero, hz, sub_zero]

theorem profit : (model par).value data contract = 2 := by
  change (2 - 0 * 1) / 1 - (∑ _ : Fin 1, p508DiscountedPayment 1 (fun _ => 0)) = 2
  simp [p508PaymentZero]

theorem point : ModelJudge.Attains (model par) data contract 2 :=
  ⟨accepted, contract, feasible, rfl, profit⟩

/-- A primitive tuple allowed by F01–F08 and F51. -/
theorem tuple : par.nAgent = 1 ∧ data.discount > 0 ∧
    0 ≤ data.platformRevenue ∧ 0 ≤ data.agentRevenue ∧
    0 < data.highRate ∧ (∃ δ : ℝ, 0 < δ ∧ δ ≤ data.highRate ∧
      data.lowRate = data.highRate - δ) ∧ 0 ≤ data.lowRate ∧
      data.benefit = 1 ∧ data.upper = 1 := by
  refine ⟨rfl, one_pos, by norm_num [data], zero_le_one, one_pos, ⟨1, ?_⟩,
      le_rfl, rfl, rfl⟩
  norm_num [data]

/-- Projection of any candidate contract onto the one agent, retaining
    a private path space for deviations even though the public reference
    only used the support of full effort. A nonnegative measure dL allows
    any payment satisfying F15, including instantaneous payments at zero. -/
structure Essentials (Ω : Type) [MeasurableSpace Ω] where
  shirkLaw : Measure Ω
  history : Ω → ℝ → P508History
  payment : Ω → Measure ℝ
  share : Fin 1 → P508History → ℝ
  utility : P508Intensity → ℝ
  W₀ : ℝ

variable {Ω : Type} [MeasurableSpace Ω]

def work : P508Intensity := fun _ => 0
def shirk : P508Intensity := fun _ => 1

theorem allowed : p508Deviation shirk :=
  ⟨p508PredictableConst 1, fun _ => Or.inr rfl⟩

def flow (g : Essentials Ω) (ω : Ω) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (g.share 0 (g.history ω t) * (1 + 1))

def cash (g : Essentials Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ∂g.payment ω

def f14 (g : Essentials Ω) : Prop :=
  ∀ h, (∑ i, g.share i h) = 1

def f20 (g : Essentials Ω) : Prop :=
  ENNReal.ofReal (g.utility shirk) =
    ∫⁻ ω, (cash g ω + ENNReal.ofReal (flow g ω)) ∂g.shirkLaw

def f22 (g : Essentials Ω) : Prop :=
  p508Deviation shirk → g.utility shirk ≤ g.utility work

theorem flowTwo (g : Essentials Ω) (h : f14 g) (ω : Ω) : flow g ω = 2 := by
  have e (h' : P508History) : g.share 0 h' = 1 := by simpa using h h'
  simp only [flow, e, one_mul]
  have hm (t : ℝ) : Real.exp (-t) * (1 + 1) = ((1+1):ℝ) • Real.exp (-t) := by
    rw [smul_eq_mul, mul_comm]
  simp only [hm]
  rw [integral_smul, integral_exp_neg_Ioi_zero, smul_eq_mul]
  norm_num

theorem deviation (g : Essentials Ω) (h11 : IsProbabilityMeasure g.shirkLaw)
    (h14 : f14 g) (h20 : f20 g) : 2 ≤ g.utility shirk := by
  have hc : ENNReal.ofReal 2 ≤ ENNReal.ofReal (g.utility shirk) := by
    rw [h20]
    calc
      _ = ∫⁻ _ω, ENNReal.ofReal 2 ∂g.shirkLaw := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro ω
        change ENNReal.ofReal 2 ≤ cash g ω + ENNReal.ofReal (flow g ω)
        rw [flowTwo g h14 ω]
        exact le_add_self
  by_contra! hh
  exact (not_lt_of_ge hc) ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hh)

/-- This uses only the deviation from F10, the probability law from F11,
    feasibility of allocations and payments (F14–F15), the promise ceiling
    and initial promise (F17, F19), and the utility comparison (F20, F22).
    No existence or geometry statement about the utility set is assumed. -/
theorem impossible (g : Essentials Ω)
    (h11 : IsProbabilityMeasure g.shirkLaw) (h14 : f14 g)
    (h17 : g.W₀ ≤ 1) (h19 : g.W₀ = g.utility work)
    (h20 : f20 g) (h22 : f22 g) : False := by
  have h := (deviation g h11 h14 h20).trans (h22 allowed)
  rw [← h19] at h
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (h.trans h17)

/-- Keep the objective F50 and essential contract rows. In particular F38,
    all other assertions F26–F49 and the later reports are absent. -/
def primary : SourceKernel.Sheet SourceKernel.Term :=
  {namedSheet with rows := namedSheet.rows.take 25}

theorem rows : primary.rows.map Prod.fst = List.range 25 := by decide

abbrev Residual (Ω X D : Type) [MeasurableSpace Ω] :=
  SourceKernel.Contract (Input par) (Essentials Ω × X) (Plan par) (Value par) D

variable {X D : Type}

/-- Keep every other business interpretation and objective arbitrary.
    These six necessary clauses need only hold at the chosen scalar tuple. -/
def mapped (k : Residual Ω X D) : Residual Ω X D := { k with
  definitionHolds := fun d x i v => k.definitionHolds d x i v ∧ (d = data →
    (i = 10 → IsProbabilityMeasure x.1.shirkLaw) ∧ (i = 19 → f20 x.1))
  holds := fun d x i v => k.holds d x i v ∧ (d = data →
    (i = 13 → f14 x.1) ∧ (i = 16 → x.1.W₀ ≤ 1) ∧
    (i = 18 → x.1.W₀ = x.1.utility work) ∧ (i = 21 → f22 x.1))
}

theorem noPlan (k : Residual Ω X D)
    (x : (SourceKernel.source (mapped k) primary).Raw data) :
    ¬ (SourceKernel.source (mapped k) primary).feasible data x := by
  intro hx
  have a : (10, SourceKernel.Role.definition, t10) ∈ primary.rows :=
    List.get_mem primary.rows 10 (by decide)
  have b : (13, SourceKernel.Role.constraint, t13) ∈ primary.rows :=
    List.get_mem primary.rows 13 (by decide)
  have c : (16, SourceKernel.Role.constraint, t16) ∈ primary.rows :=
    List.get_mem primary.rows 16 (by decide)
  have d : (18, SourceKernel.Role.constraint, t18) ∈ primary.rows :=
    List.get_mem primary.rows 18 (by decide)
  have e : (19, SourceKernel.Role.definition, t19) ∈ primary.rows :=
    List.get_mem primary.rows 19 (by decide)
  have f : (21, SourceKernel.Role.constraint, t21) ∈ primary.rows :=
    List.get_mem primary.rows 21 (by decide)
  exact impossible x.1
    (((hx.2.1 _ a rfl).2 rfl).1 rfl)
    (((hx.2.2 _ b rfl).2 rfl).1 rfl)
    (((hx.2.2 _ c rfl).2 rfl).2.1 rfl)
    (((hx.2.2 _ d rfl).2 rfl).2.2.1 rfl)
    (((hx.2.1 _ e rfl).2 rfl).2 rfl)
    (((hx.2.2 _ f rfl).2 rfl).2.2.2 rfl)

theorem primaryDifference (k : Residual Ω X D) :
    ¬ PlanGraph.Strict.AllFeasible (model par)
      (SourceKernel.source (mapped k) primary) := by
  intro h
  obtain ⟨y, hy, _, _⟩ := h.2.1 data accepted contract feasible
  exact noPlan k y hy

#print axioms rows
#print axioms point
#print axioms deviation
#print axioms primaryDifference
end Main508
end