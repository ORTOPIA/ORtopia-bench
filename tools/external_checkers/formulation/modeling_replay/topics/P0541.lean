import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.NormNum

/-! P0541. A normalized bounded continuous joint density need not have finite
observational marginal density everywhere. The reference specifies the integral
pointwise (including on null sets). Both candidate symbol declarations require
finite values at *every* observation although their posterior prose mentions ∞.
All system state and action spaces below are discrete Polish spaces. -/
namespace P0541
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

abbrev X := Fin 2
abbrev Y := ℕ
abbrev A := Fin 1

def obsMeasure : Measure X := Measure.dirac 1
def hiddenMeasure : Measure Y := Measure.count

/-- The density is independent of the preceding state-action triple. -/
def joint (x : X) (y : Y) : ℝ≥0∞ :=
  if x = 0 then 1 else if y = 0 then 1 else 0

def marginal (x : X) : ℝ≥0∞ := ∫⁻ y, joint x y ∂hiddenMeasure

theorem normalized : ∫⁻ x, marginal x ∂obsMeasure = 1 := by
  rw [obsMeasure, lintegral_dirac, marginal, hiddenMeasure, lintegral_count]
  simp [joint]

theorem atNull : marginal 0 = ∞ := by
  simp [marginal, hiddenMeasure, joint, lintegral_count, ENNReal.tsum_const_eq_top_of_ne_zero, Set.infinite_univ]

theorem observableNull : obsMeasure {0} = 0 := by
  simp [obsMeasure]

theorem bounded (x : X) (y : Y) : joint x y ≤ 1 := by
  unfold joint
  split
  · rfl
  · split <;> simp

theorem densityContinuous : Continuous (fun w : X × Y => joint w.1 w.2) :=
  continuous_of_discreteTopology

theorem densityMeasurable : Measurable (fun w : X × Y => joint w.1 w.2) :=
  densityContinuous.measurable

theorem fullDensityContinuous : Continuous (fun w : (X × Y) × (X × Y × A) => joint w.1.1 w.1.2) :=
  continuous_of_discreteTopology

theorem sigmaFiniteInput : SigmaFinite obsMeasure ∧ SigmaFinite hiddenMeasure := by
  constructor
  · unfold obsMeasure
    infer_instance
  · refine ⟨⟨⟨fun n => {n}, fun _ => Set.mem_univ _, fun n => ?_, ?_⟩⟩⟩
    · simp [hiddenMeasure]
    · ext n
      simp

/-- Both frozen candidates say qX takes its values in finite nonnegative reals.
Converting from NNReal to ENNReal is the canonical inclusion. -/
def HasFiniteMarginal : Prop := ∃ qX : X → ℝ≥0, ∀ x, (qX x : ℝ≥0∞) = marginal x

theorem noFiniteMarginal : ¬ HasFiniteMarginal := by
  rintro ⟨qX, eq⟩
  exact ENNReal.coe_ne_top ((eq 0).trans atNull)

/-- The other input rows can be realized with a full feasible graph, one feasible
action, cost identically 1, bounds 1/2 and 2, discount 1/2, and prior δ₀.
Their admissibility is independent of o selecting an observation of zero mass. -/
theorem remainingData :
    Nonempty A ∧ IsCompact (Set.univ : Set A) ∧
    Continuous (fun _ : X × Y × A => (1 : ℝ)) ∧
    Measurable (fun _ : X => (0 : A)) ∧
    (0 < (1/2 : ℝ) ∧ (1/2 : ℝ) < 1 ∧ (1 : ℝ) < 2) ∧
    IsProbabilityMeasure (Measure.dirac 0 : Measure Y) := by
  exact ⟨inferInstance, isCompact_univ, continuous_const, measurable_const, by norm_num, inferInstance⟩

theorem legalDensityRejected :
    (∫⁻ x, marginal x ∂obsMeasure) = 1 ∧
    (∀ x y, joint x y ≤ 1) ∧ Continuous (fun w : X × Y => joint w.1 w.2) ∧
    obsMeasure {0} = 0 ∧ marginal 0 = ∞ ∧ ¬ HasFiniteMarginal :=
  ⟨normalized, bounded, densityContinuous, observableNull, atNull, noFiniteMarginal⟩

#print axioms sigmaFiniteInput
#print axioms legalDensityRejected
#print axioms remainingData
end
end P0541
namespace SquarePOMDP
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
universe uu
variable {X A : Type uu} {Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Ω]
def Hist (X A : Type uu) : ℕ → Type uu
  | 0 => X
  | k+1 => Hist X A k × A × X
def sigmaHist (n : ℕ) : MeasurableSpace (Hist X A n) := by
  induction n with
  | zero => exact ‹MeasurableSpace X›
  | succ n ih => letI : MeasurableSpace (Hist X A n) := ih; exact inferInstanceAs (MeasurableSpace (Hist X A n × A × X))
def lastObs : (n : ℕ) → Hist X A n → X
  | 0 => id
  | _+1 => fun h => h.2.2
def admiss (D : X→A→Prop) (g : (n:ℕ) → Hist X A n → A) :=
  ∀ n, @Measurable _ _ (sigmaHist n) _ (g n) ∧ ∀ h, D (lastObs n h) (g n h)
def increment (β : ℝ) (cost : ℕ→Ω→ℝ) (n:ℕ) (w:Ω) := β^n * cost n w
def total (β : ℝ) (cost : ℕ→Ω→ℝ) (w : Ω) := ∑' n, increment β cost n w
def stageBound (β : ℝ) (lo hi : ℝ) (cost : ℕ→Ω→ℝ) (w:Ω)
  (pos : 0≤β) (lt : β<1) (h1 : 0≤lo) (hc:∀ n,lo≤cost n w ∧ cost n w≤hi) :
    Summable (fun n=>increment β cost n w) := by
  apply Summable.of_nonneg_of_le (fun n=> mul_nonneg (pow_nonneg pos n) (h1.trans (hc n).1))
    (fun n=>mul_le_mul_of_nonneg_left (hc n).2 (pow_nonneg pos n))
  exact (summable_geometric_of_lt_one pos lt).mul_right hi
theorem bounds (β lo hi : ℝ) (cost : ℕ→Ω→ℝ) (w : Ω) (pos : 0≤β) (lt : β<1)
  (hl : 0≤lo) (hc:∀n,lo≤cost n w ∧ cost n w≤hi) :
  lo/(1-β)≤total β cost w ∧ total β cost w≤hi/(1-β) := by
  have h_geo := hasSum_geometric_of_lt_one pos lt
  have hn := stageBound β lo hi cost w pos lt hl hc
  have low := tsum_le_tsum
    (fun n=>mul_le_mul_of_nonneg_left (hc n).1 (pow_nonneg pos n)) (h_geo.summable.mul_right lo) hn
  have high := tsum_le_tsum (fun n=>mul_le_mul_of_nonneg_left (hc n).2 (pow_nonneg pos n)) hn (h_geo.summable.mul_right hi)
  rw [(h_geo.mul_right lo).tsum_eq] at low
  rw [(h_geo.mul_right hi).tsum_eq] at high
  simpa [total,increment,div_eq_mul_inv,mul_comm] using And.intro low high
theorem mixture (prior : Measure Y) (law : Y→Measure Ω) (κ : Measurable law)
  (β : ℝ) (cost : ℕ→Ω→ℝ) (hm : ∀ n, Measurable (cost n)) (hs : ∀ w,Summable (fun n=>increment β cost n w)) :
  (∫⁻ w, ENNReal.ofReal ((total β cost w)^2) ∂prior.bind law) =
    ∫⁻ y, ∫⁻ w, ENNReal.ofReal ((total β cost w)^2) ∂law y ∂prior := by
  apply Measure.lintegral_bind κ
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.pow_const _ 2
  apply measurable_of_tendsto_metrizable (f:=fun N w=> ∑ j ∈ Finset.range N, increment β cost j w)
  · exact fun N=>Finset.measurable_sum _ (fun j _=>measurable_const.mul (hm j))
  · rw [tendsto_pi_nhds]
    intro w
    exact (hs w).hasSum.tendsto_sum_nat
theorem graph (D : X→A→Prop) (prior : Measure Y)
    (law : ((n:ℕ)→Hist X A n→A)→Y→Measure Ω)
    (cost : ((n:ℕ)→Hist X A n→A)→ℕ→Ω→ℝ) (β : ℝ)
    (g : (n:ℕ)→Hist X A n→A) (κ : Measurable (law g)) (hm : ∀ n,Measurable (cost g n))
    (hs : ∀ w,Summable (fun n=>increment β (cost g) n w)) (v : ℝ≥0∞) :
    (admiss D g ∧ v=∫⁻ w, ENNReal.ofReal ((total β (cost g) w)^2) ∂prior.bind (law g)) ↔
    ((∀ n,@Measurable _ _ (sigmaHist n) _ (g n) ∧ ∀ h,D (lastObs n h) (g n h)) ∧
      v=∫⁻ y, ∫⁻ w, ENNReal.ofReal ((total β (cost g) w)^2) ∂law g y ∂prior) := by
  rw [mixture prior (law g) κ β (cost g) hm hs]
  rfl
theorem nullExtension (m : Measure X) (good : Set X) (full : ∀ᵐ x ∂m, x∈good)
    (a b : X→ℝ≥0∞) (agree : ∀ x∈good, a x=b x) : (∫⁻ x, a x ∂m)=∫⁻ x,b x ∂m :=
  lintegral_congr_ae (full.mono (fun x hx=>agree x hx))
#print axioms bounds
#print axioms mixture
#print axioms graph
#print axioms nullExtension
end
end SquarePOMDP
