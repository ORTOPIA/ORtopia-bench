import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
noncomputable section
namespace Audit533
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators
abbrev X (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def dot (a b : X n) := ∑ i, a i * b i
def variance (a : X n) (v : Fin n → Fin n → ℝ) :=
  ∑ i, ∑ j, a i * v i j * a j
structure Data (n : ℕ) where
  w : X n
  avg : X n
  cov : Fin n → Fin n → ℝ
  ground : X n → ℝ
  alpha : ℝ
  radius : ℝ
  nominal : Measure (X n)
def admissibleData (d : Data n) :=
  0 < n ∧ 0 < d.alpha ∧ d.alpha < 1 ∧ 0 < d.radius ∧
  (∀ i, 0 ≤ d.w i) ∧ ∑ i, d.w i = 1 ∧
  (∀ i j, d.cov i j = d.cov j i) ∧ (∀ a : X n, a ≠ 0 → 0 < variance a d.cov) ∧
  (∀ a, 0 ≤ d.ground a) ∧ (∀ a, d.ground a = 0 ↔ a = 0) ∧
  (∀ r : ℝ, ∀ a, d.ground (r • a) = |r| * d.ground a) ∧
  (∀ a b, d.ground (a+b) ≤ d.ground a + d.ground b) ∧
  IsProbabilityMeasure d.nominal ∧ Integrable d.ground d.nominal ∧
  (∀ a : X n, d.nominal.map (dot a) =
    gaussianReal (dot a d.avg) (Real.toNNReal (variance a d.cov)))
def loss (d : Data n) (x : X n) := -dot d.w x
def cost (d : Data n) (g : Measure (X n × X n)) :=
  ∫⁻ z, ENNReal.ofReal (d.ground (z.1 - z.2)) ∂g
def marginals (d : Data n) (m : Measure (X n)) (g : Measure (X n × X n)) :=
  IsProbabilityMeasure g ∧ ∀ S : Set (X n), MeasurableSet S →
    g (Prod.fst ⁻¹' S) = m S ∧ g (Prod.snd ⁻¹' S) = d.nominal S
def projections (d : Data n) (m : Measure (X n)) (g : Measure (X n × X n)) :=
  IsProbabilityMeasure g ∧ g.map Prod.fst = m ∧ g.map Prod.snd = d.nominal
theorem allCouplings (d : Data n) (m : Measure (X n)) (g : Measure (X n × X n)) :
    marginals d m g ↔ projections d m g := by
  constructor
  · rintro ⟨hg,h⟩
    refine ⟨hg,?_,?_⟩
    · ext S hs
      exact (Measure.map_apply measurable_fst hs).trans (h S hs).1
    · ext S hs
      exact (Measure.map_apply measurable_snd hs).trans (h S hs).2
  · rintro ⟨hg,e,f⟩
    refine ⟨hg,fun S hs => ?_⟩
    rw [← Measure.map_apply measurable_fst hs,← Measure.map_apply measurable_snd hs,e,f]
    exact ⟨rfl,rfl⟩
def ball (d : Data n) (m : Measure (X n)) (C : Measure (X n × X n) → Prop) :=
  IsProbabilityMeasure m ∧ Integrable d.ground m ∧
  ∃ z, IsLeast (cost d '' {g | C g}) z ∧ z ≤ ENNReal.ofReal d.radius
def raw (d : Data n) (m : Measure (X n)) :=
  sInf {t : ℝ | ENNReal.ofReal (1-d.alpha) < (m.map (loss d)) (Iio t)}
def target (d : Data n) (m : Measure (X n)) :=
  sInf {t : ℝ | ENNReal.ofReal (1-d.alpha) < m {x | loss d x < t}}
theorem risk (d : Data n) (m : Measure (X n)) : raw d m = target d m := by
  have hm : Measurable (loss d) := by
    unfold loss dot
    exact (continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))).neg.measurable
  unfold raw target
  congr 1
  ext t
  simp only [mem_setOf_eq, Measure.map_apply hm measurableSet_Iio]
  rfl
theorem audit (d : Data n) :
    {v | ∃ m, ball d m (marginals d m) ∧ v = raw d m} =
    {v | ∃ m, ball d m (projections d m) ∧ v = target d m} := by
  have e (m : Measure (X n)) : marginals d m = projections d m :=
    funext fun g => propext (allCouplings d m g)
  simp_rw [e,risk]
#print axioms allCouplings
#print axioms risk
#print axioms audit
end Audit533
end
