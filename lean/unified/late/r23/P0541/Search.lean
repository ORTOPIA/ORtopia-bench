import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue
noncomputable section
namespace Audit541
open MeasureTheory Set
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
structure Data (X Y A : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] where
  prior : Measure Y
  prob : IsProbabilityMeasure prior
  first : X
  allowed : X → A → Prop
  refX : Measure X
  refY : Measure Y
  sx : SigmaFinite refX
  sy : SigmaFinite refY
  q : X → Y → A → X × Y → ℝ≥0∞
  cost : X × Y × A → ℝ≥0∞
  mc : Measurable cost
  beta : ℝ≥0∞
  pos : 0 < beta
  sub : beta < 1
abbrev H (X A : Type) (n : ℕ) := (Fin n → X × A) × X
structure Rule (d : Data X Y A) where
  act : (n : ℕ) → H X A n → A
  obs : ∀ n, Measurable (act n)
  valid : ∀ n h, d.allowed h.2 (act n h)
abbrev Path (X Y A : Type) := ℕ → X × Y × A
def hist (w : Path X Y A) (n : ℕ) : H X A n :=
  (fun i => ((w i.val).1,(w i.val).2.2),(w n).1)
def next (d : Data X Y A) (s : X × Y × A) (B : Set (X × Y)) :=
  letI := d.sx
  letI := d.sy
  ∫⁻ z in B, d.q s.1 s.2.1 s.2.2 z ∂d.refX.prod d.refY
def follows (d : Data X Y A) (p : Rule d) (y : Y) (L : Measure (Path X Y A)) :=
  IsProbabilityMeasure L ∧ (∀ᵐ w ∂L, (w 0).1 = d.first ∧ (w 0).2.1 = y) ∧
  (∀ n, ∀ᵐ w ∂L, (w n).2.2 = p.act n (hist w n)) ∧
  (∀ n : ℕ, ∀ C : Set (Fin (n+1) → X × Y × A), MeasurableSet C →
    ∀ B : Set (X × Y), MeasurableSet B →
    L {w | (fun i => w (i : Fin (n+1)).val) ∈ C ∧ ((w (n+1)).1,(w (n+1)).2.1) ∈ B} =
      ∫⁻ w in {w | (fun i => w (i : Fin (n+1)).val) ∈ C}, next d (w n) B ∂L)
def utility (d : Data X Y A) (w : Path X Y A) :=
  (∑' n : ℕ, d.beta ^ n * d.cost (w n)) ^ 2
theorem utilityMeas (d : Data X Y A) : Measurable (utility d) := by
  have hm : Measurable (fun w : Path X Y A => ∑' n : ℕ, d.beta ^ n * d.cost (w n)) :=
    Measurable.ennreal_tsum (fun n => measurable_const.mul (d.mc.comp (measurable_pi_apply n)))
  unfold utility
  simp only [pow_two]
  exact hm.mul hm
structure Family (d : Data X Y A) (p : Rule d) where
  law : Y → Measure (Path X Y A)
  valid : ∀ y, follows d p y (law y)
  reg : Measurable law
def pathValue (d : Data X Y A) (p : Rule d) (L : Family d p) :=
  ∫⁻ w, utility d w ∂(d.prior.bind L.law)
def original (d : Data X Y A) (p : Rule d) (L : Family d p) :=
  ∫⁻ y, ∫⁻ w, utility d w ∂(L.law y) ∂d.prior
theorem mix (d : Data X Y A) (p : Rule d) (L : Family d p) :
    pathValue d p L = original d p L := by
  unfold pathValue original
  exact Measure.lintegral_bind L.reg (utilityMeas d)
theorem infPolicies (d : Data X Y A) :
    (⨅ p : Rule d, ⨅ L : Family d p, pathValue d p L) =
    (⨅ p : Rule d, ⨅ L : Family d p, original d p L) := by
  simp_rw [mix]
#print axioms utilityMeas
#print axioms mix
#print axioms infPolicies
end Audit541
end

noncomputable section
namespace Audit541
open MeasureTheory Set Filter
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
def accrued (d : Data X Y A) (w : Path X Y A) (n : ℕ) :=
  ∑ i in Finset.range n, d.beta ^ i * d.cost (w i)
theorem accumulated (d : Data X Y A) (w : Path X Y A) :
    accrued d w 0 = 0 ∧
    (∀ n, accrued d w (n+1) = accrued d w n + d.beta ^ n * d.cost (w n)) ∧
    utility d w = (⨆ n, accrued d w n)^2 := by
  refine ⟨by simp [accrued],fun n => Finset.sum_range_succ _ n,?_⟩
  simp only [utility,accrued,ENNReal.tsum_eq_iSup_nat]

def bounded (d : Data X Y A) (lo hi : ℝ≥0∞) :=
  0 < lo ∧ lo < hi ∧ hi < ⊤ ∧ ∀ x y a, d.allowed x a → d.cost (x,y,a) ∈ Icc lo hi
def limit (d : Data X Y A) (c : ℝ≥0∞) := (c / (1-d.beta))^2

theorem series (d : Data X Y A) (c : ℝ≥0∞) :
    (∑' n : ℕ, d.beta^n*c)^2 = limit d c := by
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,limit,div_eq_mul_inv,mul_comm]

theorem pathBounds (d : Data X Y A) (p : Rule d) (L : Family d p) (y : Y)
    (lo hi : ℝ≥0∞) (hb : bounded d lo hi) :
    ∀ᵐ w ∂L.law y, utility d w ∈ Icc (limit d lo) (limit d hi) := by
  have hp := ae_all_iff.mpr (L.valid y).2.2.1
  filter_upwards [hp] with w hw
  have h (n : ℕ) : d.cost (w n) ∈ Icc lo hi := by
    have ha : d.allowed (w n).1 (w n).2.2 := by
      rw [hw n]; exact p.valid n (hist w n)
    exact hb.2.2.2 _ _ _ ha
  rw [←series,←series]
  constructor
  · exact pow_le_pow_left' (ENNReal.tsum_le_tsum (fun n =>
      mul_le_mul_left' (h n).1 (d.beta ^ n))) _
  · exact pow_le_pow_left' (ENNReal.tsum_le_tsum (fun n =>
      mul_le_mul_left' (h n).2 (d.beta ^ n))) _

theorem expectedBounds (d : Data X Y A) (p : Rule d) (L : Family d p)
    (lo hi : ℝ≥0∞) (hb : bounded d lo hi) :
    pathValue d p L ∈ Icc (limit d lo) (limit d hi) := by
  have inner (y : Y) :
      (∫⁻ w, utility d w ∂L.law y) ∈ Icc (limit d lo) (limit d hi) := by
    letI := (L.valid y).1
    have h := pathBounds d p L y lo hi hb
    constructor
    · simpa using (lintegral_mono_ae (h.mono fun w hw => hw.1))
    · simpa using (lintegral_mono_ae (h.mono fun w hw => hw.2))
  letI := d.prob
  rw [mix,original]
  constructor
  · simpa using (lintegral_mono_ae (μ := d.prior) (eventually_of_forall fun y => (inner y).1))
  · simpa using (lintegral_mono_ae (μ := d.prior) (eventually_of_forall fun y => (inner y).2))
#print axioms accumulated
#print axioms series
#print axioms pathBounds
#print axioms expectedBounds
end Audit541
end