import CheckSubmission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory WholeReference
noncomputable section
namespace MenuAudit
-- A finite point spike of arbitrary magnitude. It can induce negative
-- wages while leaving all integrals unchanged. Participation is pointwise.
def spike (s : ℝ) : Menu := ⟨fun t => if t = 0 then s else 0, 0⟩
theorem vanishes (s : ℝ) : (spike s).commission =ᵐ[volume] fun _ => (0:ℝ) := by
  filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ 0 from by simp [ae_iff]] with y hy
  simp [spike,hy]
theorem positivePart (d : Data) (s : ℝ) :
    SignedIntegral.pos volume (earningsDensity d (spike s)) = 0 := by
  unfold SignedIntegral.pos
  calc
   _ = ∫⁻ _ : ℝ, (0:ENNReal) := by
     apply lintegral_congr_ae
     filter_upwards [vanishes s] with y hy
     simp [earningsDensity,hy]
   _ = 0 := by simp
theorem pointTest (p : Parameter) (d : Data) (s : ℝ) (hs : 0 ≤ s) :
    (model p).feasible d (spike s) ∧
    ∀ z, cdf z = (d.retail-d.wholesale)/d.retail →
      (submitted p).feasible d (spike s,z) := by
  have pos : ∀ y, 0 ≤ (spike s).commission y := by
    intro y
    by_cases e : y = 0 <;> simp [spike,e,hs]
  have integr (y : ℝ) : Integrable (spike s).commission (volume.restrict (Set.Iic y)) :=
    (integrable_zero _ _ _).congr (ae_restrict_of_ae (vanishes s).symm)
  have participation (y : ℝ) : 0 ≤ envelope d (spike s) y := by
    unfold envelope
    rw [integral_congr_ae (ae_restrict_of_ae (vanishes s))]
    simp [spike]
  have hp := (positivePart d s).trans_ne (by simp : (0:ENNReal) ≠ ⊤)
  refine ⟨⟨fun y => ⟨pos y,participation y,integr y⟩,hp⟩,?_⟩
  intro z hz
  rw [densityIdentity] at hp
  exact ⟨hz,fun y => ⟨pos y,integr y,participation y⟩,hp⟩
theorem negativeInfinity (p : Parameter) (d : Data) (x : Menu)
    (ok : (model p).feasible d x) (neg : SignedIntegral.neg volume (earningsDensity d x) = ⊤)
    (z : ℝ) :
    (model p).value d x = ⊥ ∧ (submitted p).value d (x,z) = ⊥ := by
  have pos : SignedIntegral.pos volume (earningsDensity d x) ≠ ⊤ := ok.2
  simp only [model,submitted,←densityIdentity]
  simp [SignedIntegral.integral,SignedIntegral.difference,neg,pos]
#print axioms pointTest
#print axioms negativeInfinity
end MenuAudit
end
