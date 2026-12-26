import Proof
import Mathlib.MeasureTheory.Integral.Bochner
set_option autoImplicit false
noncomputable section
open MeasureTheory WholeReference
open scoped BigOperators ENNReal
namespace Exact535
variable {p : Parameter}

def expectation (P : Measure ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (g z) ∂P

/-- The CDF factorisation uses the actual joint sampling measure and the
    same measure P as the sales-period expectation. No moment condition. -/
def samples (P : Measure ℝ) (H : Measure (Fin p.nSample → ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure H ∧
  ∀ t : Fin p.nSample → ℝ,
    H {x | ∀ i, x i ≤ t i} = ∏ i, P (Set.Iic (t i))

def encode (P : Measure ℝ) (H : Measure (Fin p.nSample → ℝ))
    (c h : ℝ) (seen : Fin p.nSample → ℝ) : Input p where
  underage := c
  overage := h
  history := seen
  trueExpectation := expectation P
  iidHistory := fun data op => data = seen ∧ op = expectation P ∧ samples (p := p) P H

theorem result (P : Measure ℝ) (H : Measure (Fin p.nSample → ℝ))
    (c h : ℝ) (seen : Fin p.nSample → ℝ) (x : Plan p) :
    let d := encode (p := p) P H c h seen
    ((model p).accepts d ↔ ((p.nSample > 0 ∧ c > 0 ∧ h > 0) ∧ samples (p := p) P H)) ∧
    ((model p).feasible d x ↔ x.order ≥ 0) ∧
    ((submitted p).feasible d x ↔ x.order ≥ 0) ∧
    (model p).value d x = (submitted p).value d x ∧
    (submitted p).value d x =
      ∫⁻ z, ENNReal.ofReal (c * max 0 (z - x.order) + h * max 0 (x.order - z)) ∂P := by
  refine ⟨?_, Iff.rfl, Iff.rfl, rfl, rfl⟩
  exact ⟨fun a => ⟨a.1,a.2.2.2⟩, fun a => ⟨a.1,rfl,rfl,a.2⟩⟩
end Exact535
#check Exact535.result
#print axioms Exact535.result
