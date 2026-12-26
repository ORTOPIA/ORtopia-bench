import Repair
import Mathlib.MeasureTheory.Integral.Bochner
set_option autoImplicit false
noncomputable section
open MeasureTheory WholeReference
open scoped ENNReal
namespace Exact534
open Classical
variable {Ω : Type} [MeasurableSpace Ω] {n : Nat}
inductive Payoff where
  | undefined
  | negativeInfinity
  | positiveInfinity
  | finite (v : ℝ)
abbrev par (Ω : Type) (n : Nat) : GParam := ⟨n, Ω, Payoff⟩

/-- The risk-neutral path measure is provided by the problem. Neither
    integrability nor a finite first moment is required. -/
def pay (μ : Measure Ω) (f : Ω → ℝ) : Payoff :=
  let pos := ∫⁻ w, ENNReal.ofReal (f w) ∂μ
  let neg := ∫⁻ w, ENNReal.ofReal (-f w) ∂μ
  if pos = ⊤ then
    if neg = ⊤ then .undefined else .positiveInfinity
  else if neg = ⊤ then .negativeInfinity else .finite (pos.toReal - neg.toReal)

def read (d : GInput (par Ω n)) (μ : Measure Ω) : GInput (par Ω n) :=
  { d with
    expectation := pay μ
    riskNeutralLaw := fun s v r e => IsProbabilityMeasure μ ∧ e = pay μ ∧
      ∀ i, Measurable (fun w => s w i) ∧ Measurable (fun w => v w i) ∧
        Measurable (fun w => r w i)
    observedFiltration := fun _ _ _ m => m = (Exercise.realize d).measurable }

theorem result (d : GInput (par Ω n)) (μ : Measure Ω) (x : GPlan (par Ω n))
    (ha : (gold (par Ω n)).accepts (Exercise.realize (read d μ))) :
    let q := par Ω n
    let a := Exercise.realize (read d μ)
    IsProbabilityMeasure μ ∧
    (∀ f, a.expectation f = pay μ f) ∧
    ((gold q).feasible a x ↔ (submitted q).feasible a x) ∧
    ((gold q).feasible a x → (gold q).value a x = (submitted q).value a x) :=
  ⟨ha.2.2.2.2.1, fun _ => rfl, R15.pointwise _ (read d μ) ha x⟩
end Exact534
#check Exact534.result
#print axioms Exact534.result
