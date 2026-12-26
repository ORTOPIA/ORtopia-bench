import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Data.Real.EReal
namespace SignedIntegral
open MeasureTheory
noncomputable section
variable {α : Type} [MeasurableSpace α]
def pos (μ : Measure α) (f : α → ℝ) := ∫⁻ a, ENNReal.ofReal (f a) ∂μ
def neg (μ : Measure α) (f : α → ℝ) := ∫⁻ a, ENNReal.ofReal (-f a) ∂μ
def defined (μ : Measure α) (f : α → ℝ) := pos μ f ≠ ⊤ ∨ neg μ f ≠ ⊤
def difference (u v : ENNReal) : EReal := (u : EReal) - (v : EReal)
def integral (μ : Measure α) (f : α → ℝ) : EReal := difference (pos μ f) (neg μ f)
end
end SignedIntegral
