import Proof
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
noncomputable section
open MeasureTheory WholeReference
namespace Exact532

def I : Set ℝ := Set.Icc 0 1
def squareLaw (m : (ℝ → ℝ → Prop) → ℝ) : Prop :=
  ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    μ (I ×ˢ I) = 1 ∧
    ∀ a : ℝ → ℝ → Prop, MeasurableSet {z : ℝ × ℝ | a z.1 z.2} →
      m a = (μ {z : ℝ × ℝ | a z.1 z.2}).toReal
def physical : Input () where
  borelUnit := fun a => MeasurableSet {u : ℝ | a u} ∧ {u : ℝ | a u} ⊆ I
  uniformMass := fun a => (volume ({u : ℝ | a u} ∩ I)).toReal
  borelProbabilitySquare := squareLaw
  integral := fun a b f => ∫ z in Set.Icc a b, f z

theorem law (x : Plan ()) (h : (submitted ()).feasible physical x) :
    squareLaw x.mass := h.1.1

theorem result (x : Plan ()) :
    ((model ()).feasible physical x ↔ (submitted ()).feasible physical x) ∧
    (model ()).value physical x = (submitted ()).value physical x ∧
    (∀ a, physical.uniformMass a = (volume ({u : ℝ | a u} ∩ I)).toReal) ∧
    ∀ f, physical.integral 0 2 f = ∫ z in Set.Icc (0 : ℝ) 2, f z :=
  ⟨UnitSquare.feas (p := ()) physical x, rfl, fun _ => rfl, fun _ => rfl⟩
end Exact532
#check Exact532.law
#print axioms Exact532.law
#check Exact532.result
#print axioms Exact532.result
