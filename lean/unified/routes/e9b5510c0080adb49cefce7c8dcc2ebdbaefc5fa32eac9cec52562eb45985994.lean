import Upgrade
import Mathlib.MeasureTheory.Integral.Bochner
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open MeasureTheory
variable {p : GParam}
structure Voyage (p : GParam) [MeasurableSpace p.World] where
  raw : GInput p
  law : ℝ → ℝ → Measure p.World
  prob : IsProbabilityMeasure (law raw.firstPrice raw.initialFuel)
variable [MeasurableSpace p.World]
def data (a : Voyage p) : GInput p :=
  {a.raw with
    expectAt := fun q v f => ∫ w, f w ∂a.law q v
    almostSureAt := fun q v e => ∀ᵐ w ∂a.law q v, e w}
theorem upward (a : Voyage p) : Refuel.Mono (data a) := by
  intro e f h imp
  exact Filter.Eventually.mono
    (show ∀ᵐ w ∂a.law a.raw.firstPrice a.raw.initialFuel, e w from h) imp
def read (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Voyage p) (GPlan p) (GValue p) where
  Raw a := m.Raw (data a)
  accepts a := m.accepts (data a)
  feasible a := m.feasible (data a)
  observe a := m.observe (data a)
  value a := m.value (data a)
  sense := m.sense
theorem result (p : GParam) [MeasurableSpace p.World] :
    PlanGraph.Equivalent (read (gold p)) (read (submitted p)) := by
  refine ⟨rfl,?_⟩
  intro a ha x v
  exact (effective p).2 (data a) ⟨ha,upward a⟩ x v
end R15
end
#print axioms R15.result
#check R15.result
