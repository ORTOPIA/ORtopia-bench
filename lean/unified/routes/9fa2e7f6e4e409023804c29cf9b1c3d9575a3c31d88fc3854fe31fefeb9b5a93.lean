import Repair
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Exact501
variable {p : GParam} [MeasurableSpace p.Omega]
abbrev Site (p : GParam) := Option (Fin p.nCustomer)
def outcome (d : GInput p) (w : p.Omega) (n : ℕ) : Site p → ℝ
  | none => d.production w n
  | some j => d.demand w n j

/-- Source 'marginals' and 'law' include production (none) and every
    customer's demand. No finite support bound is imposed. -/
def originalLaw (a : R15.Paths p) (m : Site p → ℝ → ℝ≥0∞) : Prop :=
  (∀ i, {z | 0 < m i z}.Countable ∧ (∑' z, m i z) = 1 ∧
    ∀ z, 0 < m i z → 0 ≤ z) ∧
  (∀ w n i, 0 < m i (outcome a.raw w n i)) ∧
  ∀ T : ℕ, ∀ z : Fin T → Site p → ℝ,
    a.law {w | ∀ t : Fin T, ∀ i, outcome a.raw w t.val i = z t i} =
      ∏ t : Fin T, ∏ i : Site p, m i (z t i)

def restrictLaw (m : Site p → ℝ → ℝ≥0∞)
    (b : ModelJudge.Model (R15.Paths p) (GPlan p) (GValue p)) :=
  { b with accepts := fun a => (R15.ref p).accepts a ∧ originalLaw a m }

theorem result (m : Site p → ℝ → ℝ≥0∞) :
    PlanGraph.Equivalent (restrictLaw m (R15.ref p)) (restrictLaw m (R15.sub p)) ∧
    ∀ a : R15.Paths p, (restrictLaw m (R15.ref p)).accepts a →
      (∀ f, (R15.data a).expect f = ∫ w, f w ∂a.law) ∧
      ∀ T : ℕ, ∀ z : Fin T → Site p → ℝ,
        a.law {w | ∀ t : Fin T, ∀ i, outcome a.raw w t.val i = z t i} =
          ∏ t : Fin T, ∏ i : Site p, m i (z t i) := by
  exact ⟨⟨(R15.result p).1, fun a h => (R15.result p).2 a h.1⟩,
    fun _ h => ⟨fun _ => rfl,h.2.2.2⟩⟩
end Exact501
#check Exact501.result
#print axioms Exact501.result
