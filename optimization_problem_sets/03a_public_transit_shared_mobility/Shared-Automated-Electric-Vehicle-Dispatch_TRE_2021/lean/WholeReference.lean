import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  vehicles : Nat
  customerNodes : Nat
abbrev Vehicle (p : Parameter) := Fin p.vehicles
abbrev Customer (p : Parameter) := Fin p.customerNodes
structure Input (p : Parameter) where
  penalty : ℝ
  cost : Vehicle p → Customer p → ℝ
  waiting : Customer p → Nat
abbrev Plan (p : Parameter) := Vehicle p → Customer p → Bool
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def served {p : Parameter} (x : Plan p) (c : Customer p) : ℝ := ∑ v, bit (x v c)

-- All printed vehicle/customer pairs participate in the one-period assignment.
-- The complete reported cost table includes charging-inclusive travel times.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.penalty ∧ ∀ v c, 0 ≤ d.cost v c
  feasible := fun _ x => (∀ v, (∑ c, bit (x v c)) ≤ 1) ∧ ∀ c, served x c ≤ 1
  observe := fun _ x => x
  value := fun d x => d.penalty*(∑ c, ∑ v, d.cost v c*bit (x v c)) - ∑ c, (d.waiting c : ℝ)*served x c
  sense := .min

end
end WholeReference
