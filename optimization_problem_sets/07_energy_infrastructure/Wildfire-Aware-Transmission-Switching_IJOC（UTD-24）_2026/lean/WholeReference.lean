import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  buses : Nat
  lines : Nat
  generators : Nat

abbrev Bus (p : Parameter) := Fin p.buses
abbrev Line (p : Parameter) := Fin p.lines
abbrev Gen (p : Parameter) := Fin p.generators
structure Input (p : Parameter) where
  fromBus : Line p → Bus p
  toBus : Line p → Bus p
  busGenerators : Bus p → Finset (Gen p)
  priced : Finset (Gen p)
  productionCost : Gen p → ℝ
  sheddingCost : ℝ
  demand : Bus p → ℝ
  minAngle : ℝ
  maxAngle : ℝ
  available : Line p → Bool
  susceptance : Line p → ℝ
  minFlow : Line p → ℝ
  maxFlow : Line p → ℝ
  nodeMaxFlow : Line p → ℝ
  nominal : Line p → ℝ
  minPower : Gen p → ℝ
  maxPower : Gen p → ℝ
  rampUp : Gen p → ℝ
  rampDown : Gen p → ℝ
  parentPower : Gen p → ℝ

structure Plan (p : Parameter) where
  angle : Bus p → ℝ
  shed : Bus p → ℝ
  power : Gen p → ℝ
  flow : Line p → ℝ
  closed : Line p → Bool
  overloaded : Line p → Bool

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ b, d.minAngle ≤ x.angle b ∧ x.angle b ≤ d.maxAngle ∧ 0 ≤ x.shed b) ∧
  (∀ b, (∑ l, if d.fromBus l = b then x.flow l else 0) -
    (∑ l, if d.toBus l = b then x.flow l else 0) +
    (∑ g ∈ d.busGenerators b, x.power g) + x.shed b = d.demand b) ∧
  (∀ g, 0 ≤ x.power g ∧ d.minPower g ≤ x.power g ∧ x.power g ≤ d.maxPower g ∧
    x.power g - d.parentPower g ≤ d.rampUp g ∧ d.parentPower g - x.power g ≤ d.rampDown g) ∧
  (∀ l, let z := bit (x.closed l)
        let a := bit (d.available l)
        let k := |d.susceptance l * (d.maxAngle - d.minAngle)|
        let gap := d.susceptance l * (x.angle (d.fromBus l) - x.angle (d.toBus l)) - x.flow l
        let extra := (d.nodeMaxFlow l - d.nominal l) * bit (x.overloaded l)
        d.minFlow l * z ≤ x.flow l ∧ x.flow l ≤ d.maxFlow l * z ∧ z ≤ a ∧
          0 ≤ gap + (2-z-a)*k ∧ gap - (2-z-a)*k ≤ 0 ∧
          x.flow l - extra ≤ d.nominal l ∧ -d.nominal l ≤ x.flow l + extra)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => (∑ g ∈ d.priced, d.productionCost g * x.power g) + ∑ b, d.sheddingCost * x.shed b
  sense := .min

end
end WholeReference
