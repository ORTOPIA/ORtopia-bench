import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  nodes : Nat
  arcs : Nat

inductive Kind where
  | entry | exitNode | internal
  deriving DecidableEq

structure Plan (p : Parameter) where
  pressure : Fin p.nodes → ℝ
  nomination : Fin p.nodes → ℝ
  flow : Fin p.arcs → ℝ

structure Input (p : Parameter) where
  kind : Fin p.nodes → Kind
  tail : Fin p.arcs → Fin p.nodes
  head : Fin p.arcs → Fin p.nodes
  pipe : Fin p.arcs → Bool
  resistor : Fin p.arcs → Bool
  pipePressureCoef : Fin p.arcs → ℝ
  pipeFlowCoef : Fin p.arcs → ℝ
  resistorCoef : Fin p.arcs → ℝ
  pressureLo : Fin p.nodes → ℝ
  pressureHi : Fin p.nodes → ℝ
  nominationLo : Fin p.nodes → ℝ
  nominationHi : Fin p.nodes → ℝ
  flowLo : Fin p.arcs → ℝ
  flowHi : Fin p.arcs → ℝ
  -- The source takes five evaluated cost expressions on the physical variables as instance data.
  component : Fin 5 → Plan p → ℝ

abbrev Value (_ : Parameter) := ℝ

def signedSquare (r : ℝ) := |r| * r

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i, d.pressureLo i ≤ x.pressure i ∧ x.pressure i ≤ d.pressureHi i) ∧
  (∀ i, if d.kind i = .internal then x.nomination i = 0 else
    d.nominationLo i ≤ x.nomination i ∧ x.nomination i ≤ d.nominationHi i) ∧
  (∀ i, (∑ a, if d.tail a = i then x.flow a else 0) -
    (∑ a, if d.head a = i then x.flow a else 0) = x.nomination i) ∧
  (∀ a, d.flowLo a ≤ x.flow a ∧ x.flow a ≤ d.flowHi a) ∧
  (∀ a, d.pipe a = true → (x.pressure (d.head a))^2 =
    d.pipePressureCoef a * (x.pressure (d.tail a))^2 - d.pipeFlowCoef a * signedSquare (x.flow a)) ∧
  (∀ a, d.resistor a = true → (x.pressure (d.tail a))^2 - (x.pressure (d.head a))^2 +
    signedSquare (x.pressure (d.tail a) - x.pressure (d.head a)) =
    2 * d.resistorCoef a * signedSquare (x.flow a))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ i, d.component i x
  sense := .min

end
end WholeReference
