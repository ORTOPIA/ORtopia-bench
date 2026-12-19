import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev Parameter := Nat
abbrev Node (p : Parameter) := Option (Fin p)

structure Input (p : Parameter) where
  coordX : Node p → ℝ
  coordY : Node p → ℝ
  distance : Node p → Node p → ℝ
  truckSpeed : ℝ
  robotSpeed : ℝ
  service : ℝ
  loadTime : ℝ
  unloadTime : ℝ
  robotCapacity : Nat

def legal {p : Parameter} (d : Input p) : Prop :=
  0 < d.truckSpeed ∧ 0 < d.robotSpeed ∧ 0 ≤ d.service ∧ 0 ≤ d.loadTime ∧
  0 ≤ d.unloadTime ∧ ∀ a b, 0 ≤ d.distance a b ∧ (d.distance a b)^2 =
    (d.coordX a - d.coordX b)^2 + (d.coordY a - d.coordY b)^2

structure Operation (p : Parameter) where
  departure : Node p
  truck : List (Fin p)
  robot : List (Fin p)
  reunion : Node p
  deriving DecidableEq

def allowed {p : Parameter} (d : Input p) (o : Operation p) : Prop :=
  (o.truck ++ o.robot).Nodup ∧ o.robot.length ≤ d.robotCapacity

def distanceAlong {p : Parameter} (d : Input p) (last : Node p) :
    Node p → List (Fin p) → ℝ
  | a, [] => d.distance a last
  | a, i :: rest => d.distance a (some i) + distanceAlong d last (some i) rest

def operationCost {p : Parameter} (d : Input p) (o : Operation p) : ℝ :=
  let truck := 3600 * distanceAlong d o.reunion o.departure o.truck / d.truckSpeed +
    d.service * ((o.truck.length : ℝ) + if o.reunion.isSome then 1 else 0)
  let robot := if o.robot.isEmpty then 0 else
    3600 * distanceAlong d o.reunion o.departure o.robot / d.robotSpeed +
    (o.robot.length : ℝ) * d.service + d.loadTime + d.unloadTime
  max truck robot

structure Plan (p : Parameter) where
  selected : Finset (Operation p)
  boundary : Node p → Bool

abbrev Value (_ : Parameter) := ℝ
def visits {p : Parameter} (o : Operation p) (v : Node p) : Prop :=
  o.departure = v ∨ o.reunion = v ∨ ∃ i ∈ o.truck ++ o.robot, some i = v

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ o ∈ x.selected, allowed d o) ∧ (∀ v, ∃ o ∈ x.selected, visits o v) ∧
  (∀ v, (x.selected.filter fun o => o.departure = v).card ≤ (if x.boundary v then 1 else 0)) ∧
  (∀ v, (x.selected.filter fun o => o.departure = v).card =
    (x.selected.filter fun o => o.reunion = v).card) ∧
  (∀ S : Finset (Node p), none ∉ S → ∀ v ∈ S, x.boundary v = true →
    ∃ o ∈ x.selected, o.departure ∉ S ∧ o.reunion ∈ S) ∧
  (∃ o ∈ x.selected, o.reunion = none) ∧ x.boundary none = true

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ o ∈ x.selected, operationCost d o
  sense := .min

end
end WholeReference
