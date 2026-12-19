import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Parcel allocation by truck or zone-specific robot (mathematical_model.tex:6–27). -/
namespace WholeReference
open scoped BigOperators

structure Parameter where
  parcels : Nat
  zones : Nat
  robots : Fin zones → Nat

abbrev Parcel (p : Parameter) := Fin p.parcels
abbrev Zone (p : Parameter) := Fin p.zones
abbrev Robot (p : Parameter) (z : Zone p) := Fin (p.robots z)

structure Input (p : Parameter) where
  home : Parcel p → Zone p
  weight : Parcel p → ℝ
  size : Parcel p → ℝ
  weightLimit : ℝ
  sizeLimit : ℝ
  distance : Parcel p → Parcel p → ℝ
  distanceLimit : ℝ
  truckCapacity : ℝ
  robotCapacity : ℝ
  truckUnit : ℝ
  robotUnit : ℝ
  truckFixed : ℝ
  robotFixed : ℝ

/-- The Bool fields impose the three binary domains. Nat plus the feasibility
lower bound imposes the positive-integer truck count (TeX:23). -/
structure Plan (p : Parameter) where
  truck : Parcel p → Bool
  deliver : Parcel p → (z : Zone p) → Robot p z → Bool
  enabled : (z : Zone p) → Robot p z → Bool
  trucks : Nat

abbrev Value (_ : Parameter) := ℝ

noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  1 ≤ x.trucks ∧
  (∀ i, bit (x.truck i) + (∑ r, bit (x.deliver i (d.home i) r)) = 1) ∧
  (∀ i, d.weight i > d.weightLimit ∨ d.size i > d.sizeLimit → x.truck i = true) ∧
  (∀ i z r, z ≠ d.home i → x.deliver i z r = false) ∧
  (∀ z r, (∑ i, if d.home i = z then bit (x.deliver i z r) else 0) ≤
    d.robotCapacity * bit (x.enabled z r)) ∧
  (∑ i, bit (x.truck i)) + (∑ z, ∑ r, bit (x.enabled z r)) ≤ d.truckCapacity * x.trucks ∧
  ∀ z r i j, d.distance i j > d.distanceLimit →
    bit (x.deliver i z r) + bit (x.deliver j z r) ≤ 1

/-- TeX:14–15. Each enabled robot incurs its fixed cost and one truck unit cost. -/
noncomputable def cost {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  d.truckUnit * (∑ i, bit (x.truck i)) + d.robotUnit * (∑ i, ∑ z, ∑ r, bit (x.deliver i z r)) +
  d.truckFixed * x.trucks + (d.robotFixed + d.truckUnit) * (∑ z, ∑ r, bit (x.enabled z r))

/-- Complete inputs use a distance matrix in one unit, with missing diagonal
entries already completed by zero (TeX:25–26). The synthetic example's fixed
costs and its particular oversize classification are not restrictions on input. -/
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  sense := .min
  accepts := fun _ => True
  feasible := feasible
  observe := fun _ x => x
  value := cost

end WholeReference
