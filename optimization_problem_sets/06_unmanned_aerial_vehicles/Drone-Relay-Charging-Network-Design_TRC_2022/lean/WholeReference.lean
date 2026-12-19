import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  hubs : Nat
  stations : Nat
  demands : Nat
  arcs : Nat

abbrev Node (p : Parameter) := Sum (Fin p.hubs) (Fin p.stations)
structure Input (p : Parameter) where
  origin : Fin p.arcs → Node p
  destination : Fin p.arcs → Fin p.stations
  length : Fin p.arcs → ℝ
  radius : ℝ
  demandDistance : Fin p.stations → Fin p.demands → ℝ
  theta : ℝ
  travelScale : ℝ
  facilityScale : ℝ

def legal {p : Parameter} (d : Input p) : Prop :=
  0 ≤ d.theta ∧ d.theta ≤ 1 ∧ 0 < d.travelScale ∧ 0 < d.facilityScale ∧
  0 ≤ d.radius ∧ (∀ i n, 0 ≤ d.demandDistance i n) ∧
  (∀ e, 0 ≤ d.length e ∧ d.length e ≤ 2 * d.radius ∧ d.origin e ≠ .inr (d.destination e)) ∧
  Function.Injective (fun e => (d.origin e, d.destination e))

structure Plan (p : Parameter) where
  active : Fin p.stations → Bool
  attached : Fin p.hubs → Fin p.stations → Bool
  used : Fin p.hubs → Fin p.stations → Fin p.arcs → Bool

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def outgoing {p : Parameter} (d : Input p) (x : Plan p)
    (s : Fin p.hubs) (i : Fin p.stations) (k : Node p) : ℝ :=
  ∑ e, if d.origin e = k then bit (x.used s i e) else 0

def incoming {p : Parameter} (d : Input p) (x : Plan p)
    (s : Fin p.hubs) (i : Fin p.stations) (k : Node p) : ℝ :=
  ∑ e, if Sum.inr (d.destination e) = k then bit (x.used s i e) else 0

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ s i k, outgoing d x s i k - incoming d x s i k =
    if k = .inl s then bit (x.attached s i) else if k = .inr i then -bit (x.attached s i) else 0) ∧
  (∀ s i, outgoing d x s i (.inl s) ≤ 1) ∧
  (∀ s i e, x.used s i e = true → x.attached s i = true ∧ x.active (d.destination e) = true) ∧
  (∀ i, (∑ s, bit (x.attached s i)) ≤ 1) ∧
  (∀ n, 1 ≤ ∑ s, ∑ i, if d.demandDistance i n ≤ d.radius then bit (x.attached s i) else 0)

def objective {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  d.theta / d.travelScale *
    (∑ s, ∑ i, ∑ e, d.length e * bit (x.used s i e && x.attached s i)) +
  (1 - d.theta) / d.facilityScale * (∑ i, bit (x.active i))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := objective
  sense := .min

end
end WholeReference
