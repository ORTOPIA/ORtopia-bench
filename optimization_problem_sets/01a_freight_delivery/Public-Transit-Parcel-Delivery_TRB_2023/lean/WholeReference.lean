import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! P0279. Path-flow formulation of the retained transit parcel model.
W is induced by both commodity and line roles. Entries outside W are padded
with zero, as stipulated in the reference. Each parcel uses one line and
contributes one unit of handling at *each* endpoint. -/
namespace WholeReference
open scoped BigOperators
set_option autoImplicit false

structure Parameter where
  fleets : Nat
  lines : Nat
  stops : Nat
  goods : Nat

structure Input (p : Parameter) where
  fleetOf : Fin p.lines → Fin p.fleets
  visits : Fin p.lines → Fin p.stops → Bool
  -- Ordering coordinates certify that every boarding stop precedes every alighting stop.
  position : Fin p.lines → Fin p.stops → Nat
  board : Fin p.lines → Fin p.stops → Bool
  alight : Fin p.lines → Fin p.stops → Bool
  origin : Fin p.goods → Fin p.stops → Bool
  destination : Fin p.goods → Fin p.stops → Bool
  stationFee : Fin p.stops → ℝ
  lineFee : Fin p.lines → ℝ
  fleetFee : Fin p.fleets → ℝ
  budget : ℝ
  maxStops : Nat
  maxLines : Nat
  maxFleets : Nat
  demand : Fin p.goods → ℝ
  lineCapacity : Fin p.lines → ℝ
  stationCapacity : Fin p.stops → ℝ

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ k, 0 ≤ d.demand k) ∧ (∀ l, 0 ≤ d.lineCapacity l) ∧ (∀ s, 0 ≤ d.stationCapacity s) ∧
  (∀ l s, d.board l s = true ∨ d.alight l s = true → d.visits l s = true) ∧
  ∀ l s t, d.board l s = true → d.alight l t = true → d.position l s < d.position l t

structure Plan (p : Parameter) where
  stopOn : Fin p.stops → Bool
  lineOn : Fin p.lines → Bool
  fleetOn : Fin p.fleets → Bool
  units : Fin p.goods → Fin p.lines → Fin p.stops → Fin p.stops → Nat

abbrev Value (_ : Parameter) := Nat
private def bit (b : Bool) : Nat := if b then 1 else 0

noncomputable def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k l s t, 0 < x.units k l s t → d.board l s = true ∧ d.origin k s = true ∧
    d.alight l t = true ∧ d.destination k t = true) ∧
  (∑ s, d.stationFee s * (bit (x.stopOn s) : ℝ)) +
    (∑ l, d.lineFee l * (bit (x.lineOn l) : ℝ)) +
    (∑ f, d.fleetFee f * (bit (x.fleetOn f) : ℝ)) ≤ d.budget ∧
  (∑ s, bit (x.stopOn s)) ≤ d.maxStops ∧ (∑ l, bit (x.lineOn l)) ≤ d.maxLines ∧
  (∑ f, bit (x.fleetOn f)) ≤ d.maxFleets ∧
  (∀ l, x.lineOn l = true → x.fleetOn (d.fleetOf l) = true) ∧
  (∀ s, x.stopOn s = true → ∃ l, x.lineOn l = true ∧ d.visits l s = true) ∧
  (∀ l, x.lineOn l = true →
    (∃ s, x.stopOn s = true ∧ d.board l s = true) ∧
    (∃ t, x.stopOn t = true ∧ d.alight l t = true)) ∧
  (∀ f, x.fleetOn f = true → ∃ l, d.fleetOf l = f ∧ x.lineOn l = true) ∧
  (∀ k, ((∑ l, ∑ s, ∑ t, x.units k l s t : Nat) : ℝ) ≤ d.demand k) ∧
  (∀ l, ((∑ k, ∑ s, ∑ t, x.units k l s t : Nat) : ℝ) ≤ d.lineCapacity l * bit (x.lineOn l)) ∧
  (∀ s, ((∑ k, ∑ l, ∑ t, (x.units k l s t + x.units k l t s) : Nat) : ℝ) ≤
    d.stationCapacity s * bit (x.stopOn s))

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun _ x => ∑ k, ∑ l, ∑ s, ∑ t, x.units k l s t
  sense := .max

end WholeReference
