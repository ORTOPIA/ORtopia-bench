import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  trains : Nat
  stops : Nat
  orders : Nat
  scenarios : Nat

inductive TrainKind where
  | confirmed | reservable | cargo
  deriving DecidableEq

abbrev Train (p : Parameter) := Fin p.trains
abbrev Stop (p : Parameter) := Fin p.stops
abbrev Order (p : Parameter) := Fin p.orders
abbrev Scenario (p : Parameter) := Fin p.scenarios
structure Input (p : Parameter) where
  kind : Train p → TrainKind
  route : Train p → Finset (Stop p)
  first : Train p → Stop p
  probability : Scenario p → ℝ
  demand : Scenario p → Order p → Nat
  board : Order p → Stop p → Bool
  alight : Order p → Stop p → Bool
  transition : Train p → Stop p → Stop p → ℝ
  handling : Train p → Stop p → ℝ
  residual : Scenario p → Train p → ℝ
  confirmedCap : ℝ
  compartmentCap : ℝ
  cargoCap : ℝ
  maxReserve : Nat
  reserveCost : Train p → ℝ
  cargoCost : Train p → ℝ
  revenue : Order p → ℝ
  delay : Train p → Order p → ℝ
  rejection : Order p → ℝ

structure Plan (p : Parameter) where
  reserve : Train p → Nat
  enabled : Train p → Bool
  dispatch : Train p → Bool
  assign : Scenario p → Train p → Order p → Nat
  reject : Scenario p → Order p → Nat
  aboard : Scenario p → Train p → Stop p → Nat

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ k, d.first k ∈ d.route k) ∧ (∀ w, 0 ≤ d.probability w) ∧ (∑ w, d.probability w) = 1

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k, if d.kind k = .reservable then bit (x.enabled k) ≤ x.reserve k ∧
    (x.reserve k : ℝ) ≤ d.maxReserve * bit (x.enabled k)
    else x.reserve k = 0 ∧ x.enabled k = false) ∧
  (∀ k, d.kind k ≠ .cargo → x.dispatch k = false) ∧
  (∀ w i, (∑ k, x.assign w k i) + x.reject w i = d.demand w i) ∧
  (∀ w k, d.kind k = .confirmed → (∑ i, (x.assign w k i : ℝ)) ≤ d.confirmedCap) ∧
  (∀ w k, d.kind k = .reservable → (∑ i, (x.assign w k i : ℝ)) ≤
    d.residual w k * (1-bit (x.enabled k)) + d.compartmentCap * x.reserve k) ∧
  (∀ w k, (x.aboard w k (d.first k) : ℝ) = ∑ i, bit (d.board i (d.first k)) * x.assign w k i) ∧
  (∀ w k s, s ∈ d.route k → s ≠ d.first k → (x.aboard w k s : ℝ) =
    (∑ r ∈ d.route k, d.transition k r s * x.aboard w k r) +
      ∑ i, (bit (d.board i s) - bit (d.alight i s)) * x.assign w k i) ∧
  (∀ w k s, s ∉ d.route k → x.aboard w k s = 0) ∧
  (∀ w k s, d.kind k = .cargo → s ∈ d.route k → (x.aboard w k s : ℝ) ≤ d.cargoCap * bit (x.dispatch k)) ∧
  (∀ w k s, (∑ i, (bit (d.board i s) + bit (d.alight i s)) * x.assign w k i) ≤ d.handling k s)

def profit {p : Parameter} (d : Input p) (x : Plan p) (w : Scenario p) : ℝ :=
  (∑ k, ∑ i, (d.revenue i - d.delay k i) * x.assign w k i) -
    ∑ i, d.rejection i * x.reject w i

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => (∑ w, d.probability w * profit d x w) -
    (∑ k, d.reserveCost k * x.reserve k) - ∑ k, d.cargoCost k * bit (x.dispatch k)
  sense := .max

end
end WholeReference
