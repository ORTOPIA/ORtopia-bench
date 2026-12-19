import Init

namespace ReformulationCheck

/- For a daily action, retain every legal customer amount, truck count and the
supplier's separate external sale.  The continuation value is evaluated on the
source's clipped next state for every realization. -/
variable {Customer Shock R : Type} [Add R] [Sub R] [Mul R] [Neg R] [LE R]
  [OfNat R 0] [Min R]

structure Action (Customer R : Type) where
  sell : R
  shipment : Customer → R
  trucks : Customer → Nat

structure Data (Customer Shock R : Type) where
  depot : R
  capacity0 : R
  inventory : Customer → R
  capacity : Customer → R
  truckLoad : Nat → R
  fleet : Nat
  countTrucks : (Customer → Nat) → Nat
  sum : (Customer → R) → R
  haulCost : Customer → Nat → R
  salePrice : R
  holding0 : R
  holding : R
  lost : R
  production : Shock → R
  demand : Shock → Customer → R
  positive : R → R
  shortage : R → R
  expectation : (Shock → R) → R
  continuation : R → (Customer → R) → R

def allowed (d : Data Customer Shock R) (a : Action Customer R) : Prop :=
  a.sell + d.sum a.shipment ≤ d.depot ∧ d.countTrucks a.trucks ≤ d.fleet ∧ 0 ≤ a.sell ∧
  ∀ i, 0 ≤ a.shipment i ∧ a.shipment i ≤ d.truckLoad (a.trucks i) ∧
    d.inventory i + a.shipment i ≤ d.capacity i

def afterDepot (d : Data Customer Shock R) (a : Action Customer R) :=
  d.depot - (a.sell + d.sum a.shipment)

def afterStore (d : Data Customer Shock R) (a : Action Customer R) (i : Customer) :=
  d.inventory i + a.shipment i

def bellmanScore (d : Data Customer Shock R) (a : Action Customer R)
    (depotStock : R) (storeStock : Customer → R) :=
  -d.salePrice * a.sell + d.sum (fun i => d.haulCost i (a.trucks i)) +
  d.expectation (fun o =>
    let total := depotStock + d.production o
    let nextDepot := min total d.capacity0
    let residual := fun i => storeStock i - d.demand o i
    let nextStore := fun i => d.positive (residual i)
    (-d.salePrice) * d.positive (total - d.capacity0) + d.holding0 * nextDepot +
      d.sum (fun i => d.holding * nextStore i + d.lost * d.shortage (residual i)) +
      d.continuation nextDepot nextStore)

/-- Elimination of the post-decision stocks preserves the attainable Bellman
score for each action and every continuation function. Both versions minimize. -/
theorem equivalent (d : Data Customer Shock R) (a : Action Customer R) (v : R) :
    (∃ s0 s, s0 = afterDepot d a ∧ (∀ i, s i = afterStore d a i) ∧
       allowed d a ∧ bellmanScore d a s0 s = v) ↔
    (allowed d a ∧ bellmanScore d a (afterDepot d a) (afterStore d a) = v) := by
  constructor
  · rintro ⟨s0, s, rfl, hs, h⟩
    have he : s = afterStore d a := funext hs
    subst s
    exact h
  · intro h
    exact ⟨afterDepot d a, afterStore d a, rfl, fun _ => rfl, h⟩

end ReformulationCheck

