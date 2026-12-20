import Init

namespace ReformulationCheck

/-- A common observation tree for all demand laws. The history index excludes current demand.
    Opening inventories and their successors label the tree; feasibility enforces its balances. -/
structure Market (K W H S : Type) where
  horizon : Nat
  stores : List S
  initial : H
  history : (H → S → K) → W → Nat → H
  advance : H → List (K × K) → H
  opening : H → S → K
  demand : W → Nat → S → K
  warehouse : K
  penalty : S → K
  holding : S → K
  adjustedShipping : S → K
  disposal : K
  almostSure : (H → S → K) → (W → Prop) → Prop
  expectation : (H → S → K) → (W → K) → K

variable {K W H S : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [Max K] [Min K] [LE K]
variable (m : Market K W H S)

private def sumCells (f : Nat → S → K) : K :=
  (List.range m.horizon).foldl (fun a t => m.stores.foldl (fun b i => b + f t i) a) 0

def shipmentOf (level : H → S → K) (h : H) (i : S) := level h i - m.opening h i
def levelOf (ship : H → S → K) (h : H) (i : S) := m.opening h i + ship h i

def balances (level ship : H → S → K) (allowed : H → S → Prop) : Prop :=
  m.almostSure ship (fun ω =>
    m.history ship ω 0 = m.initial ∧
    sumCells m (fun t i => ship (m.history ship ω t) i) ≤ m.warehouse ∧
    ∀ t, t < m.horizon →
      let h := m.history ship ω t
      let feedback := m.stores.map fun i => (ship h i, min (level h i) (m.demand ω t i))
      m.history ship ω (t+1) = m.advance h feedback ∧
      ∀ i, i ∈ m.stores → allowed h i ∧
        m.opening (m.history ship ω (t+1)) i = max (level h i - m.demand ω t i) 0)

def cost (level ship : H → S → K) : K :=
  sumCells m (fun t i =>
    m.expectation ship (fun ω =>
      let y := level (m.history ship ω t) i
      let d := m.demand ω t i
      m.penalty i * max (d-y) 0 + m.holding i * max (y-d) 0) +
    m.adjustedShipping i * m.expectation ship (fun ω => ship (m.history ship ω t) i))
  + m.disposal * m.warehouse

/-- For a scalar with the stated additive cancellations (in particular the reals),
    both action coordinates attain exactly the same feasible costs. The domain row
    0 ≤ shipment is the translated level ≥ opening constraint. -/
theorem equivalent (addSub : ∀ a b : K, (a + b) - a = b)
    (subAdd : ∀ a b : K, a + (b - a) = b)
    (orderedSub : ∀ a b : K, 0 ≤ b - a ↔ a ≤ b)
    (shipments : H → S → K) (value : K) :
    (∃ y, shipmentOf m y = shipments ∧
      balances m y (shipmentOf m y) (fun h i => m.opening h i ≤ y h i) ∧
      cost m y (shipmentOf m y) = value) ↔
    (∃ q, q = shipments ∧ balances m (levelOf m q) q (fun h i => 0 ≤ q h i) ∧
      cost m (levelOf m q) q = value) := by
  constructor
  · rintro ⟨y, h⟩
    refine ⟨shipmentOf m y, ?_⟩
    have e : levelOf m (shipmentOf m y) = y := by
      funext x i
      exact subAdd _ _
    have eo : (fun x i => 0 ≤ shipmentOf m y x i) =
        (fun x i => m.opening x i ≤ y x i) :=
      funext (fun x => funext (fun i => propext (orderedSub _ _)))
    rwa [e, eo]
  · rintro ⟨q, h⟩
    refine ⟨levelOf m q, ?_⟩
    have e : shipmentOf m (levelOf m q) = q := by
      funext x i
      exact addSub _ _
    have eo : (fun x i => m.opening x i ≤ levelOf m q x i) = (fun x i => 0 ≤ q x i) := by
      funext x i
      apply propext
      rw [← orderedSub, levelOf, addSub]
    rwa [e, eo]

end ReformulationCheck
