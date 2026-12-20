import Init

namespace ReformulationCheck

/-- P and D represent admissible price and mean-demand vectors, including their
    domains. W carries exogenous randomness; the noise can depend on price. -/
structure Market (K W H P D : Type) where
  horizon : Nat
  products : Nat
  priceCoord : P → Nat → K
  rateCoord : D → Nat → K
  rate : P → D
  price : D → P
  initial : Nat → K
  observed : (H → P) → W → Nat → H
  stock : (H → P) → W → Nat → Nat → K
  noise : W → Nat → P → Nat → K
  almostSure : (H → P) → (W → Prop) → Prop
  expectation : (H → P) → (W → K) → K

variable {K W H P D : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [Min K] [Max K]
variable (m : Market K W H P D)
def demand (p : H → P) (d : H → D) (ω : W) (t i : Nat) :=
  m.rateCoord (d (m.observed p ω t)) i + m.noise ω t (p (m.observed p ω t)) i

def stockBalance (p : H → P) (d : H → D) : Prop :=
  m.almostSure p fun ω =>
    (∀ i, i < m.products → m.stock p ω 0 i = m.initial i) ∧
    ∀ t, t < m.horizon → ∀ i, i < m.products →
      m.stock p ω (t+1) i = max 0 (m.stock p ω t i - demand m p d ω t i)

def revenue (p : H → P) (d : H → D) : K :=
  m.expectation p fun ω =>
    (List.range m.horizon).foldl (fun total t =>
      (List.range m.products).foldl (fun acc i =>
        acc + m.priceCoord (p (m.observed p ω t)) i *
          min (demand m p d ω t i) (m.stock p ω t i)) total) 0

/-- Change the coordinate of the adaptive action before the demand draw.
    Both directions preserve the stock equation and the inventory-capped revenue
    under the same price-dependent noise and law. -/
theorem equivalent (pr : ∀ p, m.price (m.rate p) = p)
    (rp : ∀ d, m.rate (m.price d) = d) (posted : H → P) (value : K) :
    (∃ p, p = posted ∧ stockBalance m p (m.rate ∘ p) ∧ revenue m p (m.rate ∘ p) = value) ↔
    (∃ d, m.price ∘ d = posted ∧ stockBalance m (m.price ∘ d) d ∧
      revenue m (m.price ∘ d) d = value) := by
  constructor
  · rintro ⟨p, h⟩
    refine ⟨m.rate ∘ p, ?_⟩
    have e : m.price ∘ (m.rate ∘ p) = p := by funext x; exact pr _
    rwa [e]
  · rintro ⟨d, h⟩
    refine ⟨m.price ∘ d, ?_⟩
    have e : m.rate ∘ (m.price ∘ d) = d := by funext x; exact rp _
    rwa [e]

end ReformulationCheck
