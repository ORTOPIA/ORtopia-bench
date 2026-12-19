import Init

namespace ReformulationCheck

/-- H records all current product contexts and past observations before the next view.
    W also includes any policy randomization. Utility inputs in the expectation
    use the true product coefficients, even though the seller does not observe them. -/
structure Market (K W H I : Type) where
  periods : Nat
  openingInfo : W → Nat → H
  viewed : W → Nat → I
  contextScore : W → Nat → I → K
  priceSlope : I → K
  link : K → K
  low : K
  high : K
  /-- The trajectory law can depend on the whole posted-price rule through
      earlier sales and the observations available at the current time. -/
  expectation : (H → I → K) → (W → K) → K

variable {K W H I : Type} [OfNat K 0] [Add K] [Mul K] [LE K]
variable (m : Market K W H I)
abbrev Policy (H I K : Type) := H → I → K

def inRange (π : Policy H I K) : Prop :=
  ∀ h i, m.low ≤ π h i ∧ π h i ≤ m.high

def fetchedPrice (π : Policy H I K) (ω : W) (t : Nat) :=
  π (m.openingInfo ω t) (m.viewed ω t)

def conditionalRevenue (p : K) (ω : W) (t : Nat) :=
  let i := m.viewed ω t
  p * m.link (m.contextScore ω t i + m.priceSlope i * p)

def expectedRevenue (π : Policy H I K) (p : W → Nat → K) :=
  (List.range m.periods).foldl (fun a t =>
    a + m.expectation π (fun ω => conditionalRevenue m (p ω t) ω t)) 0

/-- Eliminate the price of the viewed product, which is fixed once the seller
    has posted the entire menu and the customer has searched an item. This does
    not allow the menu to depend on the subsequent view. -/
theorem equivalent (π : Policy H I K) (value : K) :
    (∃ (p : W → Nat → K), inRange m π ∧
      (∀ ω t, p ω t = π (m.openingInfo ω t) (m.viewed ω t)) ∧ expectedRevenue m π p = value) ↔
    (inRange m π ∧
      (List.range m.periods).foldl (fun a t => a + m.expectation π
        (fun ω => let i := m.viewed ω t
                  let q := π (m.openingInfo ω t) i
                  q * m.link (m.contextScore ω t i + m.priceSlope i * q))) 0 = value) := by
  constructor
  · rintro ⟨p, hf, hp, hv⟩
    have e : p = fetchedPrice m π := funext (fun ω => funext (hp ω))
    exact ⟨hf, by rw [e] at hv; exact hv⟩
  · rintro ⟨hf, hv⟩
    exact ⟨fetchedPrice m π, hf, fun _ _ => rfl, hv⟩

end ReformulationCheck
