import Init

namespace ReformulationCheck

abbrev Path (W K : Type) := W → Nat → K
structure Market (K W : Type) where
  lead : Nat
  demand : Path W K
  hold : K
  penalty : K
  count : Nat → K
  expectation : (W → K) → K
  /-- Conditional expectation of the supplied random variable given the state. -/
  conditional : (W → K × List K) → (W → K) → W → K
  limsup : (Nat → K) → K
  almostSure : (W → Prop) → Prop

variable {K W : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [Div K] [Max K] [LE K]
variable (m : Market K W)
def ending (stock : Path W K) (ω : W) (t : Nat) :=
  max (stock ω t - m.demand ω t) 0
def lost (stock : Path W K) (ω : W) (t : Nat) :=
  max (m.demand ω t - stock ω t) 0
def review (stock order : Path W K) (t : Nat) (ω : W) :=
  (stock ω t, (List.range (m.lead-1)).map (fun j => order ω (t+1+j)))

def policy (u : K) (stock order j : Path W K) : Prop :=
  0 < m.lead ∧ 0 ≤ u ∧ m.almostSure (fun ω =>
    stock ω 0 = 0 ∧ (∀ t, t < m.lead → order ω t = 0) ∧
    ∀ t, 0 ≤ stock ω t ∧ 0 ≤ order ω t ∧
      stock ω (t+1) = j ω t + order ω (t+1) ∧
      order ω (t+m.lead) = max (u - m.conditional (review m stock order t)
        (fun w => j w (t+m.lead-1)) ω) 0)

def averageCost (j l : Path W K) : K :=
  m.limsup fun n => m.expectation (fun ω =>
    (List.range (n+1)).foldl (fun acc k =>
      acc + (m.hold * j ω (m.lead+k) + m.penalty * l ω (m.lead+k))) 0 / m.count (n+1))

/-- Substitute the realized lost sales and ending inventory before taking any
    expectation or limsup. Preserve the same target and the same ordered
    pipeline at every review. No finite-horizon truncation or optimum required. -/
theorem equivalent (stock order : Path W K) (u value : K) :
    (∃ (j l : Path W K),
      (∀ ω t, j ω t = max (stock ω t - m.demand ω t) 0) ∧
      (∀ ω t, l ω t = max (m.demand ω t - stock ω t) 0) ∧
      policy m u stock order j ∧ averageCost m j l = value) ↔
    (policy m u stock order (ending m stock) ∧
      averageCost m (ending m stock) (lost m stock) = value) := by
  constructor
  · rintro ⟨j, l, hj, hl, hp, hv⟩
    have ej : j = ending m stock := funext (fun ω => funext (hj ω))
    have el : l = lost m stock := funext (fun ω => funext (hl ω))
    exact ⟨by simpa [ej] using hp, by simpa [ej, el] using hv⟩
  · rintro ⟨hp, hv⟩
    exact ⟨ending m stock, lost m stock, fun _ _ => rfl, fun _ _ => rfl, hp, hv⟩

end ReformulationCheck
