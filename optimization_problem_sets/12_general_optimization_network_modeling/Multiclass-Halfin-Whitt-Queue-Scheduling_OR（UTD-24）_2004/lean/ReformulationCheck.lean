import Init

namespace ReformulationCheck

abbrev State (I S : Type) := I → S
abbrev Feedback (I S : Type) := State I S → State I S

/-- The fixed diffusion data include the initial state, covariance and discount
through the common expected-cost evaluator for a drift and running cost. -/
structure Data (I S V : Type) where
  theta : S
  mu : I → S
  gamma : I → S
  unitCost : I → S
  sum : (I → S) → S
  measurable : Feedback I S → Prop
  discountedCost : Feedback I S → (State I S → S) → V

variable {I S V : Type}

def waiting [Sub S] (u : Feedback I S) : Feedback I S :=
  fun x i => x i - u x i

def serviceConstraints [LE S] [Min S] [OfNat S 0] (d : Data I S V)
    (u : Feedback I S) : Prop :=
  d.measurable u ∧ ∀ x, (∀ i, u x i ≤ x i) ∧ d.sum (u x) = min (d.sum x) 0

def value [Sub S] [Neg S] [Mul S] (d : Data I S V) (u q : Feedback I S) : V :=
  d.discountedCost (fun x i => -d.theta * d.mu i - d.gamma i * q x i - d.mu i * u x i)
    (fun x => d.sum (fun i => d.unitCost i * q x i))

def sourceOutcomes [LE S] [Min S] [OfNat S 0] [Sub S] [Neg S] [Mul S] (d : Data I S V) (u : Feedback I S) (z : V) : Prop :=
  (serviceConstraints d u ∧ value d u (waiting u) = z)

def rebuiltOutcomes [LE S] [Min S] [OfNat S 0] [Sub S] [Neg S] [Mul S] (d : Data I S V) (u : Feedback I S) (z : V) : Prop :=
  ∃ q : Feedback I S, (∀ x i, q x i = x i - u x i) ∧
      serviceConstraints d u ∧ value d u q = z

/-- Introducing an explicit feedback for every waiting class (rather than
substituting x-u in both the drift and cost) preserves every attainable
cost of the same service policy. -/
theorem equivalent [LE S] [Min S] [OfNat S 0] [Sub S] [Neg S] [Mul S]
    (d : Data I S V) (u : Feedback I S) (z : V) :
    sourceOutcomes d u z ↔ rebuiltOutcomes d u z := by
  unfold sourceOutcomes rebuiltOutcomes
  constructor
  · intro h
    exact ⟨waiting u, fun _ _ => rfl, h⟩
  · intro ⟨q, hq, h⟩
    have heq : q = waiting u := funext (fun x => funext (hq x))
    cases heq
    exact h

end ReformulationCheck
