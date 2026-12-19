import Init

namespace ReformulationCheck

inductive Machine where
  | up | down

/-- C represents the same payment, stopping and randomized-termination
contract for both initial machine states. H indexes time/history. -/
structure Data (C E H S : Type) where
  full : E
  predictableEffort : E → Prop
  paymentProcess : C → Prop
  validStopping : C → Prop
  validTerminationProbability : C → Prop
  utility : C → Machine → E → S
  promise : C → Machine → H → S
  profit : C → Machine → S

variable {C E H S : Type}

def processRows (d : Data C E H S) (c : C) : Prop :=
  d.paymentProcess c ∧ d.validStopping c ∧ d.validTerminationProbability c

def incentive [LE S] (d : Data C E H S) (c : C) (state : Machine) : Prop :=
  ∀ a, d.predictableEffort a → d.utility c state a ≤ d.utility c state d.full

def participation [OfNat S 0] [LE S] (d : Data C E H S) (c : C) (state : Machine) : Prop :=
  ∀ h, 0 ≤ d.promise c state h

def sourceOutcomes [LE S] [OfNat S 0] (d : Data C E H S) (c : C)
    (initial : Machine) (z : S) : Prop :=
  (processRows d c ∧ (∀ s, incentive d c s ∧ participation d c s) ∧
      d.profit c initial = z)

def rebuiltOutcomes [LE S] [OfNat S 0] (d : Data C E H S) (c : C)
    (initial : Machine) (z : S) : Prop :=
  ∃ upPay downPay : S, processRows d c ∧
      incentive d c .up ∧ incentive d c .down ∧
      participation d c .up ∧ participation d c .down ∧
      upPay = d.profit c .up ∧ downPay = d.profit c .down ∧
      (match initial with | .up => upPay | .down => downPay) = z

/-- Decompose the universal initial-state IC and participation constraints
into up/down checks, keeping a *single* contract. A two-entry payoff vector
retains the conditional objective for either specified starting state. -/
theorem equivalent [LE S] [OfNat S 0] (d : Data C E H S) (c : C)
    (initial : Machine) (z : S) :
    sourceOutcomes d c initial z ↔ rebuiltOutcomes d c initial z := by
  unfold sourceOutcomes rebuiltOutcomes
  constructor
  · intro ⟨hd, hall, hz⟩
    refine ⟨_, _, hd, (hall .up).1, (hall .down).1, (hall .up).2,
      (hall .down).2, rfl, rfl, ?_⟩
    cases initial <;> exact hz
  · intro ⟨_, _, hd, hu, hv, hpu, hpv, rfl, rfl, hz⟩
    refine ⟨hd, ?_, ?_⟩
    · intro state
      cases state with
      | up => exact ⟨hu, hpu⟩
      | down => exact ⟨hv, hpv⟩
    · cases initial <;> exact hz

end ReformulationCheck
