import Contract

-- P0469
-- Source: L47
-- Scope: Typical customer's first-item purchase probability on a two-item offer. Attraction values use a common rational denominator with outside attraction one. The reported probability has its own positive denominator.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.attractionScale ∧ 0 < x.probDenominator ∧ x.probNumerator ≤ x.probDenominator ∧ x.attractionA ≤ x.attractionScale ∧ x.attractionB ≤ x.attractionScale

def row (x : Input) : Prop :=
  x.probNumerator * (x.attractionScale + x.attractionA + x.attractionB) = x.probDenominator * x.attractionA

def pass : Input :=
  { attractionA := 1, attractionB := 1, attractionScale := 2, probNumerator := 1, probDenominator := 4 }

def fail : Input :=
  { attractionA := 1, attractionB := 1, attractionScale := 2, probNumerator := 1, probDenominator := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
