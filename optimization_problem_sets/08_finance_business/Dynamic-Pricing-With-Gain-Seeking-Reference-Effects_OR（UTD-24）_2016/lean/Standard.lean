import Contract

namespace Standard

-- Source: L12
-- Scope: Reference-price update for one period. Nonnegative prices share a fixed unit. The memory weight is a rational numerator over a positive denominator, with zero allowed and one excluded.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.den ∧ 0 ≤ x.memory ∧ x.memory < x.den ∧ 0 ≤ x.reference ∧ 0 ≤ x.price ∧ 0 ≤ x.nextRef

def row (x : Input) : Prop :=
  x.den * x.nextRef = x.memory * x.reference + (x.den - x.memory) * x.price

def pass : Input := { memory := 1, den := 4, reference := 8, price := 4, nextRef := 5 }
def fail : Input := { memory := 1, den := 4, reference := 8, price := 4, nextRef := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
