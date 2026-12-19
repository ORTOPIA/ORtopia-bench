import Contract

-- P0466
-- Source: L70
-- Scope: Price and purchase probability at one time under the admissible uniform valuation distribution on [0,1]. Both quantities use a common positive rational denominator.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.denominator ∧ x.price ≤ x.denominator ∧ x.purchaseProbability ≤ x.denominator

def row (x : Input) : Prop :=
  x.price + x.purchaseProbability = x.denominator

def pass : Input :=
  { price := 3, purchaseProbability := 2, denominator := 5 }

def fail : Input :=
  { price := 3, purchaseProbability := 3, denominator := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
