import Contract

-- P0454
-- Source: L19
-- Scope: Allocation of a single impression type across one eligible guaranteed campaign and one spot buyer. Both fractions are numerators over the same positive denominator.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.denominator ∧ x.guaranteed ≤ x.denominator ∧ x.spot ≤ x.denominator

def row (x : Input) : Prop :=
  x.guaranteed + x.spot ≤ x.denominator

def pass : Input :=
  { guaranteed := 3, spot := 2, denominator := 5 }

def fail : Input :=
  { guaranteed := 3, spot := 3, denominator := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
