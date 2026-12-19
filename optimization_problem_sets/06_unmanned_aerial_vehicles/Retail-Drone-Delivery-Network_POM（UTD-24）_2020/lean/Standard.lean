import Contract

-- P0039
-- Source: L22
-- Scope: Service-arc coverage bound for integer network size n and arc length beta = pi times numerator/denominator. Cancel the positive factor pi in (P^M).

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.denominator

def row (x : Input) : Prop :=
  x.centers * x.numerator ≤ x.denominator

def pass : Input :=
  { centers := 3, numerator := 1, denominator := 3 }

def fail : Input :=
  { centers := 4, numerator := 1, denominator := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
