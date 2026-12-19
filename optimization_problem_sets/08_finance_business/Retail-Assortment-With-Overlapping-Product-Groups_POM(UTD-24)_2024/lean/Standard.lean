import Contract

namespace Standard

-- Source: L36
-- Scope: Normalization (6a) with a single nest and one segment, positive integer c and nonnegative integer d. Both scaled continuous variables use a shared positive integer denominator.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.cost ∧
  0 ≤ x.weightNum ∧
  0 ≤ x.coefficient ∧
  0 ≤ x.zNum ∧
  0 < x.denom

def row (x : Input) : Prop :=
  x.cost * x.weightNum + x.coefficient * x.zNum = x.denom

def pass : Input := { cost := 2, weightNum := 1, coefficient := 1, zNum := 1, denom := 3 }
def fail : Input := { cost := 2, weightNum := 1, coefficient := 1, zNum := 0, denom := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
