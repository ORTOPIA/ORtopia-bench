import Contract

-- P0427
-- Source: L14
-- Scope: Squared-distance objective with one group, one sample, two representatives and one coordinate. Integer nonnegative coordinates and fractional assignment weights on a common grid; cost numerator uses that same denominator.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.sample ∧ 0 ≤ x.reprA ∧ 0 ≤ x.reprB ∧ 0 ≤ x.weightA ∧ 0 ≤ x.weightB ∧ x.weightA + x.weightB = x.scale ∧ 0 < x.scale

def row (x : Input) : Prop :=
  x.costNumerator = x.weightA * (x.reprA - x.sample) ^ 2 + x.weightB * (x.reprB - x.sample) ^ 2

def pass : Input :=
  { sample := 3, reprA := 1, reprB := 4, weightA := 1, weightB := 2, scale := 3, costNumerator := 6 }

def fail : Input :=
  { sample := 3, reprA := 1, reprB := 4, weightA := 1, weightB := 2, scale := 3, costNumerator := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
