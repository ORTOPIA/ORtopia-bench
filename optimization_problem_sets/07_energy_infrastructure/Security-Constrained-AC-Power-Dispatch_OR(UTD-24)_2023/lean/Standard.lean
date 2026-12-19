import Contract

-- P0104
-- Source: L132
-- Scope: Active-power balance (2.1g) at one bus and state. Integer MW; generated, load and branch terms aggregate their specified sets, branch power is signed, imbalance slacks are nonnegative.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.plusSlack ∧ 0 ≤ x.minusSlack

def row (x : Input) : Prop :=
  x.generated - x.demand = x.linePower + x.transformerPower + x.plusSlack - x.minusSlack

def pass : Input :=
  { generated := 8, demand := 3, linePower := 4, transformerPower := 2, plusSlack := 1, minusSlack := 2 }

def fail : Input :=
  { generated := 8, demand := 3, linePower := 4, transformerPower := 2, plusSlack := 2, minusSlack := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
