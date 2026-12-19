import Contract

namespace Standard

-- Source: L19
-- Scope: One drug-period threshold linearization, rows (10a) through (10d). Use integer units, with nonnegative concentration and threshold. Positivity of the effective variable is tested inside the row.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.concentration ∧
  0 ≤ x.threshold ∧
  0 < x.bound ∧
  (x.switchOn = 0 ∨ x.switchOn = 1)

def row (x : Input) : Prop :=
  0 ≤ x.effective ∧ x.concentration - x.threshold ≤ x.effective ∧ x.effective ≤ x.bound * x.switchOn ∧ x.effective ≤ x.concentration - x.threshold + x.bound * (1-x.switchOn)

def pass : Input := { effective := 3, concentration := 7, threshold := 4, bound := 10, switchOn := 1 }
def fail : Input := { effective := 4, concentration := 7, threshold := 4, bound := 10, switchOn := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
