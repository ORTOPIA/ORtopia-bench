import Contract

namespace Standard

-- Source: L22
-- Scope: Controlled reset of the opening inventory (8). The binary reset removes all existing stock before ordering. The recorded retained quantity uses the same nonnegative unit.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.stock ∧ 0 ≤ x.kept ∧ (x.reset = 0 ∨ x.reset = 1)

def row (x : Input) : Prop :=
  x.kept = x.stock * (1 - x.reset)

def pass : Input := { stock := 7, reset := 1, kept := 0 }
def fail : Input := { stock := 7, reset := 1, kept := 7 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
