import Contract

namespace Standard

-- Source: L33
-- Scope: Arc-use constraint (3) for a fleet of exactly one vehicle and one admissible non-depot-to-depot arc, retaining all three binary arc modes.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.modeZero = 0 ∨ x.modeZero = 1) ∧
  (x.modeOne = 0 ∨ x.modeOne = 1) ∧
  (x.modeTwo = 0 ∨ x.modeTwo = 1)

def row (x : Input) : Prop :=
  x.modeZero + x.modeOne + x.modeTwo ≤ 1

def pass : Input := { modeZero := 0, modeOne := 1, modeTwo := 0 }
def fail : Input := { modeZero := 0, modeOne := 1, modeTwo := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
