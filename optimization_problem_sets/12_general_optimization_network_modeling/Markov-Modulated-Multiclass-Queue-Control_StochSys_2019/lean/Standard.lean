import Contract

namespace Standard

-- Source: L24
-- Scope: Instantaneous control simplex for two classes. The coordinates use a common positive denominator, representing all rational two-class controls.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.classOneNum ∧
  0 ≤ x.classTwoNum ∧
  0 < x.denom

def row (x : Input) : Prop :=
  x.classOneNum + x.classTwoNum = x.denom

def pass : Input := { classOneNum := 1, classTwoNum := 2, denom := 3 }
def fail : Input := { classOneNum := 2, classTwoNum := 2, denom := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
