import Contract

namespace Standard

-- Source: L83
-- Scope: One tank and time step in (3). Net injection may have either sign; volume, duration and injection are specialized to integer units.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.before ∧
  0 ≤ x.after ∧
  0 < x.stepLength

def row (x : Input) : Prop :=
  x.after = x.before - x.stepLength * x.injected

def pass : Input := { before := 4, after := 10, stepLength := 2, injected := -3 }
def fail : Input := { before := 4, after := 2, stepLength := 2, injected := -3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
