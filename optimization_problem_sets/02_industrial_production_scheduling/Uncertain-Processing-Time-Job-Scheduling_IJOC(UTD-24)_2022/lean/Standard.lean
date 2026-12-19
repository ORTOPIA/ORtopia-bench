import Contract

namespace Standard

-- Source: L35
-- Scope: Start-to-assignment link for one resource, job, time and scenario. One is the scheduled start flag, the other the first-stage assignment.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.starts = 0 ∨ x.starts = 1) ∧
  (x.assigned = 0 ∨ x.assigned = 1)

def row (x : Input) : Prop :=
  x.starts ≤ x.assigned

def pass : Input := { starts := 0, assigned := 1 }
def fail : Input := { starts := 1, assigned := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
