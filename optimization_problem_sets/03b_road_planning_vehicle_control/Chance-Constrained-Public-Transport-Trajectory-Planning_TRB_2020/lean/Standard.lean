import Contract

namespace Standard

-- Source: L26
-- Scope: Strict terminal timetable position tracking tolerance (35) at one horizon end. The signed difference between reference and actual position and the positive tolerance share a fixed distance unit. Equality at either edge is outside the open interval.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.tol

def row (x : Input) : Prop :=
  -x.tol < x.error ∧ x.error < x.tol

def pass : Input := { error := -2, tol := 3 }
def fail : Input := { error := -3, tol := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
