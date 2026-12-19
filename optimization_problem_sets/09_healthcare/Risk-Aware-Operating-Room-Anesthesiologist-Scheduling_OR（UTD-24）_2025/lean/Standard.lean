import Contract

namespace Standard

-- Source: L44
-- Scope: Anesthesiologist availability for a single assignment: regular availability plus the call-in flag bound the binary assignment.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.assigned = 0 ∨ x.assigned = 1) ∧
  (x.regular = 0 ∨ x.regular = 1) ∧
  (x.calledIn = 0 ∨ x.calledIn = 1)

def row (x : Input) : Prop :=
  x.assigned ≤ x.regular + x.calledIn

def pass : Input := { assigned := 1, regular := 0, calledIn := 1 }
def fail : Input := { assigned := 1, regular := 0, calledIn := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
