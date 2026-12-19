import Contract

namespace Standard

-- Source: L27
-- Scope: Customer coverage with two candidate routes. The incidence flags are fixed data and the other two flags are route selections.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.visitsA = 0 ∨ x.visitsA = 1) ∧
  (x.visitsB = 0 ∨ x.visitsB = 1) ∧
  (x.selectedA = 0 ∨ x.selectedA = 1) ∧
  (x.selectedB = 0 ∨ x.selectedB = 1)

def row (x : Input) : Prop :=
  x.visitsA * x.selectedA + x.visitsB * x.selectedB = 1

def pass : Input := { visitsA := 1, visitsB := 0, selectedA := 1, selectedB := 1 }
def fail : Input := { visitsA := 1, visitsB := 1, selectedA := 1, selectedB := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
