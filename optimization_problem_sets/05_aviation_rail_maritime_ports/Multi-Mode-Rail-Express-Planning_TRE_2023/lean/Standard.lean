import Contract

namespace Standard

-- Source: L66
-- Scope: Train-order compatibility (7) at one eligible mode-1 or mode-2 train. When the assignment flag is set, the order start cannot exceed the train time, using positive integer times.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.assigned = 0 ∨ x.assigned = 1) ∧
  0 < x.orderTime ∧
  0 < x.trainTime

def row (x : Input) : Prop :=
  x.assigned * (x.orderTime - x.trainTime) ≤ 0

def pass : Input := { assigned := 1, orderTime := 4, trainTime := 5 }
def fail : Input := { assigned := 1, orderTime := 6, trainTime := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
