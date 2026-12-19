import Contract

namespace Standard

-- Source: L59
-- Scope: Admissible discrete pickup and delivery insertion positions for one vehicle after adding a request (lines 59–62). Both positions refer to the new sequence and pickup must precede delivery.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  2 ≤ x.length ∧ 1 ≤ x.pickup ∧ x.pickup ≤ x.length ∧ 1 ≤ x.delivery ∧ x.delivery ≤ x.length

def row (x : Input) : Prop :=
  x.pickup ≤ x.length - 1 ∧ 2 ≤ x.delivery ∧ x.pickup < x.delivery

def pass : Input := { length := 5, pickup := 2, delivery := 5 }
def fail : Input := { length := 5, pickup := 4, delivery := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
