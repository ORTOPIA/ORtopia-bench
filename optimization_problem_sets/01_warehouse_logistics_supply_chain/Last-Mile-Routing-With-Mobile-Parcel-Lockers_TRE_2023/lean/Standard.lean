import Contract

namespace Standard

-- Source: L56
-- Scope: The approved physical model’s capacity between successive occurrences of the depot for one locker. This row specializes to two tasks on that same loading trip, with nonnegative integer task loads.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.loadA ∧ 0 ≤ x.loadB ∧ 0 < x.capacity

def row (x : Input) : Prop :=
  x.loadA + x.loadB ≤ x.capacity

def pass : Input := { loadA := 3, loadB := 4, capacity := 7 }
def fail : Input := { loadA := 3, loadB := 4, capacity := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
