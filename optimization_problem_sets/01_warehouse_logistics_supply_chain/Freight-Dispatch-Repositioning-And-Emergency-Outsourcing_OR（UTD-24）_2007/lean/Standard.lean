import Contract

namespace Standard

-- Source: L18
-- Scope: Dispatch conservation (12) at one origin and period, with two available destination/service choices. Dispatch counts and starting resources are nonnegative integers.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.dispatchFirst ∧
  0 ≤ x.dispatchSecond ∧
  0 ≤ x.startingResources

def row (x : Input) : Prop :=
  x.dispatchFirst + x.dispatchSecond = x.startingResources

def pass : Input := { dispatchFirst := 2, dispatchSecond := 1, startingResources := 3 }
def fail : Input := { dispatchFirst := 2, dispatchSecond := 1, startingResources := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
