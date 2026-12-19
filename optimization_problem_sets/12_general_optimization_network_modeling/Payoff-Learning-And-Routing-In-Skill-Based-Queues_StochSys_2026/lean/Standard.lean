import Contract

namespace Standard

-- Scope: Expected-completion bound for one server and observation time. Two compatible customer classes; service rate, epsilon, expectations and time are restricted to whole units.
-- Source: L18
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.serviceRate ∧ 0 < v.slack ∧ v.slack < v.serviceRate

def row (v : Input) : Prop :=
  v.completedA + v.completedB + v.time * v.slack ≤ v.time * v.serviceRate

def pass : Input := ⟨3, 4, 1, 5, 4⟩
def fail : Input := ⟨3, 4, 1, 5, 5⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
