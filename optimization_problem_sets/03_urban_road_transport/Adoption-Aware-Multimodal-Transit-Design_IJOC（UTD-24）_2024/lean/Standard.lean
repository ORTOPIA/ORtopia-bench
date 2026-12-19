import Contract

namespace Standard

-- Scope: Path-cost bound at one trip and path, restricted to nonnegative integer costs and big-M values, with binary path feasibility.
-- Source: L52
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.pathFeasible ≤ 1

def row (v : Input) : Prop :=
  v.assignedCost ≤ v.pathCost + v.bigM * (1 - v.pathFeasible)

def pass : Input := ⟨7, 5, 2, 0⟩
def fail : Input := ⟨7, 5, 2, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
