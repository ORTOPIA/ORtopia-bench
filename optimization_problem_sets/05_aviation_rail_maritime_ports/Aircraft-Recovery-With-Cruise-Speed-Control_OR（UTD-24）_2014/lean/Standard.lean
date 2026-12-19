import Contract

namespace Standard

-- Scope: A single flight's delay graph, with signed integral arrival deviation and nonnegative realized delay in the same time units.
-- Source: L63
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 ≤ v.delay

def row (v : Input) : Prop :=
  v.delay = max v.arrivalDeviation 0

def pass : Input := ⟨-3, 0⟩
def fail : Input := ⟨-3, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
