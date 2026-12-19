import Contract

namespace Standard

-- Source: L14
-- Scope: One coordinate of the two-sided predicted-state restriction (50e). The reachable-set endpoint coordinates and state are represented in the same fixed scaling; the interval is nonempty.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.lower ≤ x.upper

def row (x : Input) : Prop :=
  x.lower ≤ x.state ∧ x.state ≤ x.upper

def pass : Input := { lower := -3, state := 5, upper := 5 }
def fail : Input := { lower := -3, state := 6, upper := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
