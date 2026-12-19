import Contract

namespace Standard

-- Source: L16
-- Scope: Information-acquisition IC for the no-forecast rebate contract with two equally likely forecast types. Payoffs and acquisition cost are in whole monetary units; each informed type may opt out.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.cost

def row (x : Input) : Prop :=
  2 * (x.uninformed + x.cost) ≥ max x.high 0 + max x.low 0

def pass : Input := { uninformed := 2, high := 8, low := -1, cost := 2 }
def fail : Input := { uninformed := 2, high := 8, low := -1, cost := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
