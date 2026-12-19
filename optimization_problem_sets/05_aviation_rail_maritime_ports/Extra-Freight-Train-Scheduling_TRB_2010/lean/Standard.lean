import Contract

namespace Standard

-- Scope: Run-time activation for one train, candidate route and leg on the 1440-minute horizon. An inactive route forces both recorded passage times to zero.
-- Source: L11
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.selected ≤ 1 ∧ v.departure ≤ 1440 ∧ v.arrival ≤ 1440

def row (v : Input) : Prop :=
  v.departure ≤ 1440 * v.selected ∧ v.arrival = v.departure + v.runtime * v.selected

def pass : Input := ⟨0, 0, 0, 8⟩
def fail : Input := ⟨0, 0, 8, 8⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
