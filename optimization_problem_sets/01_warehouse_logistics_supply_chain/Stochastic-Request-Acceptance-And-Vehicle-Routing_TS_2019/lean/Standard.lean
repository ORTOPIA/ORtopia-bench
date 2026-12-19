import Contract

namespace Standard

-- Scope: Immediate reward for two distinct new customers equals the cardinality of the accepted subset, regardless of the chosen next location. Two acceptance decisions are binary.
-- Source: L96
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.firstAccepted ≤ 1 ∧ v.secondAccepted ≤ 1

def row (v : Input) : Prop :=
  v.reward = v.firstAccepted + v.secondAccepted

def pass : Input := ⟨1, 0, 1⟩
def fail : Input := ⟨1, 0, 2⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
