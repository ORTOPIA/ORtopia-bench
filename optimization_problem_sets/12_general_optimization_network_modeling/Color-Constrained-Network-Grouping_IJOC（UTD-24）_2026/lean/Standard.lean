import Contract

namespace Standard

-- Scope: For a nonempty color class, beta and alpha counts sum the respective membership indicators. Cross-multiply the mean beta bound and limit alpha to one node of this color.
-- Source: L50
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.colorSize ∧ v.alphaCount ≤ v.colorSize ∧ v.betaCount ≤ v.colorSize

def row (v : Input) : Prop :=
  v.betaCount ≤ v.colorSize * v.alphaCount ∧ v.alphaCount ≤ 1

def pass : Input := ⟨3, 1, 2⟩
def fail : Input := ⟨3, 0, 2⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
