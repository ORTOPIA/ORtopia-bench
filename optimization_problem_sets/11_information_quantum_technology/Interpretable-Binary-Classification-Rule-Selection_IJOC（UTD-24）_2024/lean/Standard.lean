import Contract

namespace Standard

-- Scope: For a single labeled sample with two features, apply BP4-a on positive samples and BP4-b on negative samples (line 52). The class-specific inequalities are one-sided.
-- Source: L46
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.positive ≤ 1 ∧ v.featureA ≤ 1 ∧ v.featureB ≤ 1 ∧ v.selectedA ≤ 1 ∧ v.selectedB ≤ 1 ∧ v.truth ≤ 1

def row (v : Input) : Prop :=
  if v.positive = 1 then v.truth + (1 - v.featureA) * v.selectedA ≤ 1 ∧ v.truth + (1 - v.featureB) * v.selectedB ≤ 1 else 1 ≤ v.truth + (1 - v.featureA) * v.selectedA + (1 - v.featureB) * v.selectedB

def pass : Input := ⟨1, 1, 1, 1, 1, 0⟩
def fail : Input := ⟨0, 1, 1, 1, 1, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
