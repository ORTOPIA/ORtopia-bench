import Contract

namespace Standard

-- Scope: Scenario-specific freight loading limit for one train in K2. A binary conversion flag gates the original capacity, and each configured unit contributes c2 capacity.
-- Source: L43
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.converted ≤ 1

def row (v : Input) : Prop :=
  v.loaded ≤ v.originalCapacity * (1 - v.converted) + v.unitCapacity * v.configured

def pass : Input := ⟨9, 5, 3, 3, 1⟩
def fail : Input := ⟨10, 5, 3, 3, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
