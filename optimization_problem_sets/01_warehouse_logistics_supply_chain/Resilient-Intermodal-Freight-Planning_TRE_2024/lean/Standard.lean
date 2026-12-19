import Contract

namespace Standard

-- Scope: Scenario freight capacity on one arc; integer base capacity and total flow, percentage loss and two binary actions. Preparation and recovery restore 20% and 50% of base capacity respectively.
-- Source: L48
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.lossPct ≤ 100 ∧ v.prepared ≤ 1 ∧ v.recovered ≤ 1

def row (v : Input) : Prop :=
  100 * v.flow ≤ v.baseCapacity * (100 - v.lossPct + 20 * v.prepared + 50 * v.recovered)

def pass : Input := ⟨70, 100, 100, 1, 1⟩
def fail : Input := ⟨71, 100, 100, 1, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
