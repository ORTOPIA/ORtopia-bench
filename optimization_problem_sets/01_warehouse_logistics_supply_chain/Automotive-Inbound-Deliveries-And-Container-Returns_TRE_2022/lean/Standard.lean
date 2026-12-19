import Contract

namespace Standard

-- Scope: One supplier's stock updating equation, specialized to four periods, with fractions in hundredths. Receipts aggregate the three modes and safety stock enters only in the first period.
-- Source: L44
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.received ≤ 100 ∧ v.firstPeriod ≤ 1

def row (v : Input) : Prop :=
  v.endingStock + 25 = v.previous + v.received + v.safetyStock * v.firstPeriod

def pass : Input := ⟨20, 35, 10, 1, 40⟩
def fail : Input := ⟨20, 35, 10, 0, 40⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
