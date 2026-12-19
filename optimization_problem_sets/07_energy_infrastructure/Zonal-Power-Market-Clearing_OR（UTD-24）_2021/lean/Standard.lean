import Contract

namespace Standard

-- Scope: One slow generator with one production bid. Integer capacities, binary commitment, accepted bid and reserve fractions in hundredths. Includes gating at lines 35–36.
-- Source: L37
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.onFlag ≤ 1 ∧ v.bidPct ≤ 100 ∧ v.reservePct ≤ 100

def row (v : Input) : Prop :=
  v.bidPct ≤ 100 * v.onFlag ∧ v.reservePct ≤ 100 * v.onFlag ∧ 100 * v.baseMWh * v.onFlag + v.bidMWh * v.bidPct + v.reserveMWh * v.reservePct ≤ 100 * v.maximum

def pass : Input := ⟨2, 4, 2, 5, 1, 50, 50⟩
def fail : Input := ⟨2, 4, 2, 4, 1, 50, 50⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
