import Contract

namespace Standard

-- Scope: An active relief group in one period, with positive whole-unit demand, total whole-unit shipments and fulfillment measured in hundredths. Tests the ratio definition before utility normalization.
-- Source: L22
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.demand ∧ v.fulfilledPct ≤ 100

def row (v : Input) : Prop :=
  100 * v.shipment = v.demand * v.fulfilledPct

def pass : Input := ⟨6, 8, 75⟩
def fail : Input := ⟨6, 8, 74⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
