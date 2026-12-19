import Contract

namespace Standard

-- Scope: Vehicle shipment capacity in one period and scenario for two customers with whole-unit deliveries. The depot-visit flag activates capacity.
-- Source: L48
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.visitDepot ≤ 1

def row (v : Input) : Prop :=
  v.shipmentA + v.shipmentB ≤ v.capacity * v.visitDepot

def pass : Input := ⟨3, 4, 7, 1⟩
def fail : Input := ⟨3, 4, 7, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
