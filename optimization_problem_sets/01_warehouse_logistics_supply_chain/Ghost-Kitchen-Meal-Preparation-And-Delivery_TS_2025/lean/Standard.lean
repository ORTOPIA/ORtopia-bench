import Contract

namespace Standard

-- Source: L167
-- Scope: Appendix (A10) at a fixed pair of distinct orders, vehicle and departure period. A selected adjacency requires both orders to be on that departure.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.adjacent = 0 ∨ x.adjacent = 1) ∧
  (x.firstOnVehicle = 0 ∨ x.firstOnVehicle = 1) ∧
  (x.secondOnVehicle = 0 ∨ x.secondOnVehicle = 1)

def row (x : Input) : Prop :=
  2 * x.adjacent ≤ x.firstOnVehicle + x.secondOnVehicle

def pass : Input := { adjacent := 1, firstOnVehicle := 1, secondOnVehicle := 1 }
def fail : Input := { adjacent := 1, firstOnVehicle := 1, secondOnVehicle := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
