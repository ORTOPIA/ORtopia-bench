import Contract

namespace Standard

-- Scope: One vehicle's delay from stop-line distance, arrival time and positive speed limit; whole-number distances, times and speeds. Multiply by the limit to keep division exact.
-- Source: L45
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.speedLimit

def row (v : Input) : Prop :=
  v.delay * v.speedLimit + v.distance = v.arrivalTime * v.speedLimit

def pass : Input := ⟨10, 24, 4, 4⟩
def fail : Input := ⟨10, 24, 4, 5⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
