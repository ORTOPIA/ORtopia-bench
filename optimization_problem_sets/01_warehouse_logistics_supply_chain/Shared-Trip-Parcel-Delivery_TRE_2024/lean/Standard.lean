import Contract

namespace Standard

-- Source: L25
-- Scope: Final shared-trip leg: travel from the last parcel recipient to the occasional driver destination, in nonnegative integer time, subject to the driver arrival deadline.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.lastDrop ∧
  0 ≤ x.lastLeg ∧
  0 ≤ x.driverArrival ∧
  0 ≤ x.deadline

def row (x : Input) : Prop :=
  x.lastDrop + x.lastLeg ≤ x.driverArrival ∧ x.driverArrival ≤ x.deadline

def pass : Input := { lastDrop := 5, lastLeg := 2, driverArrival := 7, deadline := 8 }
def fail : Input := { lastDrop := 5, lastLeg := 2, driverArrival := 9, deadline := 8 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
