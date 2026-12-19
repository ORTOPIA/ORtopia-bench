import Contract

namespace Standard

-- Scope: One customer's unique service, with counts of selected incoming truck arcs and incoming drone assignments across all admissible origins.
-- Source: L45
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.truckArrivals + v.droneArrivals = 1

def pass : Input := ⟨0, 1⟩
def fail : Input := ⟨1, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Exactly one of truck or drone supplies the unique incoming service. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.truckArrivals = 1 ∧ v.droneArrivals = 0) ∨ (v.truckArrivals = 0 ∧ v.droneArrivals = 1)) := by
  unfold domain at h
  unfold row
  omega

end Standard
