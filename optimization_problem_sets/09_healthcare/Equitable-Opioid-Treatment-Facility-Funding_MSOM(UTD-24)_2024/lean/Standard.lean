import Contract

namespace Standard

-- Source: L63
-- Scope: Facility over-budget epigraph at integer values. FacilityCount aggregates facilities across counties, and allowance denotes N.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.facilityCount ∧
  0 ≤ x.allowance ∧
  0 ≤ x.overBudget

def row (x : Input) : Prop :=
  x.facilityCount - x.allowance ≤ x.overBudget

def pass : Input := { facilityCount := 8, allowance := 5, overBudget := 3 }
def fail : Input := { facilityCount := 8, allowance := 5, overBudget := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
