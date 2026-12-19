import Contract

namespace Standard

-- Source: L20
-- Scope: Stop activation for one vehicle at one stop. The stop indicator bounds integer dwell above and below by the two stop-specific parameters.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.stops = 0 ∨ x.stops = 1) ∧
  0 ≤ x.minimum ∧
  0 ≤ x.maximum ∧
  0 ≤ x.dwell ∧
  x.minimum ≤ x.maximum

def row (x : Input) : Prop :=
  x.minimum * x.stops ≤ x.dwell ∧ x.dwell ≤ x.maximum * x.stops

def pass : Input := { stops := 1, minimum := 2, maximum := 5, dwell := 3 }
def fail : Input := { stops := 0, minimum := 2, maximum := 5, dwell := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
