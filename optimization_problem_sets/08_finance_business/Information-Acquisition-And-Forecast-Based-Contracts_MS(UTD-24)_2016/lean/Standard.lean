import Contract

namespace Standard

-- Source: L25
-- Scope: Truth-telling IC1 for one realized signal and one fixed possible misreport in formulation P2. The two coordinates are the respective interim payoffs on an integer grid; the other IC and participation constraints are outside this row.
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.truth ≥ x.misreport

def pass : Input := { truth := 5, misreport := 4 }
def fail : Input := { truth := 3, misreport := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
