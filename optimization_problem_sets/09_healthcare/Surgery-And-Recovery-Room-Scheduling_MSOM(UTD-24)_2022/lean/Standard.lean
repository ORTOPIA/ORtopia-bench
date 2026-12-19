import Contract

namespace Standard

-- Source: L81
-- Scope: Stage handover (9) for one patient. Both completion times and the recovery duration are expressed in integer periods.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.finishOR ∧
  0 ≤ x.finishPACU ∧
  0 < x.recovery

def row (x : Input) : Prop :=
  x.finishPACU ≤ x.finishOR + x.recovery

def pass : Input := { finishOR := 4, finishPACU := 7, recovery := 3 }
def fail : Input := { finishOR := 4, finishPACU := 8, recovery := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
