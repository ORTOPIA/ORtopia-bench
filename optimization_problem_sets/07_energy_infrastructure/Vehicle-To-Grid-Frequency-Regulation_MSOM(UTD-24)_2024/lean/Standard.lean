import Contract

namespace Standard

-- Source: L58
-- Scope: Both period-k grid power bounds (27), on integer power inputs. Battery baseline is signed.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.reserve ∧
  0 ≤ x.chargeLimit ∧
  0 ≤ x.dischargeLimit

def row (x : Input) : Prop :=
  x.reserve + x.baseline ≤ x.chargeLimit ∧ x.reserve - x.baseline ≤ x.dischargeLimit

def pass : Input := { reserve := 4, baseline := -2, chargeLimit := 3, dischargeLimit := 6 }
def fail : Input := { reserve := 4, baseline := -2, chargeLimit := 3, dischargeLimit := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
