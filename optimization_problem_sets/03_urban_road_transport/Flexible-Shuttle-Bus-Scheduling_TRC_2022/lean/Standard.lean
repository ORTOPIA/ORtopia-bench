import Contract

namespace Standard

-- Source: L36
-- Scope: New passenger-group pickup window, on integer time inputs. Pickup must follow availability and obey the maximum waiting time.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.earliest ∧
  0 ≤ x.pickup ∧
  0 ≤ x.waitLimit

def row (x : Input) : Prop :=
  x.pickup - x.earliest ≤ x.waitLimit ∧ x.earliest ≤ x.pickup

def pass : Input := { earliest := 5, pickup := 8, waitLimit := 3 }
def fail : Input := { earliest := 5, pickup := 4, waitLimit := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
