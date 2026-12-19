import Contract

namespace Standard

-- Source: L45
-- Scope: Arrival-time recurrence (D2) on one successive customer pair, with integer travel and service times.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.priorArrival ∧
  0 ≤ x.service ∧
  0 ≤ x.travel ∧
  0 ≤ x.arrival

def row (x : Input) : Prop :=
  x.arrival = x.priorArrival + x.service + x.travel

def pass : Input := { priorArrival := 4, service := 2, travel := 3, arrival := 9 }
def fail : Input := { priorArrival := 4, service := 2, travel := 3, arrival := 7 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
