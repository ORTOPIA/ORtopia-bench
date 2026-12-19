import Contract

-- P0363
-- Source: L54
-- Scope: A station visit links mutually exclusive charging and discharging to the vehicle visiting that station in one period. Counts are binary per visit and action.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.charging ≤ 1 ∧ x.discharging ≤ 1 ∧ x.visited ≤ 1

def row (x : Input) : Prop :=
  x.charging + x.discharging ≤ x.visited

def pass : Input :=
  { charging := 0, discharging := 1, visited := 1 }

def fail : Input :=
  { charging := 1, discharging := 0, visited := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
