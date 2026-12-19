import Contract

-- P0181
-- Source: L46
-- Scope: One surgery and anesthesiologist: assignment is bounded by regular availability plus the on-call selection. Binary entries in one schedule.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.assigned ≤ 1 ∧ x.regular ≤ 1 ∧ x.called ≤ 1

def row (x : Input) : Prop :=
  x.assigned ≤ x.regular + x.called

def pass : Input :=
  { assigned := 1, regular := 0, called := 1 }

def fail : Input :=
  { assigned := 1, regular := 0, called := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
