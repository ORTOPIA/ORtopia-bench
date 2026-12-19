import Contract

-- P0011
-- Source: L116
-- Scope: The two travel-time inequalities (20) and (21) for one arc from a depot or order, on nonnegative integral times. Selecting the arc fixes arrival at departure plus service and travel.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.used ≤ 1 ∧ 0 < x.bigM

def row (x : Input) : Prop :=
  x.departure + x.service + x.travel ≤ x.arrival + x.bigM * (1 - x.used) ∧ x.arrival ≤ x.departure + x.service + x.travel + x.bigM * (1 - x.used)

def pass : Input :=
  { departure := 2, service := 1, travel := 3, arrival := 6, bigM := 10, used := 1 }

def fail : Input :=
  { departure := 2, service := 1, travel := 3, arrival := 7, bigM := 10, used := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
