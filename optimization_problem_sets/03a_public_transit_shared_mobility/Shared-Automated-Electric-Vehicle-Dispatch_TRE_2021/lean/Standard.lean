import Contract

-- P0451
-- Source: L55
-- Scope: Queue update with an existing request (chi=1) in one slot. Integral head age and interarrival time, binary assignment. Truncated natural subtraction is the positive part in equation (1) at line 55.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.assigned ≤ 1

def row (x : Input) : Prop :=
  x.nextAge = x.age + 1 - x.assigned * x.interarrival

def pass : Input :=
  { age := 2, nextAge := 0, assigned := 1, interarrival := 4 }

def fail : Input :=
  { age := 2, nextAge := 1, assigned := 1, interarrival := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
