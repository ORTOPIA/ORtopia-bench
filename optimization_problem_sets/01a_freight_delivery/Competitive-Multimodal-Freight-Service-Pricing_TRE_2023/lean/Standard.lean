import Contract

-- P0028
-- Source: L46
-- Scope: Commodity conservation on one operator path, with an outside option and a competitive alternative available only for a competitive commodity. Integral flow slice. The absent competitive flow is represented by zero.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.competitive ≤ 1 ∧ 0 < x.demand ∧
  x.pathFlow ≤ x.demand ∧ x.outside ≤ x.demand ∧ x.competitor ≤ x.demand ∧
  (x.competitive = 0 → x.competitor = 0)

def row (x : Input) : Prop :=
  x.pathFlow + x.outside + x.competitive * x.competitor = x.demand

def pass : Input :=
  { pathFlow := 2, outside := 3, competitor := 1, competitive := 1, demand := 6 }

def fail : Input :=
  { pathFlow := 2, outside := 3, competitor := 1, competitive := 1, demand := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
