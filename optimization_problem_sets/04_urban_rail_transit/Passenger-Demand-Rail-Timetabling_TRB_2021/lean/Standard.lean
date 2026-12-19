import Contract

namespace Standard

-- Scope: Two consecutive active departures on one line after the first service, in increasing integer slots on a fixed timetable horizon. Bound their separation by both headways.
-- Source: L31
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.previous ∧ v.previous < v.departure ∧ v.departure ≤ v.horizon ∧ v.minGap ≤ v.maxGap

def row (v : Input) : Prop :=
  v.previous + v.minGap ≤ v.departure ∧ v.departure ≤ v.previous + v.maxGap

def pass : Input := ⟨4, 9, 20, 3, 5⟩
def fail : Input := ⟨4, 10, 20, 3, 5⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. The elapsed departure gap is directly bounded by the minimum and maximum. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.minGap ≤ v.departure - v.previous ∧ v.departure - v.previous ≤ v.maxGap) := by
  unfold domain at h
  unfold row
  omega

end Standard
