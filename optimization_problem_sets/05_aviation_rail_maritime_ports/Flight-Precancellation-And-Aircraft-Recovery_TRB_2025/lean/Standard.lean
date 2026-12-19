import Contract

namespace Standard

-- Scope: One flight and scenario. Count selected recovery routes covering the leg and its binary advance and real-time cancellations.
-- Source: L49
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.preCancel ≤ 1 ∧ v.recourseCancel ≤ 1

def row (v : Input) : Prop :=
  v.routeCount + v.preCancel + v.recourseCancel = 1

def pass : Input := ⟨0, 1, 0⟩
def fail : Input := ⟨1, 1, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. The only statuses are operated once, canceled in advance or canceled in recourse. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.routeCount = 1 ∧ v.preCancel = 0 ∧ v.recourseCancel = 0) ∨ (v.routeCount = 0 ∧ v.preCancel = 1 ∧ v.recourseCancel = 0) ∨ (v.routeCount = 0 ∧ v.preCancel = 0 ∧ v.recourseCancel = 1)) := by
  unfold domain at h
  unfold row
  omega

end Standard
