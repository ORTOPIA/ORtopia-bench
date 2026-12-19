import Contract

namespace Standard

-- Scope: Route share simplex for a single period and OD pair with two route alternatives, represented exactly in hundredths.
-- Source: L52
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.routeOnePct ≤ 100 ∧ v.routeTwoPct ≤ 100

def row (v : Input) : Prop :=
  v.routeOnePct + v.routeTwoPct = 100

def pass : Input := ⟨35, 65⟩
def fail : Input := ⟨35, 64⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. The second percentage is the remainder after the first. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.routeTwoPct = 100 - v.routeOnePct) := by
  unfold domain at h
  unfold row
  omega

end Standard
