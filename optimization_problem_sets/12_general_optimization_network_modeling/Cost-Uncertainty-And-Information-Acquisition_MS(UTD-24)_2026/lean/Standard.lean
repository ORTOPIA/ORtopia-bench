import Contract

namespace Standard

-- Scope: A single coordinate of the three product-linearization inequalities in lines 41–43, on a binary decision and a selection weight measured in hundredths.
-- Source: L41
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.decision ≤ 1 ∧ v.weightPct ≤ 100 ∧ v.productPct ≤ 100

def row (v : Input) : Prop :=
  v.productPct ≤ 100 * v.decision ∧ v.productPct ≤ v.weightPct ∧ v.weightPct + 100 * v.decision ≤ v.productPct + 100

def pass : Input := ⟨1, 40, 40⟩
def fail : Input := ⟨1, 40, 39⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Copy the selection weight for an active decision and zero it for an inactive decision. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.decision = 0 ∧ v.productPct = 0) ∨ (v.decision = 1 ∧ v.productPct = v.weightPct)) := by
  unfold domain at h
  unfold row
  omega

end Standard
