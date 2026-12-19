import Contract

namespace Standard

-- Scope: Activated arc capacity with two commodities, one candidate path using the arc per commodity and positive integer demands. Each traversal flag and the activation flag are binary.
-- Source: L18
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.demandA ∧ 0 < v.demandB ∧ v.usesA ≤ 1 ∧ v.usesB ≤ 1 ∧ v.enabled ≤ 1

def row (v : Input) : Prop :=
  v.demandA * v.usesA + v.demandB * v.usesB ≤ v.capacity * v.enabled

def pass : Input := ⟨3, 4, 1, 1, 7, 1⟩
def fail : Input := ⟨3, 4, 1, 1, 7, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. An open arc has ordinary capacity. With positive demands a closed arc forbids each traversal. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.enabled = 0 → v.usesA = 0 ∧ v.usesB = 0) ∧ (v.enabled = 1 → v.demandA * v.usesA + v.demandB * v.usesB ≤ v.capacity)) := by
  unfold domain at h
  unfold row
  have e : v.enabled = 0 ∨ v.enabled = 1 := by omega
  have a : v.usesA = 0 ∨ v.usesA = 1 := by omega
  have b : v.usesB = 0 ∨ v.usesB = 1 := by omega
  rcases e with he | he <;> rcases a with ha | ha <;> rcases b with hb | hb <;> simp [he, ha, hb] <;> omega

end Standard
