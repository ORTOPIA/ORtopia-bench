import Contract

namespace Standard

-- Scope: The full sequencing assignment block with two positions and two types, each with quota one. Check every row and column sum on this 2-by-2 binary matrix.
-- Source: L40
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.pos1TypeA ≤ 1 ∧ v.pos1TypeB ≤ 1 ∧ v.pos2TypeA ≤ 1 ∧ v.pos2TypeB ≤ 1

def row (v : Input) : Prop :=
  v.pos1TypeA + v.pos1TypeB = 1 ∧ v.pos2TypeA + v.pos2TypeB = 1 ∧ v.pos1TypeA + v.pos2TypeA = 1 ∧ v.pos1TypeB + v.pos2TypeB = 1

def pass : Input := ⟨1, 0, 0, 1⟩
def fail : Input := ⟨1, 0, 1, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. The two valid schedules are precisely the two permutations. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.pos1TypeA = 1 ∧ v.pos1TypeB = 0 ∧ v.pos2TypeA = 0 ∧ v.pos2TypeB = 1) ∨ (v.pos1TypeA = 0 ∧ v.pos1TypeB = 1 ∧ v.pos2TypeA = 1 ∧ v.pos2TypeB = 0)) := by
  unfold domain at h
  unfold row
  omega

end Standard
