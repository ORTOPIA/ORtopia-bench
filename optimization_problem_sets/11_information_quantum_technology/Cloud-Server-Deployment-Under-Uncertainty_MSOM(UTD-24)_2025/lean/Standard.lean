import Contract

namespace Standard

-- Scope: New rows plus initially free rows cannot exceed total rows at one compatible data center. All three inputs are nonnegative row counts.
-- Source: L110
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.freeRows ≤ v.totalRows

def row (v : Input) : Prop :=
  v.freeRows + v.newRows ≤ v.totalRows

def pass : Input := ⟨9, 5, 4⟩
def fail : Input := ⟨9, 5, 5⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
