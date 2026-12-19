import Contract

namespace Standard

-- Scope: One storage transition with alpha=4/5 and beta=5/4. Whole-number state, charging and generation quantities; the equation is cleared of denominators.
-- Source: L41
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  20 * v.stored + 25 * v.generation = 20 * v.previous + 16 * v.charging

def pass : Input := ⟨8, 12, 5, 0⟩
def fail : Input := ⟨8, 13, 5, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Express the same storage law in units of twentieths, isolating the change of state on signed integers. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (20 * ((v.stored : Int) - (v.previous : Int)) = 16 * (v.charging : Int) - 25 * (v.generation : Int)) := by
  unfold domain at h
  unfold row
  omega

end Standard
