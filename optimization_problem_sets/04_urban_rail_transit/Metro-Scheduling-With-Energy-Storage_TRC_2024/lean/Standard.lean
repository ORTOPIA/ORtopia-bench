import Contract

namespace Standard

-- Scope: One train at one station, with integer-valued passenger flows and capacity 1200. Boarding equals the smaller of waiting demand and seats available after alighting.
-- Source: L37
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.onboard ≤ 1200 ∧ v.alighting ≤ v.onboard

def row (v : Input) : Prop :=
  v.boarding = min v.waiting (1200 - v.onboard + v.alighting)

def pass : Input := ⟨1195, 2, 11, 7⟩
def fail : Input := ⟨1195, 2, 11, 8⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
