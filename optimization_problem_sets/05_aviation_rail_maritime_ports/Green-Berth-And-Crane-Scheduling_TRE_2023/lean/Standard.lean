import Contract

namespace Standard

-- Scope: One ship, one tariff block comprising one hour start, and shore-power-compatible ship and berth. Count the hour only when connected and its start is in the half-open berthing interval.
-- Source: L69
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.startHour ≤ v.endHour ∧ v.connected ≤ 1

def row (v : Input) : Prop :=
  v.shoreHours = (if v.startHour ≤ v.tariffHour ∧ v.tariffHour < v.endHour then v.connected else 0)

def pass : Input := ⟨3, 6, 5, 1, 1⟩
def fail : Input := ⟨3, 6, 6, 1, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
