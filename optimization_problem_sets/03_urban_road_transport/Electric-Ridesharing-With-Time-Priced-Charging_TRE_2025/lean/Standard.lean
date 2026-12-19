import Contract

namespace Standard

-- Scope: Start-of-charge tariff linearization for one timeslot on nonnegative integral tariff parameters, time, charge and big M. Includes the zeroing bounds of line 79, simplified for a nonnegative charge.
-- Source: L74
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.active ≤ 1

def row (v : Input) : Prop :=
  v.slope * v.time + v.intercept ≤ v.charge + v.bigM * (1 - v.active) ∧ v.charge ≤ v.slope * v.time + v.intercept + v.bigM * (1 - v.active) ∧ v.charge ≤ v.bigM * v.active

def pass : Input := ⟨8, 2, 3, 2, 12, 1⟩
def fail : Input := ⟨7, 2, 3, 2, 12, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
