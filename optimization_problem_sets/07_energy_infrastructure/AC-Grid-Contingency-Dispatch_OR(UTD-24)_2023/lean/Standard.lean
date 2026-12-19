import Contract

namespace Standard

-- Scope: For a generator in one contingency, check both active and reactive power on a signed integer grid. Online units obey their normal limits; outaged units produce zero on both channels.
-- Source: L76
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.online ≤ 1 ∧ v.pMin ≤ v.pMax ∧ v.qMin ≤ v.qMax

def row (v : Input) : Prop :=
  if v.online = 1 then v.pMin ≤ v.p ∧ v.p ≤ v.pMax ∧ v.qMin ≤ v.q ∧ v.q ≤ v.qMax else v.p = 0 ∧ v.q = 0

def pass : Input := ⟨0, 0, 0, 2, 9, -3, 3⟩
def fail : Input := ⟨0, 2, 0, 2, 9, -3, 3⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
