import Contract

-- P0025
-- Source: L27
-- Scope: One anesthesiologist, two regular sites and the on-call roster in one period. Applies to first-stage binary assignments.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.onCall ≤ 1 ∧ x.siteA ≤ 1 ∧ x.siteB ≤ 1

def row (x : Input) : Prop :=
  x.onCall + x.siteA + x.siteB ≤ 1

def pass : Input :=
  { onCall := 1, siteA := 0, siteB := 0 }

def fail : Input :=
  { onCall := 1, siteA := 1, siteB := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
