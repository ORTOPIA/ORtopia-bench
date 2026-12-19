import Contract

-- P0436
-- Source: L20
-- Scope: One branch voltage drop in a period, for signed integral power flows and integral resistance, reactance and voltage variables in the model's units.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.resistance ∧ 0 ≤ x.reactance ∧ 0 ≤ x.upstream ∧ 0 ≤ x.downstream

def row (x : Input) : Prop :=
  x.downstream = x.upstream - 2 * (x.resistance * x.activePower + x.reactance * x.reactivePower)

def pass : Input :=
  { upstream := 10, downstream := 6, resistance := 2, reactance := 1, activePower := 2, reactivePower := -2 }

def fail : Input :=
  { upstream := 10, downstream := 7, resistance := 2, reactance := 1, activePower := 2, reactivePower := -2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
