import Contract

-- P0163
-- Source: L60
-- Scope: One charging visit. Start follows the arrival period, finish precedes or equals next departure, and activity for an integer period is determined by the half-open interval (L60–61).

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.active ≤ 1

def row (x : Input) : Prop :=
  x.arrival + 1 ≤ x.start ∧ x.start ≤ x.finish ∧ x.finish ≤ x.nextDeparture ∧ (x.active = 1 ↔ x.start ≤ x.period ∧ x.period < x.finish)

def pass : Input :=
  { arrival := 1, start := 2, finish := 4, nextDeparture := 5, period := 4, active := 0 }

def fail : Input :=
  { arrival := 1, start := 2, finish := 4, nextDeparture := 5, period := 4, active := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
