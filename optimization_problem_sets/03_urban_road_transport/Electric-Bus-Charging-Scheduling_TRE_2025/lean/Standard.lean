import Contract

-- P0348
-- Source: L44
-- Scope: Battery propagation (9a) on a trip-to-trip arc, integer energy. Upon selection, successor charge is at most predecessor charge net of the trip and deadhead consumption.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.selected ≤ 1

def row (x : Input) : Prop :=
  x.selected = 1 → x.successor + x.tripUse + x.deadhead ≤ x.predecessor

def pass : Input :=
  { selected := 1, successor := 4, predecessor := 8, tripUse := 3, deadhead := 1 }

def fail : Input :=
  { selected := 1, successor := 5, predecessor := 8, tripUse := 3, deadhead := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
