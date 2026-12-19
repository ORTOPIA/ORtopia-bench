import Contract

namespace Standard

-- Source: L22
-- Scope: Subset capacity cut for one nonempty customer subset, using integer demand and positive capacity. With an integer arc count, count ≥ ceil(demand/capacity) iff demand ≤ count*capacity.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.demand ∧
  0 < x.capacity ∧
  0 ≤ x.departingArcs

def row (x : Input) : Prop :=
  x.demand ≤ x.departingArcs * x.capacity

def pass : Input := { demand := 7, capacity := 3, departingArcs := 3 }
def fail : Input := { demand := 7, capacity := 3, departingArcs := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
