import Contract

namespace Standard

-- Source: L33
-- Scope: Drone-service incidence (4) for one eligible customer and vehicle. Incoming and outgoing count all selected drone-only arcs at this node.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.served = 0 ∨ x.served = 1) ∧
  0 ≤ x.incoming ∧
  0 ≤ x.outgoing

def row (x : Input) : Prop :=
  2 * x.served ≤ x.incoming + x.outgoing

def pass : Input := { served := 1, incoming := 1, outgoing := 1 }
def fail : Input := { served := 1, incoming := 1, outgoing := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
