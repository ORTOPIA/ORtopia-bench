import Contract

namespace Standard

-- Source: L23
-- Scope: Net flow at the destination i for a fixed hub-to-station commodity in (s,i). Incoming and outgoing are counts of selected arcs; the destination RHS is minus the binary activation.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.outgoing ∧
  0 ≤ x.incoming ∧
  (x.enabled = 0 ∨ x.enabled = 1)

def row (x : Input) : Prop :=
  x.outgoing - x.incoming = -x.enabled

def pass : Input := { outgoing := 0, incoming := 1, enabled := 1 }
def fail : Input := { outgoing := 1, incoming := 0, enabled := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
