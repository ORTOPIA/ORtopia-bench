import Contract

namespace Standard

-- Source: L25
-- Scope: Constraint (21) at a depot shared across two consecutive modeled days for one vehicle. The integral totals count selected incoming arcs on the first day and outgoing arcs on the following day. This avoids any assumption about the post-horizon depot.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.arriving ∧ 0 ≤ x.leaving

def row (x : Input) : Prop :=
  x.arriving = x.leaving

def pass : Input := { arriving := 1, leaving := 1 }
def fail : Input := { arriving := 1, leaving := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
