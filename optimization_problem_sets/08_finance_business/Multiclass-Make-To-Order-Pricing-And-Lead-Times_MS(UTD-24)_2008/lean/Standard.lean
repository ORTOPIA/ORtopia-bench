import Contract

namespace Standard

-- Source: L28
-- Scope: Upper workload bound for two products. The workload weights and buffers are positive integral values in consistent units. The scalar is the boundary used for reflection; the stochastic path is outside this row.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.weightA ∧ 0 < x.weightB ∧ 0 < x.bufferA ∧ 0 < x.bufferB ∧ 0 ≤ x.boundary

def row (x : Input) : Prop :=
  x.boundary = x.weightA * x.bufferA + x.weightB * x.bufferB

def pass : Input := { weightA := 2, weightB := 3, bufferA := 4, bufferB := 5, boundary := 23 }
def fail : Input := { weightA := 2, weightB := 3, bufferA := 4, bufferB := 5, boundary := 22 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
