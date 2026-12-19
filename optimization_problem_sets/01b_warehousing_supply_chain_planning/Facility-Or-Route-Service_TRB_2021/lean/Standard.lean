import Contract

-- P0414
-- Source: L30
-- Scope: Facility capacity (3) with one directly served customer and one selected route. Integral demands and binary activation, customer and route decisions.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.direct ≤ 1 ∧ x.routeUsed ≤ 1 ∧ x.opened ≤ 1

def row (x : Input) : Prop :=
  x.customerDemand * x.direct + x.routeDemand * x.routeUsed ≤ x.capacity * x.opened

def pass : Input :=
  { customerDemand := 3, routeDemand := 4, direct := 1, routeUsed := 1, capacity := 7, opened := 1 }

def fail : Input :=
  { customerDemand := 3, routeDemand := 4, direct := 1, routeUsed := 1, capacity := 6, opened := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
