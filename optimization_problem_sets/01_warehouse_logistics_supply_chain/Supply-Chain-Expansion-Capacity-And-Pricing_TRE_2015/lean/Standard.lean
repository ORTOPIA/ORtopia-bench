import Contract

-- P0184
-- Source: L62
-- Scope: Interior subperiod warehouse inventory balance for one product. Integral flows aggregate incoming plant and warehouse transfers separately and outgoing flows to customers and warehouses.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.previous + x.plantsIn + x.warehousesIn = x.current + x.customersOut + x.warehousesOut

def pass : Input :=
  { previous := 3, plantsIn := 2, warehousesIn := 1, current := 2, customersOut := 3, warehousesOut := 1 }

def fail : Input :=
  { previous := 3, plantsIn := 2, warehousesIn := 1, current := 3, customersOut := 3, warehousesOut := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
