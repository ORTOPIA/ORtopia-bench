import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  n : Nat
  s : Nat
  k : Nat

structure Data (p : Parameter) where
  benefit : Fin p.n → p.num.R
  rate : Fin p.n → p.num.R
  observed : Fin p.s → Fin p.n → p.num.R
  total : p.num.R
  price : p.num.R
  active : Fin p.s → Fin p.k → Bool
  tauRisk : Fin p.s → Fin p.k → p.num.R
  tauAlloc : Fin p.s → Fin p.k → Fin p.n → p.num.R
  tauSeven : Fin p.s → Fin p.k → Fin p.n → p.num.R
  tauEight : Fin p.s → Fin p.k → Fin p.n → p.num.R

structure Decision (p : Parameter) where
  allocated : Fin p.n → p.num.R
  allowance : p.num.R
  rho : Fin p.s → p.num.R

abbrev Plan (p : Parameter) := (Fin p.n → p.num.R) × (p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  balance : Data p → Decision p → Prop
  assessment : Data p → Decision p → Prop
  amountDomain : Data p → Decision p → Prop
  riskDomain : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.balance d x ∧ m.assessment d x ∧ m.amountDomain d x ∧ m.riskDomain d x ∧ m.extra d x
  observe := fun _ x => (x.allocated, x.allowance)
  value := m.objective
  sense := m.sense

end Contract
