import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  n : Nat
  b : Nat
  s : Nat

structure Data (p : Parameter) where
  size : Fin p.n → Fin p.s → p.num.R
  capacity : Fin p.b → p.num.R
  opening : Fin p.b → p.num.R
  assignmentFee : Fin p.n → Fin p.b → p.num.R
  prob : Fin p.s → p.num.R
  bigM : Fin p.b → Fin p.s → p.num.R
  epsilon : p.num.R
  validM : Prop

structure Decision (p : Parameter) where
  opened : Fin p.b → p.num.R
  assigned : Fin p.n → Fin p.b → p.num.R
  marked : Fin p.b → Fin p.s → p.num.R

abbrev Plan (p : Parameter) := (Fin p.b → p.num.R) × (Fin p.n → Fin p.b → p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  activation : Data p → Decision p → Prop
  assignment : Data p → Decision p → Prop
  capacityRule : Data p → Decision p → Prop
  risk : Data p → Decision p → Prop
  integrality : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.activation d x ∧ m.assignment d x ∧ m.capacityRule d x ∧ m.risk d x ∧ m.integrality d x ∧ m.extra d x
  observe := fun _ x => (x.opened, x.assigned)
  value := m.objective
  sense := m.sense

end Contract
