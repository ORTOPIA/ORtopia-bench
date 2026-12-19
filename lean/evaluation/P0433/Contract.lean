import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  n : Nat
  b : Nat

structure Data (p : Parameter) where
  incidence : Fin p.n → Fin p.b → p.num.R
  cost : Fin p.b → p.num.R

structure Decision (p : Parameter) where
  selected : Fin p.b → p.num.R

abbrev Plan (p : Parameter) := (Fin p.b → p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  service : Data p → Decision p → Prop
  integrality : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.service d x ∧ m.integrality d x ∧ m.extra d x
  observe := fun _ x => (x.selected)
  value := m.objective
  sense := m.sense

end Contract
