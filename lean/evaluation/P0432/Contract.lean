import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  n : Nat
  b : Nat
  s : Nat

structure Data (p : Parameter) where
  contribution : Fin p.b → Fin p.n → p.num.R
  cost : Fin p.n → p.num.R
  demand : Fin p.b → Fin p.s → Bool
  prob : Fin p.s → p.num.R
  epsilon : p.num.R

structure Decision (p : Parameter) where
  chosen : Fin p.n → p.num.R
  covered : Fin p.b → p.num.R
  met : Fin p.s → p.num.R

abbrev Plan (p : Parameter) := Fin p.n → p.num.R

structure Form (p : Parameter) where
  accepts : Data p → Prop
  coverage : Data p → Decision p → Prop
  recognition : Data p → Decision p → Prop
  probability : Data p → Decision p → Prop
  integrality : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.coverage d x ∧ m.recognition d x ∧ m.probability d x ∧ m.integrality d x ∧ m.extra d x
  observe := fun _ x => x.chosen
  value := m.objective
  sense := m.sense

end Contract
