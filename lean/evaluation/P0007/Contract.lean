import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  cargo : Nat
  path : Nat
  arc : Nat

structure Data (p : Parameter) where
  demand : Fin p.cargo → p.num.R
  price : Fin p.arc → p.num.R
  fixed : Fin p.arc → p.num.R
  capacity : Fin p.arc → p.num.R
  allowed : Fin p.cargo → Fin p.path → Bool
  uses : Fin p.path → Fin p.arc → Bool

structure Decision (p : Parameter) where
  take : Fin p.cargo → Fin p.path → p.num.R
  opened : Fin p.arc → p.num.R

abbrev Plan (p : Parameter) := (Fin p.cargo → Fin p.path → p.num.R) × (Fin p.arc → p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  choose : Data p → Decision p → Prop
  cap : Data p → Decision p → Prop
  arcDomain : Data p → Decision p → Prop
  link : Data p → Decision p → Prop
  pathDomain : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.choose d x ∧ m.cap d x ∧ m.arcDomain d x ∧ m.link d x ∧ m.pathDomain d x ∧ m.extra d x
  observe := fun d x => ((fun k r => if d.allowed k r then x.take k r else 0), x.opened)
  value := m.objective
  sense := m.sense

end Contract
