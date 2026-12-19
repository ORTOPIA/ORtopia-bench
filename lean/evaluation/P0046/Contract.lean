import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  flight : Nat
  plane : Nat
  path : Nat
  maintenance : Nat
  requirement : Nat
  resource : Nat

structure Data (p : Parameter) where
  cancelFee : Fin p.flight → p.num.R
  pathFee : Fin p.plane → Fin p.path → p.num.R
  flightHit : Fin p.flight → Fin p.path → p.num.R
  maintHit : Fin p.maintenance → Fin p.path → p.num.R
  restHit : Fin p.requirement → Fin p.path → p.num.R
  needs : Fin p.plane → Fin p.requirement → Bool
  usage : Fin p.resource → Fin p.path → p.num.R
  capacity : Fin p.resource → p.num.R

structure Decision (p : Parameter) where
  assign : Fin p.plane → Fin p.path → p.num.R
  cancel : Fin p.flight → p.num.R

abbrev Plan (p : Parameter) := (Fin p.plane → Fin p.path → p.num.R) × (Fin p.flight → p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  flightRule : Data p → Decision p → Prop
  maintenanceRule : Data p → Decision p → Prop
  groundRule : Data p → Decision p → Prop
  onePath : Data p → Decision p → Prop
  resources : Data p → Decision p → Prop
  assignDomain : Data p → Decision p → Prop
  cancelDomain : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.flightRule d x ∧ m.maintenanceRule d x ∧ m.groundRule d x ∧ m.onePath d x ∧ m.resources d x ∧ m.assignDomain d x ∧ m.cancelDomain d x ∧ m.extra d x
  observe := fun _ x => (x.assign, x.cancel)
  value := m.objective
  sense := m.sense

end Contract
