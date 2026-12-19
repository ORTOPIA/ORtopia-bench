import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  batch : Nat
  sample : Nat
  representative : Nat
  coordinate : Nat

structure Data (p : Parameter) where
  member : Fin p.batch → Fin p.sample → Bool
  dataValue : Fin p.sample → Fin p.coordinate → p.num.R

structure Decision (p : Parameter) where
  center : Fin p.representative → Fin p.coordinate → p.num.R
  weight : Fin p.batch → Fin p.sample → Fin p.representative → p.num.R
  chance : Fin p.batch → Fin p.representative → p.num.R
  loss : p.num.R

abbrev Plan (p : Parameter) := (Fin p.representative → Fin p.coordinate → p.num.R) × (Fin p.batch → Fin p.sample → Fin p.representative → p.num.R) × (Fin p.batch → Fin p.representative → p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  distortion : Data p → Decision p → Prop
  normalize : Data p → Decision p → Prop
  mean : Data p → Decision p → Prop
  centerDomain : Data p → Decision p → Prop
  chanceDomain : Data p → Decision p → Prop
  weightDomain : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.distortion d x ∧ m.normalize d x ∧ m.mean d x ∧ m.centerDomain d x ∧ m.chanceDomain d x ∧ m.weightDomain d x ∧ m.extra d x
  observe := fun d x => (x.center, (fun g i r => if d.member g i then x.weight g i r else 0), x.chance)
  value := m.objective
  sense := m.sense

end Contract
