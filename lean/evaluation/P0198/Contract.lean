import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  vertex : Nat
  club : Nat

structure Data (p : Parameter) where
  member : Fin p.vertex → Fin p.club → Bool

structure Decision (p : Parameter) where
  take : Fin p.club → p.num.R

abbrev Plan (p : Parameter) := (Fin p.club → p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  cover : Data p → Decision p → Prop
  takeDomain : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.cover d x ∧ m.takeDomain d x ∧ m.extra d x
  observe := fun _ x => (x.take)
  value := m.objective
  sense := m.sense

end Contract
