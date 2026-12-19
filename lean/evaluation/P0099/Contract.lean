import Pilot

namespace Contract
open ModelJudge Pilot

structure Parameter where
  num : Pilot.Numbers
  n : Nat
  f : Nat
  k : Nat
  subLeZero : ∀ a b : num.R, a - b ≤ 0 ↔ a ≤ b
  zeroLeSub : ∀ a b : num.R, 0 ≤ a - b ↔ b ≤ a

structure Data (p : Parameter) where
  weight : Fin p.n → p.num.R
  positive : Fin p.n → Bool
  present : Fin p.n → Fin p.f → p.num.R
  limit : p.num.R

structure Decision (p : Parameter) where
  chosen : Fin p.k → Fin p.f → p.num.R
  label : Fin p.n → p.num.R
  hits : Fin p.n → Fin p.k → p.num.R

abbrev Plan (p : Parameter) := (Fin p.k → Fin p.f → p.num.R) × (Fin p.n → p.num.R)

structure Form (p : Parameter) where
  accepts : Data p → Prop
  positiveRule : Data p → Decision p → Prop
  negativeRule : Data p → Decision p → Prop
  positiveLabel : Data p → Decision p → Prop
  negativeLabel : Data p → Decision p → Prop
  cardinality : Data p → Decision p → Prop
  strengthening : Data p → Decision p → Prop
  labelDomain : Data p → Decision p → Prop
  acceptDomain : Data p → Decision p → Prop
  ruleDomain : Data p → Decision p → Prop
  extra : Data p → Decision p → Prop
  objective : Data p → Decision p → p.num.R
  sense : Sense

def asModel (p : Parameter) (m : Form p) : Model (Data p) (Plan p) p.num.R where
  Raw := fun _ => Decision p
  accepts := m.accepts
  feasible := fun d x => m.positiveRule d x ∧ m.negativeRule d x ∧ m.positiveLabel d x ∧ m.negativeLabel d x ∧ m.cardinality d x ∧ m.strengthening d x ∧ m.labelDomain d x ∧ m.acceptDomain d x ∧ m.ruleDomain d x ∧ m.extra d x
  observe := fun _ x => (x.chosen, x.label)
  value := m.objective
  sense := m.sense

end Contract
