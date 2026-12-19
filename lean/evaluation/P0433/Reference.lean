import Contract
open Contract Pilot

-- The supplied, finite route family is the universe of this model.
def Reference.model (p : Parameter) : Form p where
  accepts := fun d => ∀ i r, binary (d.incidence i r)
  service := fun d x => ∀ i, sum p.b (fun r => d.incidence i r * x.selected r) = 1
  integrality := fun _ x => ∀ r, binary (x.selected r)
  extra := fun _ _ => True
  objective := fun d x => sum p.b (fun r => d.cost r * x.selected r)
  sense := .min
