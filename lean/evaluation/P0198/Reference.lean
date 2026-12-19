import Contract
open Contract Pilot

def Reference.model (p : Parameter) : Form p where
  accepts := fun _ => True
  objective := fun _ x => sum p.club (fun g => x.take g)
  cover := fun d x => ∀ i, sum p.club (fun g => if d.member i g = true then x.take g else 0) = 1
  takeDomain := fun _ x => ∀ g, binary (x.take g)
  extra := fun _ _ => True
  sense := .min
