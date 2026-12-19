import Contract
open Contract Pilot

def Reference.model (p : Parameter) : Form p where
  accepts := fun _ => True
  objective := fun d x => sum p.order (fun b => sum p.path (fun r => (d.income b - d.cost b r) * x.flow b r)) - sum p.order (fun b => d.penalty b * x.shortage b)
  balance := fun d x => ∀ b, sum p.path (x.flow b) + x.shortage b = d.demand b
  capacityRule := fun d x => ∀ l, sum p.order (fun b => sum p.path (fun r => if d.uses l r = true then x.flow b r else 0)) ≤ d.capacity l
  flowDomain := fun _ x => ∀ b r, Pilot.natValue (x.flow b r)
  shortDomain := fun _ x => ∀ b, Pilot.natValue (x.shortage b)
  extra := fun _ _ => True
  sense := .max
