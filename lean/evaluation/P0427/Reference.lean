import Contract
open Contract Pilot

def Reference.model (p : Parameter) : Form p where
  accepts := fun d => (∃ _ : Fin p.coordinate, True) ∧ (∀ g, ∃ i, d.member g i = true)
  objective := fun _ x => x.loss
  distortion := fun d x => x.loss = sum p.batch (fun g => sum p.sample (fun i => if d.member g i = true then sum p.representative (fun r => x.weight g i r * sum p.coordinate (fun k => (x.center r k - d.dataValue i k) * (x.center r k - d.dataValue i k))) else 0))
  normalize := fun d x => ∀ g i, d.member g i = true → sum p.representative (x.weight g i) = 1
  mean := fun d x => ∀ g r, x.chance g r * sum p.sample (fun i => if d.member g i = true then 1 else 0) = sum p.sample (fun i => if d.member g i = true then x.weight g i r else 0)
  centerDomain := fun _ x => ∀ r k, 0 ≤ x.center r k
  chanceDomain := fun _ x => ∀ g r, 0 ≤ x.chance g r
  weightDomain := fun d x => ∀ g i r, d.member g i = true → 0 ≤ x.weight g i r
  extra := fun _ _ => True
  sense := .min
