import Contract
open Contract Pilot

def Reference.model (p : Parameter) : Form p where
  accepts := fun d => (∀ f r, binary (d.flightHit f r)) ∧ (∀ m r, binary (d.maintHit m r)) ∧ (∀ t r, binary (d.restHit t r))
  objective := fun d x => sum p.flight (fun f => d.cancelFee f * x.cancel f) + sum p.plane (fun c => sum p.path (fun r => d.pathFee c r * x.assign c r))
  flightRule := fun d x => ∀ f, sum p.plane (fun c => sum p.path (fun r => d.flightHit f r * x.assign c r)) + x.cancel f = 1
  maintenanceRule := fun d x => ∀ m, sum p.plane (fun c => sum p.path (fun r => d.maintHit m r * x.assign c r)) ≤ 1
  groundRule := fun d x => ∀ c t, d.needs c t = true → sum p.path (fun r => d.restHit t r * x.assign c r) = 1
  onePath := fun _ x => ∀ c, sum p.path (x.assign c) ≤ 1
  resources := fun d x => ∀ s, sum p.plane (fun c => sum p.path (fun r => d.usage s r * x.assign c r)) ≤ d.capacity s
  assignDomain := fun _ x => ∀ c r, binary (x.assign c r)
  cancelDomain := fun _ x => ∀ f, binary (x.cancel f)
  extra := fun _ _ => True
  sense := .min
