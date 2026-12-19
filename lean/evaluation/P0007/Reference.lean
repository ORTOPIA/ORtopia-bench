import Contract
open Contract Pilot

def Reference.model (p : Parameter) : Form p where
  accepts := fun d => (∀ k, 0 < d.demand k) ∧ (∀ a, 0 ≤ d.price a) ∧ (∀ a, 0 ≤ d.fixed a) ∧ (∀ a, 0 ≤ d.capacity a)
  objective := fun d x => sum p.cargo (fun k => sum p.path (fun r => if d.allowed k r = true then d.demand k * sum p.arc (fun a => if d.uses r a = true then d.price a else 0) * x.take k r else 0)) + sum p.arc (fun a => d.fixed a * x.opened a)
  choose := fun d x => ∀ k, sum p.path (fun r => if d.allowed k r = true then x.take k r else 0) = 1
  cap := fun d x => ∀ a, sum p.cargo (fun k => sum p.path (fun r => if d.allowed k r = true then (if d.uses r a = true then d.demand k * x.take k r else 0) else 0)) ≤ d.capacity a * x.opened a
  arcDomain := fun _ x => ∀ a, binary (x.opened a)
  link := fun d x => ∀ k a, sum p.path (fun r => if d.allowed k r = true then (if d.uses r a = true then x.take k r else 0) else 0) ≤ x.opened a
  pathDomain := fun d x => ∀ k r, d.allowed k r = true → binary (x.take k r)
  extra := fun _ _ => True
  sense := .min
