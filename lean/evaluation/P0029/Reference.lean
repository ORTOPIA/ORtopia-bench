import Contract

open Contract Pilot

def Reference.model (p : Parameter) : Form p where
  accepts := fun d => d.validM ∧ (∀ i s, 0 ≤ d.size i s) ∧ (∀ j, 0 ≤ d.capacity j) ∧ (∀ s, 0 ≤ d.prob s) ∧ sum p.s d.prob = 1 ∧ 0 ≤ d.epsilon ∧ d.epsilon ≤ 1
  activation := fun _ x => ∀ i j, x.assigned i j ≤ x.opened j
  assignment := fun _ x => ∀ i, sum p.b (fun j => x.assigned i j) = 1
  capacityRule := fun d x => ∀ j s, sum p.n (fun i => d.size i s * x.assigned i j) + (d.bigM j s - d.capacity j) * x.marked j s ≤ d.bigM j s
  risk := fun d x => ∀ j, 1 - d.epsilon ≤ sum p.s (fun s => d.prob s * x.marked j s)
  integrality := fun _ x => (∀ j, binary (x.opened j)) ∧ (∀ i j, binary (x.assigned i j)) ∧ (∀ j s, binary (x.marked j s))
  extra := fun _ _ => True
  objective := fun d x => sum p.b (fun j => d.opening j * x.opened j) + sum p.n (fun i => sum p.b (fun j => d.assignmentFee i j * x.assigned i j))
  sense := .min
