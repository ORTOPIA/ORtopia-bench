import Contract

open Contract Pilot

def Candidate.model (p : Parameter) : Form p where
  sense := .min
  objective := fun d x => sum p.b (fun j1 => d.opening j1 * x.opened j1) + sum p.n (fun i1 => sum p.b (fun j1 => d.assignmentFee i1 j1 * x.assigned i1 j1))
  extra := fun _ x => ∀ i j, x.assigned i j ≤ x.opened j
  integrality := fun _ x => (∀ j1, binary (x.opened j1)) ∧ (∀ i1 j1, binary (x.assigned i1 j1)) ∧ (∀ j1 s, binary (x.marked j1 s))
  risk := fun d x => ∀ j1, 1 - d.epsilon ≤ sum p.s (fun s => d.prob s * x.marked j1 s)
  capacityRule := fun d x => ∀ j1 s, sum p.n (fun i1 => d.size i1 s * x.assigned i1 j1) + (d.bigM j1 s - d.capacity j1) * x.marked j1 s ≤ d.bigM j1 s
  assignment := fun _ x => ∀ i1, sum p.b (fun j1 => x.assigned i1 j1) = 1
  activation := fun _ x => ∀ i1 j1, x.opened j1 ≥ x.assigned i1 j1
  accepts := fun d => d.validM ∧ (∀ i1 s, 0 ≤ d.size i1 s) ∧ (∀ j1, 0 ≤ d.capacity j1) ∧ (∀ s, 0 ≤ d.prob s) ∧ sum p.s d.prob = 1 ∧ 0 ≤ d.epsilon ∧ d.epsilon ≤ 1
