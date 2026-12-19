import Contract

open Contract Pilot

def Candidate.model (p : Parameter) : Form p where
  sense := .min
  objective := fun d x => sum p.n (fun i1 => d.cost i1 * x.chosen i1)
  extra := fun _ _ => True
  integrality := fun _ x => (∀ i1, binary (x.chosen i1)) ∧ (∀ j1, binary (x.covered j1)) ∧ (∀ s, binary (x.met s))
  probability := fun d x => sum p.s (fun s => d.prob s * x.met s) ≥ 1 - d.epsilon
  recognition := fun d x => ∀ j1 s, d.demand j1 s = true → x.met s ≤ x.covered j1
  coverage := fun d x => ∀ j1, x.covered j1 ≤ sum p.n (fun i1 => d.contribution j1 i1 * x.chosen i1)
  accepts := fun d => (∀ s, 0 ≤ d.prob s) ∧ sum p.s d.prob = 1 ∧ 0 ≤ d.epsilon ∧ d.epsilon < 1 ∧ (∀ s, ∃ j1, d.demand j1 s = true)
