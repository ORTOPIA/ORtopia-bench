import Contract

open Contract Pilot

def Reference.model (p : Parameter) : Form p where
  accepts := fun d => (∀ s, 0 ≤ d.prob s) ∧ sum p.s d.prob = 1 ∧ 0 ≤ d.epsilon ∧ d.epsilon < 1 ∧ (∀ s, ∃ j, d.demand j s = true)
  coverage := fun d x => ∀ j, x.covered j ≤ sum p.n (fun i => d.contribution j i * x.chosen i)
  recognition := fun d x => ∀ j s, d.demand j s = true → x.met s ≤ x.covered j
  probability := fun d x => 1 - d.epsilon ≤ sum p.s (fun s => d.prob s * x.met s)
  integrality := fun _ x => (∀ i, binary (x.chosen i)) ∧ (∀ j, binary (x.covered j)) ∧ (∀ s, binary (x.met s))
  extra := fun _ _ => True
  objective := fun d x => sum p.n (fun i => d.cost i * x.chosen i)
  sense := .min
