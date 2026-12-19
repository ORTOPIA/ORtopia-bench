--@bind weight ?input scenario,item size
--@bind capacity ?input bin size
--@bind fixedFee ?input bin cost
--@bind price ?input bin,item cost
--@bind prob ?input scenario probability
--@bind bigM ?input bin,scenario size
--@bind epsilon ?input - probability
--@bind validM ?input - truth
--@bind on ?output bin indicator
--@bind load ?output bin,item indicator
--@bind z ?aux bin,scenario indicator
import SubmissionContract

open SubmissionContract Pilot

def Submission.model (p : Parameter) : Form p where
  sense := .min
  objective := fun d x => sum p.b (fun j1 => d.fixedFee j1 * x.on j1) + sum p.n (fun i1 => sum p.b (fun j1 => d.price j1 i1 * x.load j1 i1))
  extra := fun _ _ => True
  integrality := fun _ x => (∀ j1, binary (x.on j1)) ∧ (∀ i1 j1, binary (x.load j1 i1)) ∧ (∀ j1 s, binary (x.z j1 s))
  risk := fun d x => ∀ j1, 1 - d.epsilon ≤ sum p.s (fun s => d.prob s * x.z j1 s)
  capacityRule := fun d x => ∀ j1 s, sum p.n (fun i1 => d.weight s i1 * x.load j1 i1) + (d.bigM j1 s - d.capacity j1) * x.z j1 s ≤ d.bigM j1 s
  assignment := fun _ x => ∀ i1, sum p.b (fun j1 => x.load j1 i1) = 1
  activation := fun _ x => ∀ i1 j1, x.on j1 ≥ x.load j1 i1
  accepts := fun d => d.validM ∧ (∀ i1 s, 0 ≤ d.weight s i1) ∧ (∀ j1, 0 ≤ d.capacity j1) ∧ (∀ s, 0 ≤ d.prob s) ∧ sum p.s d.prob = 1 ∧ 0 ≤ d.epsilon ∧ d.epsilon ≤ 1
