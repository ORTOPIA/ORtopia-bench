--@bind eff ?input measure,component contribution
--@bind cost ?input measure cost
--@bind request ?input scenario,component truth
--@bind prob ?input scenario probability
--@bind epsilon ?input - probability
--@bind selectFlag ?output measure indicator
--@bind coveredFlag ?aux component indicator
--@bind scenarioFlag ?aux scenario indicator
import SubmissionContract

open SubmissionContract Pilot

def Submission.model (p : Parameter) : Form p where
  sense := .min
  objective := fun d x => sum p.n (fun i1 => d.cost i1 * x.selectFlag i1)
  extra := fun _ _ => True
  integrality := fun _ x => (∀ i1, binary (x.selectFlag i1)) ∧ (∀ j1, binary (x.coveredFlag j1)) ∧ (∀ s, binary (x.scenarioFlag s))
  probability := fun d x => sum p.s (fun s => d.prob s * x.scenarioFlag s) ≥ 1 - d.epsilon
  recognition := fun d x => ∀ j1 s, d.request s j1 = true → x.scenarioFlag s ≤ x.coveredFlag j1
  coverage := fun d x => ∀ j1, x.coveredFlag j1 ≤ sum p.n (fun i1 => d.eff i1 j1 * x.selectFlag i1)
  accepts := fun d => (∀ s, 0 ≤ d.prob s) ∧ sum p.s d.prob = 1 ∧ 0 ≤ d.epsilon ∧ d.epsilon < 1 ∧ (∀ s, ∃ j1, d.request s j1 = true)
