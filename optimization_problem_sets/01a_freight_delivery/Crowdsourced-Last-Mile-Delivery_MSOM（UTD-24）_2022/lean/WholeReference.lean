import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  drivers : Nat
  rounds : Nat
  batchSize : Nat
abbrev Driver (p : Parameter) := Fin p.drivers
abbrev Batch (p : Parameter) := Fin (p.drivers * p.rounds)
abbrev Order (p : Parameter) := Fin (p.drivers * p.rounds * p.batchSize)
structure Input (p : Parameter) where
  owner : Batch p → Driver p
  speed : Batch p → ℝ
  arrivalMean : Order p → ℝ
  arrivalSD : Order p → ℝ
  serviceMean : Order p → ℝ
  serviceSD : Order p → ℝ
  opportunityMean : Driver p → ℝ
  opportunitySD : ℝ
  beta : ℝ
  deadline : ℝ
  slack : ℝ
  outsideCost : ℝ
  arrivalRisk : ℝ
  serviceRisk : ℝ
  opportunityRisk : ℝ
structure Decision where
  share : ℝ
  wage : ℝ
abbrev Plan (_ : Parameter) := Decision
abbrev Value (_ : Parameter) := ℝ

private def root (v : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, 0 ≤ s ∧ s*s = v then Classical.choose h else 0
private def total {n : Nat} (indices : Fin n → Prop) (f : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ r : Fin n, if indices r then f r else 0
private def service {p : Parameter} (d : Input p) (s : Order p → Prop) : ℝ :=
  total s d.serviceMean + d.serviceRisk * root (total s fun r => (d.serviceSD r)^2)
private def arrival {p : Parameter} (d : Input p) (s : Order p → Prop) (sign : ℝ) : ℝ :=
  sign * total s d.arrivalMean + d.arrivalRisk * root (total s fun r => (d.arrivalSD r)^2)
private def travel {p : Parameter} (d : Input p) (j : Batch p) : ℝ :=
  d.beta * root ((p.batchSize : ℝ) + 1) / d.speed j
private def inBatch {p : Parameter} (j : Batch p) (r : Order p) : Prop :=
  r.val / p.batchSize = j.val
private def onChain {p : Parameter} (j : Batch p) (i b : Nat) : Prop :=
  ∃ k : Nat, k ≤ i ∧ b + k * p.drivers = j.val
private def utilization {p : Parameter} (d : Input p) : ℝ :=
  ((∑ r, d.serviceMean r) + ∑ j, travel d j) / ((p.drivers : ℝ) * ∑ r, d.arrivalMean r)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision
  accepts := fun d => 0 < p.drivers ∧ 0 < p.rounds ∧ 0 < p.batchSize ∧
    (∀ h : Driver p, ∀ t : Fin p.rounds, ∃! j : Batch p, j.val / p.drivers = t.val ∧ d.owner j = h) ∧
    (∀ j, 0 < d.speed j) ∧ (∀ r, 0 < d.arrivalMean r ∧ 0 ≤ d.arrivalSD r ∧
      0 ≤ d.serviceMean r ∧ 0 ≤ d.serviceSD r) ∧
    (∀ h k : Driver p, h.val ≤ k.val → d.opportunityMean h ≤ d.opportunityMean k) ∧
    0 ≤ d.beta ∧ 0 < d.deadline ∧ 0 < d.slack ∧ d.slack < 1 ∧ 0 ≤ d.outsideCost ∧
    0 ≤ d.arrivalRisk ∧ 0 ≤ d.serviceRisk ∧ 0 ≤ d.opportunityRisk ∧ 0 ≤ d.opportunitySD
  feasible := fun d x =>
    (∀ j : Batch p, arrival d (fun r => inBatch j r ∧ j.val * p.batchSize < r.val) 1 / x.share +
      service d (inBatch j) + travel d j ≤ d.deadline) ∧
    (∀ (j : Batch p) (i : Nat), 1 ≤ i → i ≤ j.val / p.drivers →
      arrival d (fun r => (j.val + 1 - i * p.drivers) * p.batchSize ≤ r.val ∧
        r.val ≤ j.val * p.batchSize) (-1) / x.share +
      service d (fun r => onChain j i (r.val / p.batchSize)) +
      total (fun b : Batch p => onChain j i b.val) (travel d) ≤ d.deadline) ∧
    utilization d * x.share ≤ 1 - d.slack ∧
    utilization d * x.share * x.wage ≥
      ((∑ h, d.opportunityMean h) + d.opportunityRisk * root p.drivers * d.opportunitySD) / p.drivers ∧
    0 < x.share ∧ x.share ≤ 1 ∧ 0 < x.wage
  observe := fun _ x => x
  value := fun d x =>
    let busy := ((∑ j, travel d j) +
      ∑ h : Driver p, service d (fun r => ∃ j, d.owner j = h ∧ inBatch j r)) /
      (p.drivers * p.rounds * p.batchSize : Nat)
    busy * x.share * x.wage + (1 - x.share) * d.outsideCost
  sense := .min
end
end WholeReference
