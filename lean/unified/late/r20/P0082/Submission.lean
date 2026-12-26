import WholeReference
open WholeReference MeasureTheory
open scoped BigOperators
noncomputable section
variable {p : Parameter}
def candidateCost (d : Input p) (x : Plan p) (ω : Path p) : ℝ :=
  ∑ t, ∑ i, d.cost t (past t ω) i * x.action t (past t ω) i
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => IsProbabilityMeasure d.law ∧ d.law d.support = 1 ∧ p.info 0 = 1 ∧
    (∀ t, p.integers t ≤ p.decision t) ∧ (∀ ω ∈ d.support, ∀ i, ω 0 i = 1) ∧
    WholeReference.measurableData d ∧
    (∀ t, (∀ᵐ ω ∂d.law, IsCompact (localSet d t ω)) ∧ Integrable (fun ω => Metric.diam (localSet d t ω)) d.law) ∧
    ∀ ω ∈ d.support, ∀ t (y : (s : T p) → D p s),
      (∀ u, u < t → stage d ω y u (y u)) → ∃ v, stage d ω y t v
  feasible := fun d x =>
    (∀ t, (∀ ω ∈ d.support, ∀ ω' ∈ d.support, past t ω = past t ω' →
      x.action t (past t ω) = x.action t (past t ω')) ∧
      ∀ i, Measurable (fun ω : Path p => x.action t (past t ω) i)) ∧
    (∀ᵐ ω ∂d.law, ∀ t,
      (∀ i : Fin (p.decision t), i.val < p.integers t → ∃ z : Int, x.action t (past t ω) i = (z : ℝ)) ∧
      (∀ r, d.minimum t (past t ω) r ≤ ∑ i, d.resourceMatrix t (past t ω) r i * x.action t (past t ω) i) ∧
      ∀ r, (∑ i, d.stateMatrix t (past t ω) r i * x.action t (past t ω) i) +
        (∑ s : T p, if s.val+1 = t.val then (∑ i, d.previousMatrix t s (past t ω) r i * x.action s (past s ω) i) else 0) =
        d.rhs t (past t ω) r) ∧ SignedIntegral.defined d.law (candidateCost d x)
  observe := fun _ x => ⟨fun t ω => x.action t (past t ω)⟩
  value := fun d x => SignedIntegral.integral d.law (candidateCost d x)
  sense := .min
end
