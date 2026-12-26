import WholeReference
open WholeReference MeasureTheory Set
noncomputable section
open Classical
def endpointProduct (d : Law) (a y : ℝ) (f : Option ℝ) : Option ℝ := do
  let price ← d.quantile (1-a)
  let v ← f
  return d.rate * Real.exp (d.rate*y) * a * (price+v)
def candidateIntegral (d : Law) (t : ℝ) (c b : ℝ → ℝ) (next : ℝ → Option ℝ) :=
  evaluate t (fun s => endpointProduct d (b s) (c s) (next s))
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => (ℝ → ℝ) × (ℝ → ℝ)
  accepts := legal
  feasible := fun d x =>
    x.1 d.duration = 0 ∧ Measurable (fun t => if 0 ≤ t then x.2 t else 0) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ x.2 t ∧ x.2 t ≤ 1) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → x.1 t - x.1 s = ∫ v in Icc s t, x.2 v
  observe := fun _ x t => if 0 ≤ t then x.1 t else 0
  value := fun d x => candidateIntegral d d.duration x.1 x.2 (best d p)
  sense := .max
end
