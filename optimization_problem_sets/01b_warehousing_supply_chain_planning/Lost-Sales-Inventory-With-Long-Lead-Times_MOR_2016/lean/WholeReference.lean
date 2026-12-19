import SelectedModel

namespace WholeReference
/- Restricted to the stated example family: single-period lead time and
i.i.d. demand 0 or a positive quantity with equal probabilities. Its day-one
stock and arrival are zero, and divisible orders can be any nonnegative amount. -/
open scoped ENNReal
abbrev Parameter := PipelineInitializationScopes.Parameter
abbrev Input (p : Parameter) := PipelineInitializationScopes.Input p
abbrev Plan (p : Parameter) := PipelineInitializationScopes.Policy p
abbrev Value (_ : Parameter) := ℝ≥0∞
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  let base := PipelineInitializationScopes.model .emptyDayOne .nonnegative p
  { base with accepts := fun d => base.accepts d ∧ p.lead=1 ∧
       ∃ size : ℝ, 0<size ∧ d.demand {0}=1/2 ∧ d.demand {size}=1/2 }
end WholeReference
