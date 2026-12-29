import SelectedModel

namespace WholeReference
/- Fixed lead times. The projected driver is standard Brownian motion and the workload equation applies the volatility once. -/
open scoped ENNReal
abbrev Parameter := WorkloadDiffusionScopes.Parameter
abbrev Input (p : Parameter) := WorkloadDiffusionScopes.Input p
abbrev Plan (_ : Parameter) := WorkloadDiffusionScopes.Plan
abbrev Value (_ : Parameter) := ℝ≥0∞
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  WorkloadDiffusionScopes.model .standard p
end WholeReference
