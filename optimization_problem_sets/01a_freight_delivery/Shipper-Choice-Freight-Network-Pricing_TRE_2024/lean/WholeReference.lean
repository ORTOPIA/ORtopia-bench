import SelectedModel

namespace WholeReference
/- Final deterministic MILP only; zero-inclusive counts, per-service/type digits and alternative-indexed binaries. -/
abbrev Parameter := SelectedFreight.Parameter
abbrev Input (p : Parameter) := SelectedFreight.Input p
abbrev Plan (p : Parameter) := SelectedFreight.Plan p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  SelectedFreight.model p
end WholeReference
