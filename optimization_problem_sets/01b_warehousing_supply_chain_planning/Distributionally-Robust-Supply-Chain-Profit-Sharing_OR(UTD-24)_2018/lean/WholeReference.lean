import SelectedModel

namespace WholeReference
abbrev Parameter := Unit
abbrev Input (_ : Parameter) := ProfitSharing.Input
abbrev Plan (_ : Parameter) := ProfitSharing.Result
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := ProfitSharing.model
end WholeReference
