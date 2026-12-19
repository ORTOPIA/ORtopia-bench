import SelectedModel
namespace WholeReference
abbrev Parameter := PrivateScalarPricing.Parameter
abbrev Input := PrivateScalarPricing.Input
abbrev Plan := PrivateScalarPricing.Plan
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := PrivateScalarPricing.model p
end WholeReference
