import SelectedModel

namespace WholeReference
/- Affine upper endpoint and uniform demand; quantity is uncapped, so a subsidy above cost has no attained retailer optimum. -/
abbrev Parameter := Unit
abbrev Input (_ : Parameter) := SubsidyEconomicResponse.Input
abbrev Plan (_ : Parameter) := SubsidyEconomicResponse.Plan
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  SubsidyEconomicResponse.model .uniformDescription
end WholeReference
