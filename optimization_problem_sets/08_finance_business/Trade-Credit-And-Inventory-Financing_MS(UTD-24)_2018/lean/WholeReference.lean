import SelectedModel

namespace WholeReference
/- Uniform absolutely continuous demand on [0,u], u>0, positive cost; all three financing options compete at each contract. -/
abbrev Parameter := Unit
abbrev Input (_ : Parameter) := TradeCreditEconomicResponse.Input
abbrev Plan (_ : Parameter) := TradeCreditEconomicResponse.Plan
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  TradeCreditEconomicResponse.model .uniformDescription
end WholeReference
