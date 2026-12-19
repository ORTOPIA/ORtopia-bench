import SelectedModel

namespace WholeReference
abbrev Parameter := AgreedTourCount.Parameter
abbrev Input (p : Parameter) := AgreedTourCount.Input p
abbrev Plan (p : Parameter) := AgreedTourCount.Plan p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := AgreedTourCount.model p
end WholeReference
