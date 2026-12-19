import SelectedModel
namespace WholeReference
abbrev Parameter := TransitReplay.Parameter
abbrev Input := TransitReplay.Input
abbrev Plan := TransitReplay.Plan
abbrev Value (_ : Parameter) := Unit
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := TransitReplay.model p
end WholeReference
