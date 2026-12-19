import SelectedModel
namespace WholeReference
abbrev Parameter := ChargerRing.Parameter
abbrev Input := ChargerRing.Input
abbrev Plan := ChargerRing.Plan
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := ChargerRing.model p
end WholeReference
