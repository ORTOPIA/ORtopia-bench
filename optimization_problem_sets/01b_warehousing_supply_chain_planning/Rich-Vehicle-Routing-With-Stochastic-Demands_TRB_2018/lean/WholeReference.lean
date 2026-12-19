import SelectedModel
namespace WholeReference
abbrev Parameter := WasteTwoDay.Parameter
abbrev Input := WasteTwoDay.Input
abbrev Plan := WasteTwoDay.Plan
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := WasteTwoDay.model p
end WholeReference
