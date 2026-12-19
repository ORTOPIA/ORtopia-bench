import SelectedModel

namespace WholeReference
abbrev Parameter := WaitAndRouting.Parameter
abbrev Input (p : Parameter) := WaitAndRouting.Input p
abbrev Plan (p : Parameter) := WaitAndRouting.Plan p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := WaitAndRouting.model p
end WholeReference
