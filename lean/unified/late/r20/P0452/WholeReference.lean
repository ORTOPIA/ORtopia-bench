import SelectedModel

namespace WholeReference
abbrev Parameter := CompleteCareAction.Parameter
abbrev Input (p : Parameter) := CompleteCareAction.Input p
abbrev Plan (p : Parameter) := CompleteCareAction.Result p
abbrev Value (_ : Parameter) := ℝ × ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := CompleteCareAction.model p
end WholeReference
