import SelectedModel

namespace WholeReference
abbrev Parameter := CompleteReliefEpigraph.Parameter
abbrev Input (p : Parameter) := CompleteReliefEpigraph.Input p
abbrev Plan (p : Parameter) := CompleteReliefEpigraph.Plan p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := CompleteReliefEpigraph.model p
end WholeReference
