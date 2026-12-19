import SelectedModel

namespace WholeReference
abbrev Parameter := LearningQueues.Parameter
abbrev Input (p : Parameter) := LearningQueues.Input p
abbrev Plan (p : Parameter) := LearningQueues.Flow p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := LearningQueues.model p
end WholeReference
