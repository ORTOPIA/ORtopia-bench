import SelectedModel

namespace WholeReference
abbrev Parameter := BrownianQueue.Parameter
abbrev Input (p : Parameter) := BrownianQueue.Input p
abbrev Plan (p : Parameter) := BrownianQueue.Process p
abbrev Value (_ : Parameter) := ENNReal
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := BrownianQueue.model p
end WholeReference
