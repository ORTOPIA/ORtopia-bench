import SelectedModel

namespace WholeReference
abbrev Parameter := Unit
abbrev Input (_ : Parameter) := UniformStock.Input
abbrev Plan (_ : Parameter) := UniformStock.Plan
abbrev Value (_ : Parameter) := ℝ × ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := UniformStock.model
end WholeReference
