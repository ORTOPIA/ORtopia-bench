import SelectedModel

namespace WholeReference
abbrev Parameter := PhysicalFreight.Parameter
abbrev Input (p : Parameter) := PhysicalFreight.Input p
abbrev Plan (p : Parameter) := PhysicalFreight.Decision p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := PhysicalFreight.model p
end WholeReference
