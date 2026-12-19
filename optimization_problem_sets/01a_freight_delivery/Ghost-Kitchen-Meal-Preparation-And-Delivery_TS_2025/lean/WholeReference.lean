import SelectedModel

namespace WholeReference
abbrev Parameter := TwoWaveKitchen.Parameter
abbrev Input (p : Parameter) := TwoWaveKitchen.Input p
abbrev Plan (p : Parameter) := TwoWaveKitchen.Plan p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := TwoWaveKitchen.model p
end WholeReference
