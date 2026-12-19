import SelectedModel

namespace WholeReference
abbrev Parameter := Nat
abbrev Input (_ : Parameter) := BoundedPricing.Input
abbrev Plan (_ : Parameter) := ℝ → ℝ
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := BoundedPricing.model p
end WholeReference
