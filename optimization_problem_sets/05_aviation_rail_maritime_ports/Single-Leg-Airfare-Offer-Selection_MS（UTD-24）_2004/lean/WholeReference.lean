import BoundaryVariants
import Mathlib.Data.Real.Basic

namespace WholeReference
abbrev Parameter := BoundaryVariants.Parameter
abbrev Input := BoundaryVariants.Input
abbrev Plan := BoundaryVariants.Plan
abbrev Value (_ : Parameter) := ℝ

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  { BoundaryVariants.model 0 p with
    accepts := fun d => 0 < p.products ∧ BoundaryVariants.accepts d }
end WholeReference
