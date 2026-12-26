import Diffusion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
abbrev GParam := Diffusion.Parameter
abbrev GInput := Diffusion.Input
abbrev GPlan := Diffusion.Plan
abbrev GValue (p : GParam) := Diffusion.Value p
end
