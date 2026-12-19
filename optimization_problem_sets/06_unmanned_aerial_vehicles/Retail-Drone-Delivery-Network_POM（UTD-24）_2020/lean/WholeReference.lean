import ModelJudge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt

namespace WholeReference
open scoped BigOperators
noncomputable section
abbrev Parameter := Nat
structure Data where
  demandScale : ℝ
  margin : ℝ
  speedCost : ℝ
  networkCost : ℝ
abbrev Input (_ : Parameter) := Data
structure Decision where
  centers : ℝ
  speed : ℝ
  arc : ℝ
abbrev Plan (_ : Parameter) := Decision
abbrev Value (_ : Parameter) := ℝ

def profit (m : Parameter) (d : Data) (x : Decision) : ℝ :=
  let invRootSum := ∑ i : Fin m, 1 / Real.sqrt ((i.val : ℝ) + 1)
  let rootSum := ∑ i : Fin m, Real.sqrt ((i.val : ℝ) + 1)
  2*x.centers*d.demandScale*d.margin*invRootSum*Real.sqrt (x.arc*x.speed / m) -
    2*x.centers*d.demandScale*d.speedCost*Real.sqrt (x.speed^5*x.arc^3/(m:ℝ)^3) *
    (2*rootSum-invRootSum) - d.networkCost*x.centers^2

def model (m : Parameter) : ModelJudge.Model Data Decision ℝ where
  Raw := fun _ => Decision
  accepts := fun d => 0 < (m : ℝ) ∧ 0 < d.demandScale ∧ 0 ≤ d.margin ∧
    0 ≤ d.speedCost ∧ 0 ≤ d.networkCost
  feasible := fun _ x => 0 ≤ x.centers ∧ 0 ≤ x.speed ∧ 0 ≤ x.arc ∧ x.centers*x.arc ≤ Real.pi
  observe := fun _ x => x
  value := profit m
  sense := .max
end
end WholeReference
