import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
def p : Parameter := ⟨0,fun _ => 1,1,1⟩
def d : Input p where
  shortStart := fun _ => 0
  shortEnd := fun _ => 1
  depot := fun _ _ => true
  run := fun _ _ => 0
  stop := fun _ _ => 0
  lowStart := fun _ _ => 0
  highStart := fun _ _ => 1
  minHeadway := 1
  maxHeadway := 2
  minTurn := 1
  maxTurn := 2
  fleet := 2
  capacity := 1
  probability := fun _ => 1
  beginPeriod := fun _ => 0
  endPeriod := fun _ => 1
  rate := fun _ _ _ _ _ => 0
  sensitivity := 1
  transferScale := 1
  highLoad := 1
  lowLoad := 0
  underuse := 0
  weight := fun _ => 1
  scale := fun _ => 1
theorem certificate : (model p).accepts d ∧ ¬ (0 < d.run 0 0) := by
  constructor
  · norm_num [model,d,p,Fin.sum_univ_succ]; decide
  · norm_num [d]
#print axioms certificate
end
end Supplemental
