import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
def p : Parameter := ⟨1,1,1,0⟩
def d : Input p where
  targetG := fun _ => Finset.univ
  targetS := fun _ => Finset.univ
  demand := fun _ => 1
  reach := fun _ => 1
  deliveryRisk := fun _ => 0
  reachRisk := fun _ => 0
  budget := fun _ => 1
  rate := fun _ _ => 1
  mean := fun _ => 2
  width := fun _ => 1
  people := fun _ => 2
  slots := 1
  revenueRisk := 2
  knots := fun _ j => j.val
theorem certificate : (model p).accepts d ∧ ¬ (d.revenueRisk≤1) := by
  constructor
  · refine ⟨by decide,by decide,fun _ => ⟨⟨0,by decide⟩,Finset.mem_univ _⟩,fun _ => ⟨(by decide : 0<2),by norm_num [d],by norm_num [d],fun _ _=>by norm_num [d],?_,by norm_num [d],by norm_num [d,p,Fin.last]⟩⟩
    intro a b h; change (a.val:ℝ)<(b.val:ℝ);exact_mod_cast h
  · norm_num [d]
#print axioms certificate
end
end Supplemental
