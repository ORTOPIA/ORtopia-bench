import Proof
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WholeReference
namespace Audit151
abbrev p : GParam := ⟨1,fun _ => 1,fun _ => 2,2,1,1,1,0,1⟩
def d : GInput p := ⟨fun _ => 1,fun _ _ _ => 1,fun _ _ => ∅,
  fun _ => 0,fun _ => 0,fun _ => 1,1,5,10,1,0,0,0,0,5,
  fun _ u => u,fun _ u => u,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,
  fun _ _ _ => 1⟩
def x : GPlan p := ⟨fun _ => 0,fun _ e => 2 + e.val,fun _ => 0⟩
-- One OD record, one train, one period whose start b₁ is given independently in the manuscript.
def rawBacklog (b₁ : ℝ) : ℝ :=
  d.rate 0 1 0 * min d.periodLength (max 0 (timestamp d x 0 + d.dwell - b₁)) - x.boarded 0
theorem result : (WholeReference.model p).accepts d ∧
    (submitted p).value d x = 2 ∧ (WholeReference.model p).value d x = 2 ∧
    rawBacklog 1 = 1 ∧ rawBacklog 0 = 2 := by
  have hr : (submitted p).value d x = (WholeReference.model p).value d x := rfl
  rw [hr]
  have legalD : legal d := by
    refine ⟨by norm_num [d],by norm_num [d],fun _ => by norm_num [d],fun _ => ?_,?_⟩
    · change (0 : Fin 2) < 1
      decide
    · intro a b _ _
      exact Subsingleton.elim _ _
  have w : (WholeReference.model p).value d x = 2 := by
    change (∑ h : Fin 1, (waiting d x h - x.boarded h)) = 2
    rw [Fin.sum_univ_one]
    unfold waiting
    have z : timestamp d x 0 = 2 := by
      change ((2 : Nat) : ℝ) = 2
      norm_num
    rw [z]
    norm_num [d,x,p,Record,Fin.sum_univ_one,max_def,min_def]
  refine ⟨legalD,w,w,?_,?_⟩
  · change 1 * min (5:ℝ) (max 0 (((2:Nat):ℝ) + 0 - 1)) - 0 = 1
    norm_num [max_def,min_def]
  · change 1 * min (5:ℝ) (max 0 (((2:Nat):ℝ) + 0 - 0)) - 0 = 2
    norm_num [max_def,min_def]
end Audit151
end
#check Audit151.result
#print axioms Audit151.result
