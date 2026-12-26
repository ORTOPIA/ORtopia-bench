-- counter
-- 零线路时原式量化为空，充后超过 100 的充电收益使参考可达 −1，提交只能非负。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
open private WholeReference.bit WholeReference.bounded WholeReference.number from WholeReference
namespace Small
abbrev p : GParam := ⟨1,0,1,3⟩
def d : Input p := ⟨3,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 100,
  fun _ => 0,fun _ => 0,1,0,1,1,0,0,1,0,1000⟩
def x : Plan p := ⟨fun _ _ _ => false,fun _ _ => false,fun _ _ => false,
   fun _ i => decide (i.val = 1),fun _ _ => 0,fun _ => 3,fun _ => 1,fun _ => 0,
   fun _ => 0,fun _ => 0,fun _ => 0,0⟩
end Small
open Small
theorem NoRoute32 : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,p,d]
  · dsimp only [model]
    norm_num [p,d,x,K,H,I,B,WholeReference.bit,WholeReference.bounded,WholeReference.number,IsEmpty.forall_iff,Fin.forall_fin_succ,Fin.sum_univ_succ]
    exact Finset.card_pos.mpr ⟨(1 : Fin 3),by simp⟩
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have g := ((same d (by norm_num [gold,model,p,d]) x).mp h).2 0
    norm_num [p,d,x] at g
theorem PositiveSlot32 : (model p).accepts d ∧
    ((model p).feasible d x ∧ (model p).value d x = -1) ∧
    (∀ y, (submitted p).feasible d y → 0 ≤ (submitted p).value d y) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · norm_num [model,p,d]
  · dsimp only [model]
    norm_num [p,d,x,K,H,I,B,WholeReference.bit,WholeReference.bounded,WholeReference.number,IsEmpty.forall_iff,Fin.forall_fin_succ,Fin.sum_univ_succ]
    exact Finset.card_pos.mpr ⟨(1 : Fin 3),by simp⟩
  · dsimp only [model]
    norm_num [x,d,p,K,B,Fin.sum_univ_succ]
  · intro y h
    have g := ((same d (by norm_num [gold,model,p,d]) y).mp h).2 0
    rw [← cost d y]
    dsimp only [gold,model]
    norm_num [d,p,K,B,Fin.sum_univ_succ] at g ⊢
    linarith
end
#print axioms NoRoute32
#check NoRoute32

#print axioms PositiveSlot32
#check PositiveSlot32

