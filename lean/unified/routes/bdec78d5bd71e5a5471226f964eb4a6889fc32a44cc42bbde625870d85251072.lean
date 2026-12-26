-- counter
-- 双车同一移动闭塞区段、正车头时距、安全余量和长度。M=2 小于运行时长 4，原式重叠标志下界与时序冲突，提交直接计算重叠，可行。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨1,1,fun _=>0⟩
def d : Input p := ⟨fun _ _=>0,fun _ _=>1,fun _=>false,fun _=>true,fun _=>0,
  fun _=>1,1,1,1,1,0,1,2,fun _ _ _ _=>false⟩
def x : Plan p := ⟨fun _ b=>b.val,fun _ _=>0,fun _ _=>0,fun _ _=>1,fun _ _=>0,
  fun _ _=>0,fun _ _=>0,fun _ _ _=>false,fun _ _=>false⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [p,d,model,Train,Fin.forall_fin_one]
  · dsimp only [model]
    norm_num [p,d,x,ordering,trajectory,Train,Seg,Leg,bit,startSeg,Fin.forall_fin_one,Fin.sum_univ_succ]
  · rintro ⟨y,h,e,v⟩
    have c := h.1.2.1
    norm_num [d] at c
theorem R14separation : (model p).accepts d ∧
    (∃ z, (model p).feasible d z) ∧ ¬(∃ y, (submitted p).feasible d y) := by
  refine ⟨?_,⟨x,?_⟩,?_⟩
  · norm_num [p,d,model,Train,Fin.forall_fin_one]
  · dsimp only [model]
    norm_num [p,d,x,ordering,trajectory,Train,Seg,Leg,bit,startSeg,Fin.forall_fin_one,Fin.sum_univ_succ]
  · rintro ⟨y,h⟩
    have c := h.1.2.1
    norm_num [d] at c

namespace Concrete
abbrev p₁ : GParam := ⟨2,1,fun _=>0⟩
def d₁ : Input p₁ := ⟨fun _ _=>0,fun _ _=>4,fun _=>true,fun _=>true,fun _=>3,
  fun _=>1,1,1,2,1/2,1,1,2,fun i j _ _=>decide (i≠j)⟩
def z₁ : Plan p₁ := ⟨fun k b=>k.val+4*b.val,fun _ _=>0,fun k _=>k.val+1,fun k _=>k.val+3,
  fun _ _=>1,fun _ _=>1,fun _ _=>-1,fun i j _=>decide (i.val<j.val),fun i j=>decide (i.val<j.val)⟩
end Concrete
open Concrete
theorem R14physical : (model p₁).accepts d₁ ∧ Reverse.regular d₁ ∧
    (∃ z, (submitted p₁).feasible d₁ z) ∧ ¬(∃ y, (model p₁).feasible d₁ y) := by
  refine ⟨?_,by norm_num [Reverse.regular,d₁],⟨z₁,?_⟩,?_⟩
  · norm_num [p₁,d₁,model,uses,Train,Leg,Fin.forall_fin_succ]
  · refine ⟨⟨⟨5,?_⟩,?_⟩,?_⟩
    all_goals simp only [p₁,z₁,d₁,Fin.sum_univ_succ]
    all_goals norm_num [Fin.forall_fin_succ,Fin.ext_iff,show (0:Fin 2) < 1 by decide]
  · rintro ⟨y,h⟩
    have br (i j:Train p₁) (ne:i≠j) : (y.enter i 0:ℝ) + 2 ≤ y.enter j 0 := by
      have dur := (h.2.2.1 i 0).2.2.2.2.2.2.2.2.1
      have bound := (h.2.2.2 i j 0 0 (by simp [d₁,ne])).2.1
      change y.enter i 1 = y.enter i 0 + 4 at dur
      change 1-((2:ℝ)+1)*(if y.enter j 0 ≤ y.enter i 1 then 1 else 0) ≤
        (y.enter j 0:ℝ)-y.enter i 1 at bound
      rw [dur,Nat.cast_add] at bound
      split at bound <;> norm_num at bound <;> linarith
    linarith [br 0 1 (by decide),br 1 0 (by decide)]
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation

#print axioms R14physical
#check R14physical
