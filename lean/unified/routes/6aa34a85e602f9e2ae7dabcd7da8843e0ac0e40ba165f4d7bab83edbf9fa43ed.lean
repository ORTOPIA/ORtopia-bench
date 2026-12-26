-- counter
-- 零耗时允许孤立二环，参考无需启动车辆可达 0，提交必须交付而固定费至少 1。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
open private WholeReference.served WholeReference.maxDeadline WholeReference.bit from WholeReference
namespace Small
abbrev p : GParam := ⟨2,1⟩
def rate (b:Bool) : ℝ := if b then 1 else 0
def d : Input p := ⟨fun _=>false,fun _=>1,fun _=>0,fun _=>0,fun _=>0,fun _=>1,fun _=>0,
  fun _=>2,fun _=>0,fun _=>0,fun _ _=>0,fun _=>0,fun _=>0,1,1,1,rate,rate⟩
def x : Plan p := ⟨fun _ _=>false,fun _ _=>true,fun _ _=>false,fun _=>false,fun _=>0,
  fun _ _=>0,fun _=>0,fun _=>2,fun _=>0,fun _=>0,fun _=>0⟩
def a : Pair p := ⟨(0,1), by decide⟩
def b : Pair p := ⟨(1,0), by decide⟩
lemma pairs : (Finset.univ : Finset (Pair p)) = {a,b} := by decide
lemma hd : (model p).accepts d := by norm_num [model,p,d,rate]
lemma sv (i : R p) : served x 0 i = 1 := by
  have H : ∀ j : Fin 2, served x 0 j = 1 := by
    norm_num [Fin.forall_fin_succ,served,WholeReference.served,WholeReference.bit,x,pairs,
      Finset.sum_insert,show a ≠ b by decide,a,b,Fin.ext_iff]
    decide
  exact H i
lemma max0 : WholeReference.maxDeadline d = 0 := by
  obtain ⟨i,hi⟩ := (latest d hd).2
  exact hi
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · exact hd
  · dsimp only [model]
    rw [max0]
    norm_num [p,d,x,WholeReference.served,WholeReference.bit,pairs,
      Finset.sum_insert,show a ≠ b by decide,a,b,Fin.ext_iff,K,R,Fin.forall_fin_succ,Fin.sum_univ_succ]
    have A := sv 0
    have B1 := sv 1
    norm_num [served,WholeReference.served,WholeReference.bit,p,d,x,Fin.ext_iff,pairs,a,b] at A B1
    norm_num [A,B1]
    decide
  · rintro ⟨y,h,e,v⟩
    change y.1 = x at e
    have hs := ((same d hd y.1 y.2).mp h).2.2
    rw [e] at hs
    have ha : ∀ i,(∑ k,served x k i) = 1 := by
      norm_num [K,p,Fin.sum_univ_succ,sv]
    have c := (cutIff x ha).mp hs 0 (fun _ => True) 0 trivial
    rw [sv] at c
    norm_num [B,x,WholeReference.bit] at c
theorem R14separation : (model p).accepts d ∧
    ((model p).feasible d x ∧ (model p).value d x = 0) ∧
    (∀ y, (submitted p).feasible d y → 1 ≤ (submitted p).value d y) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · exact hd
  · dsimp only [model]
    rw [max0]
    norm_num [p,d,x,WholeReference.served,WholeReference.bit,pairs,
      Finset.sum_insert,show a ≠ b by decide,a,b,Fin.ext_iff,K,R,Fin.forall_fin_succ,Fin.sum_univ_succ]
    have A := sv 0
    have B1 := sv 1
    norm_num [served,WholeReference.served,WholeReference.bit,p,d,x,Fin.ext_iff,pairs,a,b] at A B1
    norm_num [A,B1]
    decide
  · dsimp only [model]
    norm_num [p,d,x,WholeReference.bit,rate]
  · intro y h
    obtain ⟨t,m⟩ := y
    obtain ⟨_,hh,hs⟩ := (same d hd t m).mp h
    have c := (cutIff t hh.1).mp hs 0 (fun _ => True) 0 trivial
    have sv : served t 0 0 = 1 := by
      have a := hh.1 0
      simpa [p,K,Fin.sum_univ_succ,served] using a
    rw [sv] at c
    have a := (hh.2.2.1 0).2
    simp only [B,not_true_eq_false,and_false,if_false,if_true,Finset.sum_const_zero,add_zero] at c
    rw [← a] at c
    rw [← cost d t m]
    dsimp only [gold,model]
    norm_num [p,d,K,Fin.sum_univ_succ,rate] at c ⊢
    exact c
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
