import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
namespace History
variable {p : GParam}

theorem previous {α : Type} (f : α → ℝ) (x : Period p → α) (a : α) (t : Period p) :
    f (lag x (fun _ => a) t 1) =
     if t.val = 0 then f a else
       ∑ i : Period p, if i.val.succ = t.val then f (x i) else 0 := by
  unfold lag
  by_cases z : t.val = 0
  · simp [z]
  · have e : 1 ≤ t.val := by omega
    rw [if_pos e,if_neg z]
    let j : Period p := ⟨t.val - 1, by omega⟩
    rw [Finset.sum_eq_single j]
    · rw [if_pos (by show j.val.succ = t.val; dsimp [j]; omega)]
    · intro i _ ne
      apply if_neg
      intro he
      apply ne
      apply Fin.ext
      dsimp only [j]
      omega
    · intro he
      exact False.elim (he (Finset.mem_univ _))

theorem numeric (x : Period p → ℝ) (a : ℝ) (t : Period p) :
    lag x (fun _ => a) t 1 =
     if t.val = 0 then a else
       ∑ i : Period p, if i.val.succ = t.val then x i else 0 :=
  previous id x a t

theorem window (x : Period p → ℝ) (before : Nat → ℝ) (t : Period p) (n : Nat) :
    (∑ k : Fin n, lag x before t k.val) =
      (∑ j : Fin (n-1), if t.val.succ + j.val < n then before j.val else 0) +
      (∑ j : Period p, if j.val ≤ t.val ∧ t.val < j.val+n then x j else 0) := by
  let all := Finset.univ (α := Fin n)
  rw [← Finset.sum_filter_add_sum_filter_not all (fun i => t.val < i.val)]
  rw [← Finset.sum_filter,← Finset.sum_filter]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_bij
      (fun k hk => (⟨k.val - t.val - 1, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin (n-1)))
      ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only; omega⟩
    · intro a ha b hb eq
      have g := congrArg Fin.val eq
      dsimp only at g
      have qa := (Finset.mem_filter.mp ha).2
      have qb := (Finset.mem_filter.mp hb).2
      apply Fin.ext
      omega
    · intro i hi
      have bound := (Finset.mem_filter.mp hi).2
      refine ⟨⟨t.val.succ+i.val,bound⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · dsimp only; omega
      · apply Fin.ext; dsimp only; omega
    · intro k hk
      have g := (Finset.mem_filter.mp hk).2
      exact dif_neg (by omega)
  · refine Finset.sum_bij
      (fun k _ => (⟨t.val - k.val, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : Period p))
      ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only; constructor <;> omega⟩
    · intro a ha b hb eq
      have g := congrArg Fin.val eq
      dsimp only at g
      have qa := (Finset.mem_filter.mp ha).2
      have qb := (Finset.mem_filter.mp hb).2
      apply Fin.ext
      omega
    · intro i hi
      have bound := (Finset.mem_filter.mp hi).2
      refine ⟨⟨t.val-i.val,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · dsimp only; omega
      · apply Fin.ext; dsimp only; omega
    · intro k hk
      have g := (Finset.mem_filter.mp hk).2
      exact dif_pos (by omega)

theorem same (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [gold,model,feasible,thermalOk,submitted]
  simp only [previous bit,numeric,window]
  simp only [bit,ge_iff_le,mul_comm]
  constructor
  · rintro ⟨gen,wind,store,angle,flow,bus⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun t l => flow l t,angle,?_,?_⟩
    · intro t g
      obtain ⟨a,b,c,_⟩ := gen g t
      exact ⟨⟨a,b⟩,c⟩
    · exact fun t g => (gen g t).2.2.2.1
    · exact fun t g => (gen g t).2.2.2.2.1
    · intro t g
      obtain ⟨a,b,c,_⟩ := (gen g t).2.2.2.2.2
      exact ⟨a,b,c⟩
    · intro t g
      obtain ⟨a,b,_⟩ := (gen g t).2.2.2.2.2.2.2.2
      exact ⟨a,b⟩
    · exact fun t g => (gen g t).2.2.2.2.2.2.2.2.2.2.1
    · exact fun t g => (gen g t).2.2.2.2.2.2.2.2.2.2.2
    · intro t w
      obtain ⟨a,b,c⟩ := wind w t
      exact ⟨⟨a,b⟩,c⟩
    · exact fun t u => (store u t).2.2.2.2.2.2
    · intro t u
      obtain ⟨a,b,c,e,f,g,_⟩ := store u t
      exact ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩
    · intro t b
      obtain ⟨a,c,e,f,_⟩ := bus b t
      exact ⟨⟨a,c⟩,e,f⟩
    · exact fun t b => (bus b t).2.2.2.2
  · rintro ⟨tr,up,down,wt,out,rise,fall,wind,update,st,flow,ref,slack,bal⟩
    refine ⟨?_,?_,?_,ref,fun l t => flow t l,?_⟩
    · intro g t
      obtain ⟨⟨a,b⟩,c⟩ := tr t g
      obtain ⟨u,v,w⟩ := wt t g
      exact ⟨a,b,c,up t g,down t g,u,v,w,(out t g).1,(out t g).2,rise t g,fall t g⟩
    · intro w t
      obtain ⟨⟨a,b⟩,c⟩ := wind t w
      exact ⟨a,b,c⟩
    · intro u t
      obtain ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩ := st t u
      exact ⟨a,b,c,e,f,g,update t u⟩
    · intro b t
      obtain ⟨⟨a,c⟩,e,f⟩ := slack t b
      exact ⟨a,c,e,f,bal t b⟩
end History

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(History.same d x).mp h,rfl,rfl⟩
  · intro d _ x h
    exact ⟨x,(History.same d x).mpr h,rfl,rfl⟩
end
#print axioms History.previous
#print axioms History.window
#print axioms History.same
#print axioms effective


#check effective

theorem R20Graph : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R20Graph
#check R20Graph
#check History.previous
#check History.window
#check History.same
#check effective
