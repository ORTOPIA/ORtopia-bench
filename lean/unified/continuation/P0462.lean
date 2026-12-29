import Submission
import AllocationVariants
import PlanGraph
import Mathlib.Tactic.NormNum
open AllocationVariants
open scoped BigOperators
noncomputable section
namespace ShiftMass
set_option maxHeartbeats 2400000
def spike (k : Nat) : ℝ := if k = 0 then 1 else 0
def d : Input 1 := ⟨fun _ _ => 0,1,1,spike,1⟩
def x : Plan 1 := {[0]}
lemma partial_sum (n : Nat) : (∑ k : Fin n, spike k.val) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp [spike]
lemma total : series spike = 1 := by
  unfold series
  have h : (1:ℝ) ∈ Set.range (fun n : Nat => ∑ k : Fin n, spike k.val) := by
    exact ⟨1,by simp [spike]⟩
  have le : ∀ z ∈ Set.range (fun n : Nat => ∑ k : Fin n, spike k.val), z ≤ (1:ℝ) := by
    rintro _ ⟨n,rfl⟩
    exact partial_sum n
  exact le_antisymm (csSup_le ⟨_,h⟩ le) (le_csSup ⟨1,le⟩ h)
lemma valid : accepts d := by
  have h (k : Nat) : spike k * ((k+1 : Nat):ℝ) = spike k := by
    cases k <;> simp [spike]
  refine ⟨by decide, le_of_lt zero_lt_one, le_of_lt zero_lt_one,le_rfl,?_,partial_sum,total,?_,?_⟩
  · intro k
    simp [d,spike]
    split <;> simp
  · intro n
    simp only [d,h]
    exact partial_sum n
  · simp only [d,h]
    exact total
lemma discrepancy (rule : AllocationRule) :
    ¬ PlanGraph.Equivalent (model rule 1) (submitted 1) := by
  have q (k : Nat) : spike k * (min (1 : ℝ) ((k+1 : Nat):ℝ) / ((k+1 : Nat):ℝ)) = spike k := by
    cases k <;> simp [spike]
  refine PlanGraph.refOnly d x valid ?_ ?_
  · constructor
    · intro r hr
      have hr' : r = [0] := Finset.mem_singleton.mp hr
      subst r
      refine ⟨by simp,by simp,?_⟩
      simp only [List.length_cons,List.length_nil, d, continuation,q,total,le_refl]
    · intro j
      have : j = 0 := Subsingleton.elim _ _
      subst j
      rw [Finset.filter_eq_self.mpr (by intro r hr; have : r = [0] := Finset.mem_singleton.mp hr; simp [this])]
      exact Finset.card_singleton _
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    obtain ⟨z,hz,hsub⟩ := hy.1
    have h := ((hz [0]).mp (hsub (show [0] ∈ x by simp [x]))).2.2.2
    norm_num [d,spike] at h
end ShiftMass
end
theorem verifiedDivisible : ¬ (∀ n : Nat, PlanGraph.Equivalent (AllocationVariants.model .divisible n) (submitted n)) := fun h => ShiftMass.discrepancy _ (h 1)
theorem verifiedWholeUnits : ¬ (∀ n : Nat, PlanGraph.Equivalent (AllocationVariants.model .wholeUnits n) (submitted n)) := fun h => ShiftMass.discrepancy _ (h 1)
#print axioms verifiedDivisible
#print axioms verifiedWholeUnits
