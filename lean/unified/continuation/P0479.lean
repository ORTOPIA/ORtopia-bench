import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Variance
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

abbrev p : Parameter := ⟨0,1,1⟩
def mat : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then -1 else 0
def d : Input p :=
  ⟨1,1,1,1,0,1/2,0,0,1,0,1,fun _ => 0,fun _ => 0,fun _ => 0,0,0,
   fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ => 0,1,0,
   mat,mat,fun _ _ => 1⟩
def x : Decision p := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
   fun _ => 0,fun _ => 0,fun _ => 0⟩
lemma exp0 : exponential 0 = 1 := by
  let f : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, |(0:ℝ)|^k/(k.factorial:ℝ)
  have hf (n : ℕ) : f (n+1) = 1 := by simp [f,Finset.sum_range_succ']
  have hb : ∀ z ∈ Set.range f, z ≤ (1:ℝ) := by
    rintro z ⟨_|n,rfl⟩
    · simp [f]
    · exact (hf n).le
  change (if (0:ℝ) < 0 then (sSup (Set.range f))⁻¹ else sSup (Set.range f)) = 1
  rw [if_neg (lt_irrefl _)]
  exact le_antisymm (csSup_le (Set.range_nonempty _) hb) (le_csSup ⟨1,hb⟩ ⟨1,hf 0⟩)
lemma mi : inverse mat mat := by
  intro i j
  simp [mat,ite_mul]
  split <;> norm_num
theorem legal : (model p).accepts d := by
  refine ⟨by norm_num [p],zero_lt_one,zero_lt_one,zero_lt_one,zero_lt_one,by norm_num [d],
    by norm_num [d],?_,mi,?_,?_⟩
  · intro e he
    refine ⟨0,?_⟩
    intro n _
    simpa [d] using he
  · simp [inverse,d,p,gram,kernel,exp0,Sample]
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
  · simp [d]
lemma lg (t : T p) (i : Fin 4) : lag d x t i = fun _ => 0 := by
  unfold lag
  split <;> simp [x,d]
theorem good : (model p).feasible d x := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,rfl,rfl,?_,?_,?_⟩
  · intro t c
    refine ⟨le_rfl,zero_le_one,?_⟩
    intro j _
    simp [x,d]
  · intro t
    simp [x,d]
  · intro t
    refine ⟨fun _ => ⟨le_rfl,zero_le_one,by simp [x,d],by simp [x,d]⟩,?_⟩
    simp only [uncertainty,prediction,lg]
    simp [x,d,kernel,exp0,Sample,p]
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y) : False := by
  have hvar := h.2.2.1 (fun _ => 1)
  have hker := h.1
  simp only [hker] at hvar
  norm_num [d,p,mat,Fin.sum_univ_two,Sample] at hvar
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  nlinarith
end
end Variance
open Variance
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,_⟩ := ((h p).2 d legal x.accel ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy
#print axioms verified
