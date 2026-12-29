import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace RollingPeriod
open FleetArrivalScopes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

open scoped Classical
/- Period 0 of the rolling reference has one available vehicle and no
   demand. The GLM policy encoding declares all period-0 entries outside
   its one-based history domain and fixes them to zero. -/
abbrev p : Parameter := ⟨1,1,1,1,1⟩
def v0 : Demand p := fun _ _ _ => 0
def d : Input p where
  travel := fun _ _ => 1
  initial := fun _ _ _ => 1
  mass := fun _ v => if v = v0 then 1 else 0
  emptyCost := fun _ _ _ _ => 1
  profit := fun _ _ _ _ _ => 1
def x : Plan p := ⟨fun _ _ _ => ⟨fun _ _ _ => 1, fun _ _ _ _ => 0⟩⟩

theorem legal : (WholeReference.model p).accepts d := by
  refine ⟨⟨Nat.zero_lt_one,Nat.zero_lt_one,fun _ _ => ⟨Nat.zero_lt_one,le_rfl⟩,
    ⟨0,0,rfl⟩,?_,?_⟩,Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_lt_one,?_,?_⟩
  · intro i j n h
    contradiction
  · intro t _
    refine ⟨?_,(hasSum_ite_eq v0 (1:ℝ)).summable,(hasSum_ite_eq v0 (1:ℝ)).tsum_eq⟩
    intro v
    by_cases e : v = v0 <;> simp [d,e]
  · exact fun _ _ n _ => ⟨0,n.isLt⟩
  · intro t _
    constructor
    · apply (Set.finite_singleton v0).subset
      intro v hv
      by_contra e
      change v ≠ v0 at e
      change 0 < d.mass t v at hv
      simp [d,e] at hv
    · intro v hv
      refine ⟨1,1,Nat.zero_lt_one,Nat.zero_lt_one,?_⟩
      by_cases e : v = v0
      · simp [d,e]
      · simp [d,e] at hv

theorem good : (WholeReference.model p).feasible d x := by
  intro v _
  refine ⟨⟨?_,?_⟩,True.intro⟩
  · intro i k
    simp [x,d,p,I,C,Fin.sum_univ_one]
  · intro i j c
    simp [x]
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y)
    (he : (submitted p).observe d y = x) : False := by
  change y.1 = x at he
  have z := h.2.1 0 d.initial v0 (by
    rintro ⟨w,hw,heq,_⟩
    have hi : 1 ≤ w.1 := hw.1
    exact Nat.not_succ_le_zero _ (heq ▸ hi)) 0 0 0
  rw [he] at z
  exact Nat.one_ne_zero z.1
end
end RollingPeriod

open RollingPeriod
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy he
#print axioms verified
