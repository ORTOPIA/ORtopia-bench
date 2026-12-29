import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace OneStage
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

open FleetContinuationScopes
open scoped Classical
abbrev p : Parameter := ⟨1,1,1,1⟩
def v0 : Demand p := fun _ _ _ => 0
def base : Input p where
  initial := fun _ => 1
  allowed := fun _ => true
  cost := fun _ _ _ _ => 1
  slope := fun _ _ _ => 0
  mass := fun _ _ v => if v = v0 then 1 else 0
def z : StageInput p := ⟨base,0,fun _ => 1,v0⟩
def d : WholeReference.Input p := .inl z
def x : Decision p := ⟨fun _ _ m => if m.isNone then 1 else 0,fun _ => 1,fun _ _ => true⟩

theorem unique (s : State p) (a : Decision p)
    (h : (stageModel .supplied p).feasible ⟨base,0,s,v0⟩ a) :
    a.send = fun i _ l => if l.isNone then s i else 0 := by
  have zz (i j : I p) (l : L p) : a.send i j (some l) = 0 :=
    Nat.eq_zero_of_le_zero (h.2.2 i j l)
  funext i j l
  cases l with
  | some l => exact zz i j l
  | none =>
    have e := h.1 i
    have j0 : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [Fintype.sum_option,zz,Fin.sum_univ_one,I,L,Mode,p] using e

theorem legal : (WholeReference.model p).accepts d := by
  change (stageModel .supplied p).accepts z ∧ ∀ l, base.allowed l = true
  refine ⟨⟨⟨Nat.zero_lt_one,Nat.zero_lt_one,?_,?_,?_⟩,Nat.zero_lt_one,?_,?_⟩,fun _ => rfl⟩
  · simp [z,base,I,p,Fin.sum_univ_one]
  · exact fun _ _ _ _ _ _ => le_rfl
  · intro t ht s hs
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      by_cases e : v = v0 <;> simp [z,base,e]
    · exact (hasSum_ite_eq v0 (1 : ℝ)).summable
    · exact (hasSum_ite_eq v0 (1 : ℝ)).tsum_eq
    · intro v hv a b ha hb
      have eq : v = v0 := by
        by_contra h
        simp [z,base,h] at hv
      subst v
      exact (unique s a ha.1).trans (unique s b hb.1).symm
  · simp [z,I,p,Fin.sum_univ_one]
  · simp [z,base]
theorem good : (WholeReference.model p).feasible d x := by
  change (stageModel .supplied p).feasible z x
  refine ⟨?_,?_,?_⟩
  · intro i
    simp [x,z,p,I,L,Mode,Fintype.sum_option,Fin.sum_univ_one]
    decide
  · intro j
    simp [x,p,I,L,Q,Mode,Fintype.sum_option,Fin.sum_univ_one]
    decide
  · exact fun _ _ _ => le_rfl
end
end OneStage
open OneStage
theorem verified : ¬ (∀ q : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  obtain ⟨y,_,he,_⟩ := ((h p).2 d legal (.inl x)
    ((WholeReference.model p).value d x)).mp ⟨x,good,rfl,rfl⟩
  change (Sum.inr y.1 : WholeReference.Plan p) = .inl x at he
  contradiction
#print axioms verified
