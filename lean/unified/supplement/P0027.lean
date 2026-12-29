import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
set_option linter.unusedVariables false
set_option maxRecDepth 3600

/- Public-domain witness only. The GLM lineUniverse assumption excludes
   this sparse network. The referee uses reference-only assumptions. -/
namespace SparseHub
open WholeReference ModelJudge
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

abbrev p : Parameter := ⟨2,2,1,0,fun _ => 0,fun _ => 0⟩
abbrev d : Input p :=
  ⟨fun i => i, fun _ => 0, fun _ => 1, fun _ _ => false,
    fun _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 1, fun _ => 1,
    fun _ _ _ _ => false, fun _ _ => 1, fun _ _ => 2, 0,
    fun _ _ => false, fun _ _ => true⟩
abbrev x : Plan p :=
  ⟨fun i j => decide (i ≠ j), fun _ _ _ => false,
    fun _ i j => decide (i = 0 ∧ j = 1), fun _ => 1, fun _ _ => false,
    fun _ _ => false⟩
theorem valid : (model p).accepts d := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro _ _ h
    contradiction
  · intro _ _ _ _ h
    contradiction
theorem outsideLineUniverse : ¬(∀ i j, d.hubAllowed i j = true ↔ i ≠ j) := by
  intro h
  have _hh : false = true := (h 0 1).mpr (by decide)
  contradiction

theorem candidateFeasible : (submitted p).feasible d x := by
  unfold submitted
  have sh (f : Fin p.hubs → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  have sn (f : Fin p.nodes → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  simp only [sh,sn]
  norm_num [d,x,p,Fin.sum_univ_two,Fin.forall_fin_two]

theorem planImpossible : ¬ ∃ y, (model p).feasible d y ∧ (model p).observe d y = x := by
  rintro ⟨y,hy,he⟩
  change y = x at he
  subst y
  have h : false = true := hy.1 0 1 (by decide)
  contradiction

theorem mismatch : ¬PlanGraph.Equivalent (model p) (submitted p) := by
  intro h
  have hg := (h.2 d valid x ((submitted p).value d x)).mpr ⟨x,candidateFeasible,rfl,rfl⟩
  obtain ⟨y,hy,he,_⟩ := hg
  exact planImpossible ⟨y,hy,he⟩
end
end SparseHub
#print axioms SparseHub.mismatch
#print axioms SparseHub.outsideLineUniverse
