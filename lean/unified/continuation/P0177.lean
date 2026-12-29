import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private def d : Input 1 := ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, 1, 1, 0, 0, 0, 0⟩
private def a : Operation 1 := ⟨none, [0], [], some 0⟩
private def b : Operation 1 := ⟨some 0, [], [], none⟩
private def x : Plan 1 := ⟨{a,b}, fun _ => true⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model 1).accepts d := by
    change legal d
    norm_num [legal,d]
  have hx : (model 1).feasible d x := by
    change feasible d x
    refine ⟨?_,?_,?_,?_,?_,⟨b,by simp [x],rfl⟩,rfl⟩
    · simp [x,a,b,allowed,d]
    · intro v
      rcases v with _|v
      · exact ⟨a,by simp [x],Or.inl rfl⟩
      · fin_cases v
        exact ⟨a,by simp [x],Or.inr (Or.inl rfl)⟩
    · intro v
      rcases v with _|v
      · decide
      · fin_cases v
        decide
    · intro v
      rcases v with _|v
      · decide
      · fin_cases v
        decide
    · intro S hs v hv _
      rcases v with _|v
      · exact (hs hv).elim
      · fin_cases v
        exact ⟨a,by simp [x],hs,hv⟩
  obtain ⟨y,hy,eq,_⟩ := ((h 1).2 d hd x ((model 1).value d x)).mp ⟨x,hx,rfl,rfl⟩
  change (y : Plan 1) = x at eq
  subst y
  exact ((hy.1 a (by simp [x])).2.2.2 0).2 (Or.inl (by simp [a])) |>.2 <| rfl
#print axioms verified
end
