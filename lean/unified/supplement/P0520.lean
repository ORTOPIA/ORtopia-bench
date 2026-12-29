import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference
set_option maxHeartbeats 900000
private theorem sameBusiness (p : Parameter) :
    PlanGraph.Equivalent (model p) (submitted p) := by
  classical
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    refine ⟨x, ⟨⟨?_, hx.1⟩, hx.2.2.1, ?_⟩, rfl, rfl⟩
    · intro i j
      by_cases h : d.available i j
      · rw [if_pos h]
        exact (hx.2.1 i j).imp_right And.right
      · rw [if_neg h]
        exact (hx.2.1 i j).resolve_right (fun t => h t.1)
    · exact fun i j k a => hx.2.2.2 i j a k
  · intro d _ x hx
    refine ⟨x, ⟨hx.1.2, ?_, hx.2.1, ?_⟩, rfl, rfl⟩
    · intro i j
      have f := hx.1.1 i j
      by_cases h : d.available i j
      · rw [if_pos h] at f
        exact f.imp_right (fun one => ⟨h,one⟩)
      · rw [if_neg h] at f
        exact Or.inl f
    · exact fun i j a k => hx.2.2 i j k a

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := sameBusiness
#print axioms verified
