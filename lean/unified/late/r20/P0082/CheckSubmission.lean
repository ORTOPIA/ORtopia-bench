import Submission
import PlanGraph
open WholeReference MeasureTheory
noncomputable section
variable {p : Parameter}
def prefixAction (x : Plan p) : Plan p := ⟨fun t ω => x.action t (past t ω)⟩
@[simp] theorem historyIdem (t : T p) (ω : Path p) : past t (past t ω) = past t ω := by
  funext s i
  by_cases e : s ≤ t <;> simp [past,e]
theorem applied (x : Plan p) (t : T p) (ω : Path p) :
    (prefixAction x).action t (past t ω) = x.action t (past t ω) := by simp [prefixAction]
theorem costPrefix (d : Input p) (x : Plan p) :
    total d (prefixAction x) = candidateCost d x := by
  funext ω
  simp only [total,candidateCost,applied]
theorem physical (d : Input p) (x : Plan p) :
    (submitted p).feasible d x → (model p).feasible d (prefixAction x) := by
  intro h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t
    refine ⟨fun ω => (applied x t ω).symm,?_⟩
    simp only [applied]
    exact (h.1 t).2
  · filter_upwards [h.2.1] with ω ok
    intro t
    simp only [applied]
    exact ⟨⟨(ok t).1,(ok t).2.1⟩,(ok t).2.2⟩
  · rw [costPrefix]
    exact h.2.2
theorem resourceGraph (p : Parameter) :
    PlanGraph.Equivalent (model p) (submitted p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    refine ⟨x,⟨?_,?_,hx.2⟩,?_,rfl⟩
    · intro t
      exact ⟨fun ω _ ω' _ e => congrArg (x.action t) e,(hx.1.1 t).2⟩
    · filter_upwards [hx.1.2] with ω h
      exact fun t => ⟨(h t).1.1,(h t).1.2,(h t).2⟩
    · change prefixAction x = x
      have eq : (prefixAction x).action = x.action := funext fun t => funext fun ω => ((hx.1.1 t).1 ω).symm
      exact congrArg Plan.mk eq
  · intro d hd x hx
    refine ⟨prefixAction x,physical d x hx,rfl,?_⟩
    exact congrArg (SignedIntegral.integral d.law) (costPrefix d x)
end
#print axioms resourceGraph
