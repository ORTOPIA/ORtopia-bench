import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open WholeReference
def project {p : GParam} (b : Plan p) := {b with waiting := fun s k i => if i = terminal then 0 else b.waiting s k i}
def visible {p : GParam} (m : ModelJudge.Model (GInput p) (GPlan p) ℝ) :=
  {m with observe := fun d x => project (m.observe d x)}
theorem result (p : GParam) :
    Equivalent (visible (gold p)) (visible (Fleet.original p)) ∧
    ∀ (b : GPlan p) s k, (project b).waiting s k terminal = 0 ∧
      ∀ i, i ≠ terminal → (project b).waiting s k i = b.waiting s k i := by
  refine ⟨?_,fun b s k => ⟨if_pos rfl,fun i hi => if_neg hi⟩⟩
  apply equivalentOfTransfers
  · rfl
  · intro d hd x hx
    obtain ⟨y,hy,e,v⟩ := ((effective p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
    exact ⟨y,hy,congrArg project e,v⟩
  · intro d hd y hy
    obtain ⟨x,hx,e,v⟩ := ((effective p).2 d hd _ _).mpr ⟨y,hy,rfl,rfl⟩
    exact ⟨x,hx,congrArg project e,v⟩
end R15
end
#check R15.result
#print axioms R15.result
