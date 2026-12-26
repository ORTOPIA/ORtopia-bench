import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open WholeReference Visits
def finalOnly {p : GParam} (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p))
    (j : U p) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := m.Raw
  accepts := m.accepts
  feasible := m.feasible
  observe := m.observe
  value := fun d x => ∑ s, m.value d x j s
  sense := m.sense
theorem result (p : GParam) (j : U p) (hlast : j.val+1 = p.updates) :
    Equivalent (finalOnly (gold p) j) (finalOnly (original p) j) ∧
    ∀ d, (gold p).accepts d → ∀ x, (gold p).feasible d x →
      ∀ g : Policy p, (∀ s, allowed d s (g s)) →
      (∑ s,gain d (x j).continuation s (g s)) ≤ (finalOnly (original p) j).value d x := by
  refine ⟨?_,fun _ hd _ hx g hg => terminal hd hx j hlast g hg⟩
  apply equivalentOfTransfers
  · rfl
  · intro d hd x hx
    obtain ⟨y,hy,hq,he⟩ := ((effective p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
    exact ⟨y,hy,hq,congrArg (fun a : GValue p => ∑ s, a j s) he⟩
  · intro d hd x hx
    obtain ⟨y,hy,hq,he⟩ := ((effective p).2 d hd _ _).mpr ⟨x,hx,rfl,rfl⟩
    exact ⟨y,hy,hq,congrArg (fun a : GValue p => ∑ s, a j s) he⟩
end R15
end
#check R15.result
#print axioms R15.result
