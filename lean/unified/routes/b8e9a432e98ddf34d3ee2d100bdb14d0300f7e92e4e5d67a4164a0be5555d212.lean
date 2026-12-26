import Proof

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open ParcelService
def reference (p : GParam) := {model p with
  accepts := fun d => 0 ≤ d.distanceLimit
  feasible := fun d x => (model p).feasible (complete d) x}
theorem invariant (d : Input p) (x : Plan p) :
    (submitted p).feasible (complete d) x ↔ (submitted p).feasible d x := by
  have s : sub6 p (complete d) x ↔ sub6 p d x := by
    constructor
    · intro h i j z r he
      exact h i j z r ⟨he.1,by simpa [complete,he.1] using he.2⟩
    · intro h i j z r he
      exact h i j z r ⟨he.1,by simpa [complete,he.1] using he.2⟩
  change actual_constraint p (complete d) x ↔ actual_constraint p d x
  unfold actual_constraint
  rw [s]
  rfl
theorem result (p : GParam) : PlanGraph.Equivalent (reference p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    have e := ((exactFeas (complete d) x).mp hx).1
    exact ⟨x,(invariant d x).mp e,rfl,(costEq d x).symm⟩
  · intro d hd x hx
    refine ⟨x,(exactFeas (complete d) x).mpr ⟨(invariant d x).mpr hx,?_⟩,rfl,costEq d x⟩
    intro i _ _ _
    simpa [complete] using (show 0 ≤ d.distanceLimit from hd)
end R15
end
#check R15.result
#print axioms R15.result
