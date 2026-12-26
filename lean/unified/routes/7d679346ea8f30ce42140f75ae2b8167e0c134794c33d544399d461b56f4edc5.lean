import Proof

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Repairman
theorem result (p : GParam) [MeasurableSpace p.World] :
    PlanGraph.Equivalent (reference p) (proposal p) ∧
      ∀ (a : Physical p), (reference p).accepts a → ∀ (x : GPlan p),
        (reference p).feasible a x ↔ (proposal p).feasible a x := by
  have same (a : Physical p) (ha : (gold p).accepts (decode a)) (x : GPlan p) :
      (reference p).feasible a x ↔ (proposal p).feasible a x := by
    constructor
    · rintro ⟨hx,drive⟩
      have byGrid : driving road a x := by
        unfold driving
        rw [← sameMileage a ha x hx]
        exact drive
      have bySpeed : driving driveTime a x := by
        unfold driving
        rw [← sameTime a ha x hx]
        exact drive
      exact ⟨(feas _ (laws a) x).mp ⟨hx,convergesRoad a x byGrid⟩,bySpeed⟩
    · rintro ⟨hx,drive⟩
      have h := ((feas _ (laws a) x).mpr hx).1
      refine ⟨h,?_⟩
      unfold driving
      rw [sameTime a ha x h]
      exact drive
  exact ⟨effective p,same⟩
end R15
end
#print axioms R15.result
#check R15.result
