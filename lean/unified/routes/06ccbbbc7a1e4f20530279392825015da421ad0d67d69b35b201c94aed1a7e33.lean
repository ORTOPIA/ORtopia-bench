import Proof

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Reflected
theorem pointwise (p : GParam) [MeasurableSpace p.World] (a : Physical p)
    (ha : (gold p).accepts (decode a)) (x : GPlan p) :
    ((gold p).feasible (decode a) x ↔ (submitted p).feasible (decode a) x) ∧
    ((gold p).feasible (decode a) x →
      (gold p).value (decode a) x = (submitted p).value (decode a) x) := by
  exact ⟨feas _ ha (physics a) x,fun _ => Reflected.value _ x⟩

theorem result (p : GParam) [MeasurableSpace p.World] :
    PlanGraph.Equivalent (interpret p (gold p)) (interpret p (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a ha x hx
    obtain ⟨f,v⟩ := pointwise p a ha x
    exact ⟨x,f.mp hx,rfl,(v hx).symm⟩
  · intro a ha x hx
    obtain ⟨f,v⟩ := pointwise p a ha x
    exact ⟨x,f.mpr hx,rfl,v (f.mpr hx)⟩
end R15
end
#print axioms R15.result
#check R15.result
