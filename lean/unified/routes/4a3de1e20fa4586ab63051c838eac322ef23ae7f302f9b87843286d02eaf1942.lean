import Proof

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Moments
theorem pointwise (p : GParam)  (a : Market p)
    (_ha : (gold p).accepts (realize a)) (x : GPlan p) :
    ((gold p).feasible (realize a) x ↔ (submitted p).feasible (realize a) x) ∧
    ((gold p).feasible (realize a) x →
      (gold p).value (realize a) x = (submitted p).value (realize a) x) := by
  constructor
  · constructor
    · rintro ⟨⟨pr,m⟩,π,hp,_,marg,cost⟩
      exact ⟨pr,m,π,hp,marg,cost⟩
    · rintro ⟨pr,m,π,hp,marg,cost⟩
      exact ⟨⟨pr,m⟩,π,hp,Moments.finite a π x.mass hp m marg,marg,cost⟩
  · intro _
    rfl

theorem result (p : GParam)  :
    PlanGraph.Equivalent (interpreted (gold p)) (interpreted (submitted p)) := by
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
