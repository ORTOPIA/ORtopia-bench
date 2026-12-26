
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
open Carrier
-- Every raw feasible schedule maps to a submitted schedule with the same
-- route, late penalties and objective. Conversely each submitted schedule
-- yields a feasible reference schedule. The auxiliary clocks may differ.
theorem graph (p : GParam) (d : GInput p)
    (h : (model p).accepts d) (bound : R15.horizon d) :
    (∀ x, (model p).feasible d x → ∃ y, (_root_.submitted p).feasible d y ∧
       (∀ k, normalized ((_root_.submitted p).observe d y k) = normalized ((model p).observe d x k)) ∧
       (_root_.submitted p).value d y = (model p).value d x) ∧
    (∀ y, (_root_.submitted p).feasible d y → ∃ x, (model p).feasible d x ∧
       (∀ k, normalized ((model p).observe d x k) = normalized ((_root_.submitted p).observe d y k)) ∧
       (model p).value d x = (_root_.submitted p).value d y) := by
  have hg := (R15.compared32 p).2 d ⟨h,bound⟩
  constructor
  · intro x hx
    obtain ⟨y,hy,eq,cost⟩ := (hg _ _).mp ⟨x,hx,rfl,rfl⟩
    exact ⟨y,hy,fun k => congrFun eq k,cost⟩
  · intro y hy
    obtain ⟨x,hx,eq,cost⟩ := (hg _ _).mpr ⟨y,hy,rfl,rfl⟩
    exact ⟨x,hx,fun k => congrFun eq k,cost⟩

theorem schedules (p : GParam) (d : GInput p)
    (h : (model p).accepts d) (bound : R15.horizon d) (v : GValue p) :
    (∃ x, (model p).feasible d x ∧ (model p).value d x = v) ↔
    (∃ y, (_root_.submitted p).feasible d y ∧ (_root_.submitted p).value d y = v) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,_,eq⟩ := (graph p d h bound).1 x hx
    exact ⟨y,hy,eq⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,_,eq⟩ := (graph p d h bound).2 y hy
    exact ⟨x,hx,eq⟩
end Domain36
end
#print axioms Domain36.graph
#print axioms Domain36.schedules
