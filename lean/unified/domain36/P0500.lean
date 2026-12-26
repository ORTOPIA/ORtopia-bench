
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- A finite rank from one to the mean and a defined conditional quotient
-- exclude interpolation, a zero count and conditioning at radius zero.
def rankDomain (d : GInput p) (x : GPlan p) : Prop :=
  ∀ t i, (∃ n : ℕ, n ≠ 0 ∧ d.volume i * x.demand t i = (n : ℝ)) ∧ x.radius t i ≠ 0

theorem exactDomain (d : GInput p) (x : GPlan p) (h : (model p).feasible d x) :
    rankDomain d x ↔ RankCost.definedAt d x := by
  constructor
  · intro w t i
    obtain ⟨⟨n,hn,eq⟩,pos⟩ := w t i
    refine ⟨?_,lt_of_le_of_ne (h.2.2.1 t i).2.2.2.2.1 (Ne.symm pos)⟩
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ n => exact ⟨n,eq⟩
  · intro w t i
    obtain ⟨⟨n,eq⟩,pos⟩ := w t i
    exact ⟨⟨n+1,Nat.succ_ne_zero n,eq⟩,ne_of_gt pos⟩

theorem graph (p : GParam) (d : GInput p) (hd : (model p).accepts d) :
    ∀ y v, (∃ x, (model p).feasible d x ∧ rankDomain d x ∧
              (model p).observe d x = y ∧ (model p).value d x = v) ↔
      PlanGraph.Reachable (_root_.submitted p) d y v := by
  intro y v
  rw [← (R15.compared32 p).2 d hd y v]
  constructor
  · rintro ⟨x,h,t,u,v⟩
    exact ⟨x,⟨h,(exactDomain d x h).mp t⟩,u,v⟩
  · rintro ⟨x,⟨h,t⟩,u,v⟩
    exact ⟨x,h,(exactDomain d x h).mpr t,u,v⟩
end Domain36
end
#print axioms Domain36.exactDomain
#print axioms Domain36.graph
