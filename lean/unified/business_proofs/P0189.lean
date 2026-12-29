import Repair
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
noncomputable section
namespace Business0189
open WholeReference Carrier PlanGraph
variable {p : GParam}
-- A bound on all legal road clocks is stronger than the bound on the
-- earliest path. We do not silently substitute the latter.
def verifiedTimeBound (d : GInput p) : Prop :=
  ∀ x, (model p).feasible d x → ∀ k i, (x k).clock (.inl i) ≤ d.bigM

theorem validPairs (d : GInput p) (x : GPlan p) (hx : (model p).feasible d x)
    (bound : verifiedTimeBound d) (k) : pair d (x k) := by
  intro i j c u
  obtain ⟨_,air,_,_,_,_,_,_,clk,_,_,_,_,sync,_⟩ := hx.1 k
  have hi := bound x hx k i
  have hj := (clk (.inl j)).1
  have hm := le_trans (clk (.inl i)).1 hi
  by_cases l : (x k).drone u (.inl i) (.inr c) = true
  · by_cases r : (x k).drone u (.inr c) (.inl j) = true
    · exact sync i j c u (air u _ _ l) (air u _ _ r)
    · simp only [bit,if_pos l,if_neg r]
      linarith
  · unfold bit
    rw [if_neg l]
    split <;> linarith

-- The canonical map touches only the truck-order slot at a non-road
-- customer. No time, early/late penalty, launch, landing or route moves.
theorem allSchedules (d : GInput p) (hd : (model p).accepts d)
    (bound : verifiedTimeBound d) :
    ∀ z v, Reachable {model p with observe := fun _ x => canon x} d z v ↔
      Reachable (view p) d z v := by
  intro z v
  refine Iff.trans ?_ ((paired p).2 d hd z v)
  constructor
  · rintro ⟨x,hx,e,c⟩
    exact ⟨x,⟨hx,validPairs d x hx bound⟩,e,c⟩
  · rintro ⟨x,hx,e,c⟩
    exact ⟨x,hx.1,e,c⟩

theorem clocksUnchanged (x : GPlan p) (k) :
    (canon x k).clock = (x k).clock ∧ (canon x k).early = (x k).early ∧
    (canon x k).late = (x k).late := ⟨rfl,rfl,rfl⟩
end Business0189
end
#print axioms Business0189.validPairs
#print axioms Business0189.allSchedules
#print axioms Business0189.clocksUnchanged

-- BUSINESS EXTENSION
namespace Business0189
-- Retain the finite launch/recovery row even with one or both flights off.
theorem statementRows (p : GParam) :
    PlanGraph.Strict.AllFeasible (Carrier.withPairs p) (Carrier.view p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (Carrier.paired p)
end Business0189
#print axioms Business0189.statementRows
