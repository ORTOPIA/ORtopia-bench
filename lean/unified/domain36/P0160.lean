
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- A site with no charger has no charging-time term. Set its unused entry
-- to zero only in the submitted input and verify every route on the original.
def encode (d : GInput p) : GInput p :=
  {d with nodePower := fun i => if d.chargeable i then d.nodePower i else 0}

theorem time (d : GInput p) (v : Vehicle p) (x : Route p) (i : Node p) :
    chargeTime (encode d) v x i = chargeTime d v x i := by
  by_cases h : d.chargeable i = true <;> simp [chargeTime,encode,h]

theorem charge (d : GInput p) (v : Vehicle p) (x : Route p) (i : Node p) :
    chargeOk (encode d) v x i ↔ chargeOk d v x i := by
  simp only [chargeOk,time]
  by_cases h : d.chargeable i = true <;> simp [encode,h]

theorem unchanged (d : GInput p) (x : GPlan p) :
    (model p).feasible (encode d) x ↔ (model p).feasible d x := by
  have rt (v : Vehicle p) : routeOk (encode d) v (x v) ↔ routeOk d v (x v) := by
    simp only [routeOk,charge,time]
    exact Iff.rfl
  simp only [model,rt]
  exact Iff.rfl

theorem graph (p : GParam) (d : GInput p) (hd : (model p).accepts d)
    (battery : ∀ v, 0 ≤ d.minBattery v) (power : ∀ v, 0 ≤ d.onboardPower v) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔
      PlanGraph.Reachable (_root_.submitted p) (encode d) x v := by
  have legal' : (model p).accepts (encode d) := by
    obtain ⟨a,b,c,e,f,g,j⟩ := hd
    refine ⟨a,b,c,e,f,g,?_⟩
    intro v i h
    change d.chargeable i = true at h
    simpa [encode,h] using j v i h
  have ok : R15.dataOK (encode d) :=
    ⟨legal',fun v => ⟨battery v,power v⟩,
      fun i h => by change d.chargeable i = false at h; simp [encode,h]⟩
  intro y v
  rw [← (R15.compared32 p).2 (encode d) ok y v]
  constructor
  · rintro ⟨x,f,a,b⟩
    exact ⟨x,(unchanged d x).mpr f,a,b⟩
  · rintro ⟨x,f,a,b⟩
    exact ⟨x,(unchanged d x).mp f,a,b⟩
end Domain36
end
#print axioms Domain36.time
#print axioms Domain36.charge
#print axioms Domain36.unchanged
#print axioms Domain36.graph
