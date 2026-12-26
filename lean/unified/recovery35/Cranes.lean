set_option autoImplicit false
namespace Crane35
open WholeReference
open scoped BigOperators

-- A disallowed bit cannot produce hours or service. The original
-- per-hour exclusivity inequality still applies when filling it back in.
def capacity {p : GParam} (x : GPlan p) : Prop :=
  ∀ t q, (∑ i, bit (x.port.crane i t q)) ≤ 1

theorem restore {p : GParam} (d : GInput p) (x : GPlan p)
    (a : capacity x) (h : feasible d (Dock.plan d x)) : feasible d x := by
  have eq : cranes d (Dock.canon d x.port) = cranes d x.port := by
    funext i t
    apply Finset.sum_congr rfl
    intro q _
    cases e : d.allowed i q <;> simp [e,Dock.canon]
  have ee : craneHours d (Dock.canon d x.port) = craneHours d x.port := by
    funext i t
    apply Finset.sum_congr rfl
    intro q _
    cases e : d.allowed i q <;> simp [e,Dock.canon]
  refine ⟨?_,h.2⟩
  have k : portOk d (Dock.canon d x.port) := h.1
  unfold portOk at k
  rw [eq,ee] at k
  exact ⟨k.1,k.2.1,k.2.2.1,a,k.2.2.2.2⟩
end Crane35

theorem ortopiaRecovery : ∀ p : GParam,
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ x v,
      (PlanGraph.Reachable (WholeReference.model p) d x v ↔
       Crane35.capacity x ∧ PlanGraph.Reachable (submitted p) d (Dock.plan d x) v) ∧
      (PlanGraph.Reachable (submitted p) d x v →
       PlanGraph.Reachable (WholeReference.model p) d x v) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd x v
  constructor
  · constructor
    · rintro ⟨w,hw,he,hv⟩
      change w = x at he
      subst w
      exact ⟨hw.1.2.2.2.1,((fullClaim p).2 d hd _ _).mp ⟨x,hw,rfl,hv⟩⟩
    · rintro ⟨a,w,hw,he,hv⟩
      change w = Dock.plan d x at he
      subst w
      have k := ((Dock.rows d _ hd).mpr hw).1
      exact ⟨x,Crane35.restore d x a k,rfl,(Dock.cost d (Dock.plan d x)).symm.trans hv⟩
  · rintro ⟨w,hw,he,hv⟩
    change w = x at he
    subst w
    exact ⟨x,((Dock.rows d x hd).mpr hw).1,rfl,(Dock.cost d x).symm.trans hv⟩
#print axioms ortopiaRecovery
