import Proof
open WholeReference
set_option autoImplicit false
namespace Original41
variable {p : GParam}
def fill {α : Type} (z : α) (row : I p → α) : N p → α
  | .inl _ => z
  | .inr i => row i

theorem restore {α : Type} (z : α) (r : N p → α)
    (h : ∀ b, r (.inl b) = z) :
    fill z (fun i => r (.inr i)) = r := by
  funext i
  cases i with
  | inl b => exact (h b).symm
  | inr i => rfl

theorem chart {α : Type} (z : α) (r : I p → α) :
    (∀ b, fill z r (.inl b) = z) ∧ (∀ i, fill z r (.inr i) = r i) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem result (d : GInput p) (x : GPlan p) (hd : (gold p).accepts d) :
    (∀ k, ∃! idle : Bool, idle = x.together k (D p) (T p)) ∧
    (∀ k b, fill false (x.truckServes k) (.inl b) = false ∧
       fill false (x.droneServes k) (.inl b) = false ∧
       fill false (x.firstDrone k) (.inl b) = false ∧
       fill 0 (x.hover k) (.inl b) = 0 ∧ fill 0 (x.position k) (.inl b) = 0) ∧
    (∀ z, (submitted p).feasible d (x,z) → z = features d x) ∧
    ∀ v, PlanGraph.Reachable (gold p) d x v ↔ PlanGraph.Reachable (submitted p) d x v :=
  ⟨fun _ => ⟨_, rfl,fun _ h => h⟩,
   fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,fun z => canonical d x z,(fullClaim p).2 d hd x⟩
end Original41
#check Original41.result
#print axioms Original41.result
#print axioms Original41.restore
#print axioms Original41.chart
