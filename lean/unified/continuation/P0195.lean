import Submission
import WholeReference
import PlanGraph

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open scoped BigOperators

noncomputable section

namespace Counterexample

open WholeReference

private abbrev dims : Parameter := ⟨1, 1, 1, 1⟩

-- One confirmed train carries one order boarding at its sole stop.
private def data : Input dims where
  kind := fun _ => .confirmed
  route := fun _ => Finset.univ
  first := fun _ => (0 : Fin 1)
  probability := fun _ => 1
  demand := fun _ _ => 1
  board := fun _ _ => true
  alight := fun _ _ => false
  transition := fun _ _ _ => 0
  handling := fun _ _ => 1
  residual := fun _ _ => 0
  confirmedCap := 1
  compartmentCap := 1
  cargoCap := 1
  maxReserve := 1
  reserveCost := fun _ => 0
  cargoCost := fun _ => 0
  revenue := fun _ => 1
  delay := fun _ _ => 0
  rejection := fun _ => 0

private def shipment : Plan dims where
  reserve := fun _ => 0
  enabled := fun _ => false
  dispatch := fun _ => false
  assign := fun _ _ _ => 1
  reject := fun _ _ => 0
  aboard := fun _ _ _ => 1

private theorem valid : legal data := by
  refine ⟨fun k => Finset.mem_univ _, fun w => zero_le_one, ?_⟩
  change (∑ _ : Fin 1, (1 : ℝ)) = 1
  simp [Finset.sum_const]

private theorem shipmentFeasible : feasible data shipment := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp [data, shipment]
  · intro k hk
    rfl
  · intro w i
    change (∑ _ : Fin 1, (1 : Nat)) + 0 = 1
    simp [Finset.sum_const]
  · intro w k hk
    change (∑ _ : Fin 1, ((1 : Nat) : ℝ)) ≤ 1
    simp [Finset.sum_const]
  · intro w k hk
    change TrainKind.confirmed = TrainKind.reservable at hk
    cases hk
  · intro w k
    change ((1 : Nat) : ℝ) =
      ∑ _ : Fin 1, bit true * ((1 : Nat) : ℝ)
    simp [bit, Finset.sum_const]
  · intro w k s hs hne
    have heq : s = data.first k :=
      Subsingleton.elim (α := Fin 1) s (data.first k)
    exact False.elim (hne heq)
  · intro w k s hs
    exact False.elim (hs (Finset.mem_univ s))
  · intro w k s hk hs
    change TrainKind.confirmed = TrainKind.cargo at hk
    cases hk
  · intro w k s
    change (∑ _ : Fin 1,
      (bit true + bit false) * ((1 : Nat) : ℝ)) ≤ 1
    simp [bit, Finset.sum_const]

-- The submitted constraints force every noncargo train's aboard count to zero.
private theorem discrepancy :
    ¬ PlanGraph.Equivalent (model dims) (submitted dims) := by
  refine PlanGraph.refOnly (a := model dims) (b := submitted dims)
    data shipment valid shipmentFeasible ?_
  rintro ⟨y, hy, hp, hv⟩
  change y = shipment at hp
  subst y
  let j : Fin 1 := 0
  have hnc : data.kind j ≠ TrainKind.cargo := by
    change TrainKind.confirmed ≠ TrainKind.cargo
    intro h
    cases h
  have hz := hy.2.1 j j j (fun h => hnc h.1)
  change (1 : Nat) = 0 at hz
  exact Nat.one_ne_zero hz

end Counterexample

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact Counterexample.discrepancy (h Counterexample.dims)

#print axioms verified
