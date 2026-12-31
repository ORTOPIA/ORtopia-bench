import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- The constant-order benchmark has a cap. Feasibility in the finite-horizon
   optimization task instead requires nonanticipation (statement and equations
   1--5). An order is observed at placement, even in the last period.
   Use capacity supply with a point law, so no extension of the noise or
   inversion of a censored observation is necessary. -/
namespace OrderPolicy
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

private abbrev gold := WholeReference.model

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open scoped BigOperators

private abbrev stagePoint : WholeReference.Parameter := ⟨1, 0, 1⟩

private def stageData : WholeReference.Input stagePoint where
  task := .optimize
  demand := fun _ => 2
  capacity := fun _ => 1
  mass := fun _ => 1
  upper := 1
  holding := 1
  lost := 1
  epochConstant := 1
  burn := 2
  epochLength := fun _ => 3

private def stagePolicy : WholeReference.Plan stagePoint := fun _ => 2

private def stageOpening : WholeReference.Observation stagePoint :=
  ⟨0, fun _ => 0, 0⟩

private theorem observedOrder :
    (gold stagePoint).observe stageData stagePolicy [stageOpening] = 2 := by
  have reachable : ∃ os : List (WholeReference.O stagePoint),
      0 < os.length ∧ os.length ≤ WholeReference.horizon stagePoint ∧
      [stageOpening] = WholeReference.trace stageData stagePolicy os [] 0 (fun _ => 0) := by
    refine ⟨[0], by decide, by decide, ?_⟩
    norm_num [WholeReference.trace, stageData, stageOpening]
  dsimp only [gold, WholeReference.model]
  rw [if_pos reachable] <;> rfl


-- Every constant order leaves zero inventory starting at zero, by induction
-- on the deterministic benchmark recursion. With h=b=1 its pseudo-cost is
-- minus the delivered amount. The order 1 attains the lower bound -1 even
-- without restricting the domain of the comparison orders.
private def inventory (q : ℝ) : Nat → ℝ
  | 0 => 0
  | n+1 => max 0 (inventory q n + min q 1 - 2)

theorem emptyStock (q : ℝ) (n : Nat) : inventory q n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inventory, ih, max_eq_left]
    linarith [min_le_right q (1 : ℝ)]

theorem admissibleBound :
    stageData.upper = 1 ∧
    min stageData.upper (stageData.capacity 0) < stageData.demand 0 ∧
    ∀ q : ℝ, ∀ n : Nat, inventory 1 n - min 1 1 ≤ inventory q n - min q 1 := by
  refine ⟨rfl, by norm_num [stageData], ?_⟩
  intro q n
  rw [emptyStock, emptyStock, min_self]
  exact sub_le_sub_left (min_le_right q 1) 0

-- Rule out every private lift, with no objective or sign assumption on the
-- submitted model. Even an alternative choice of auxiliary variables cannot
-- produce an order of 2 at the actual opening history.
private theorem missing :
    ¬ ∃ y, (submitted stagePoint).feasible stageData y ∧
      (submitted stagePoint).observe stageData y [stageOpening] = 2 := by
  rintro ⟨y, hy, chosen⟩
  dsimp only [submitted] at chosen hy
  have path := hy.2.2.1 (fun _ => 0)
  obtain ⟨hist, initial, empty, steps⟩ := path
  have one := steps 0 (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, upper,
          ⟨obs, opening, receipt, pipe, appendObs, matchesOrder⟩, _⟩ := one
  have zeroOpen : obs.opening = 0 := opening.trans initial
  have zeroReceipt : obs.receipt = 0 := by
    simpa [stageData, stagePoint, Fin.sum_univ_succ, Fin.sum_univ_zero,
           min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] using receipt
  have zeroPipe : obs.pipeline = fun _ => 0 := by
    funext j
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    subst j
    simpa [stagePoint, WholeReference.lead] using pipe (0 : Fin 1)
  have same : obs = stageOpening := by
    cases obs
    simp only [stageOpening, WholeReference.Observation.mk.injEq]
    exact ⟨zeroOpen, zeroPipe, zeroReceipt⟩
  have firstHistory : hist 1 = [stageOpening] := by
    simpa [empty, same] using appendObs
  rw [matchesOrder, firstHistory, chosen] at upper
  norm_num [stageData] at upper

theorem missingOrder :
    (gold stagePoint).accepts stageData ∧
    (gold stagePoint).feasible stageData stagePolicy ∧
    (∀ h, stagePolicy h = 2) ∧
    (gold stagePoint).observe stageData stagePolicy [stageOpening] = 2 ∧
    ¬ ∃ y, (submitted stagePoint).feasible stageData y ∧
      (submitted stagePoint).observe stageData y [stageOpening] = 2 := by
  refine ⟨?_, ?_, fun _ => rfl, observedOrder, missing⟩
  · norm_num [gold, WholeReference.model, stageData, stagePoint, WholeReference.O,
              Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  · simp [gold, WholeReference.model, stageData]

end
end OrderPolicy
#print axioms OrderPolicy.emptyStock
#print axioms OrderPolicy.admissibleBound
#print axioms OrderPolicy.missingOrder
