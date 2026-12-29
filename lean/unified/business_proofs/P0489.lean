import Controller
import Repair
set_option autoImplicit false
namespace Business0489
theorem rawMismatch :
    ¬ ∀ p : GParam, PlanGraph.Strict.AllFeasible (WholeReference.model p) (submitted p) :=
  fun pairs => checkedClaim (fun p => PlanGraph.Strict.allFeasible_iff.mp (pairs p))
end Business0489
#print axioms Business0489.rawMismatch
#print axioms R15.result

-- BUSINESS EXTENSION
noncomputable section
namespace Business0489
open WholeReference Water Spring MeasureTheory
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
def actions (d : Data) (x y : Policy) : Prop :=
  ∀ w : Path, (∀ n, 0 ≤ w n) → ∀ n,
    stock d x w n = stock d y w n ∧ act x w n = act y w n
theorem allPairs (d : Data) (hd : valid d) :
    (gold ()).sense = (submitted ()).sense ∧
    (∀ x, original d x → ∃ y, (submitted ()).feasible d y ∧ actions d x y.1 ∧
      originalCost d x = (submitted ()).value d y) ∧
    (∀ y, (submitted ()).feasible d y → original d y.1 ∧
      originalCost d y.1 = (submitted ()).value d y) := by
  refine ⟨rfl,?_,?_⟩
  · intro x hx
    refine ⟨encode d (clean x),encodeFeasible hx,?_,?_⟩
    · intro w hw n
      have b := cleanPath d x w hw n
      exact ⟨b.1.symm,b.2.symm⟩
    · rw [Spring.value hd, ← (toGold hd hx).2]
      apply lintegral_congr_ae
      filter_upwards [positive hd] with w hw
      apply tsum_congr
      intro n
      change _ = ENNReal.ofReal (d.discount ^ n * stage d (clean x) w n)
      unfold stage
      rw [(cleanPath d x w hw n).1,(cleanPath d x w hw n).2]
  · intro y hy
    have hx : original d y.1 := by
      refine ⟨actionM y hy,?_⟩
      intro w hw n
      have a := hy.2.2.2.2.1 w hw n
      have b := hy.2.2.2.2.2.2 w hw n
      change (history d y.1 w n).2 ≤ d.gapLimit ∧
        ((history d y.1 w n).2 = d.gapLimit → (act y.1 w n).1 = true) at b
      have cap : (act y.1 w n).2 ≤ d.capacity - water (history d y.1 w n) (act y.1 w n) := a.2.1
      rw [Spring.same] at cap b
      refine ⟨⟨?_,b.1⟩,a.1,cap,(lt_or_eq_of_le b.1).imp_right b.2⟩
      cases n with
      | zero => exact hd.2.2.2.2.2.2.1
      | succ n => rw [stockStep];exact le_max_right _ _
    exact ⟨hx,(toGold hd hx).2.symm.trans (Spring.value hd y).symm⟩
end Business0489
end
#print axioms Business0489.allPairs
