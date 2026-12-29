import Submission
import WholeReference
import PlanGraph

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

-- All dimensions are positive, with two prices and zero economic quantities.
private def testParam : WholeReference.Parameter :=
  ⟨1, 1, 1, 1, 1, 1, 2, 1, 1⟩

private def testInput : WholeReference.Input testParam where
  initialPlant := fun _ => false
  initialWarehouse := fun _ => false
  initialStock := fun _ _ => 0
  demand := fun _ _ _ _ _ => 0
  tariff := fun _ _ _ _ _ => 0
  manufacturingCost := fun _ _ _ _ _ => 0
  holdingCost := fun _ _ _ _ => 0
  frequency := fun _ _ _ _ _ => 1
  shortageCost := fun _ _ => 0
  transportCost := fun _ _ _ _ _ => 0
  optionCost := fun _ _ _ _ => 0
  operatingCost := fun _ _ => 0
  freightFactor := fun _ => 0
  freightLimit := fun _ _ _ => 0
  storageFactor := fun _ => 0
  space := fun _ _ _ => 0
  outputFactor := fun _ _ => 0
  outputLimit := fun _ _ _ => 0
  optionCapacity := fun _ _ _ _ => 0
  productionFactor := fun _ _ _ => 0
  usageLimit := fun _ _ _ _ => 0
  capacityFactor := fun _ _ => 0
  siteCapacity := fun _ _ => 0
  openingCost := fun _ _ => 0
  installCost := fun _ _ _ _ => 0
  budget := fun _ => 0
  interest := fun _ => 0

private def testPlan : WholeReference.Plan testParam where
  plantOpen := fun _ _ => false
  warehouseOpen := fun _ _ => false
  install := fun _ _ _ _ => false
  price := fun _ _ _ => ⟨1, by decide⟩
  ship := fun _ _ _ _ _ => 0
  stock := fun _ _ _ _ => 0
  unmet := fun _ _ _ _ => 0
  money := fun _ => 0

private theorem testAccepted :
    (WholeReference.model testParam).accepts testInput := by
  exact ⟨fun _ _ => le_refl (0 : ℝ),
    fun _ _ _ _ _ _ => (zero_lt_one : (0 : ℝ) < 1)⟩

private theorem testFeasible :
    WholeReference.feasible testInput testPlan := by
  simp [WholeReference.feasible, WholeReference.logistics,
    WholeReference.installed, WholeReference.production,
    WholeReference.incomingStock, WholeReference.capital,
    WholeReference.previous, WholeReference.bit, testInput, testPlan]

-- The submitted model forces price zero at year zero for every auxiliary lift.
private theorem testExcluded (v : ℝ) :
    ¬ PlanGraph.Reachable (submitted testParam) testInput testPlan v := by
  intro hr
  obtain ⟨y, hy, he, _⟩ := hr
  let m : WholeReference.Product testParam := ⟨0, by decide⟩
  let t : WholeReference.Year testParam := ⟨0, by decide⟩
  let s : WholeReference.Season testParam := ⟨0, by decide⟩
  have hz : ¬ (t.val > 0 ∧ s.val > 0) :=
    fun h => (Nat.lt_irrefl 0) h.1
  have hp := congrArg
    (fun q : WholeReference.Plan testParam => (q.price m t s).val) he
  have hbad : (1 : Nat) = 0 :=
    hp.symm.trans (hy.2.2.1 m t s hz)
  exact Nat.succ_ne_zero 0 hbad

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact PlanGraph.refOnly
    (a := WholeReference.model testParam)
    (b := submitted testParam)
    testInput testPlan testAccepted testFeasible
    (testExcluded ((WholeReference.model testParam).value testInput testPlan))
    (h testParam)

#print axioms verified
