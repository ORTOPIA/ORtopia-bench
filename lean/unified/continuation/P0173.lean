import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

noncomputable section

-- One depot site, no terminals, trips or chargers, and one time slot.
private def dims173 : WholeReference.Parameter :=
  ⟨0, 0, 0, 1, 0⟩

private def input173 : WholeReference.Input dims173 where
  beginTrip := fun _ => 0
  endTrip := fun _ => 0
  deadhead := fun _ _ => 0
  depotTravel := fun _ => 0
  originStation := fun i => Fin.elim0 i
  site := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  depotSite := ⟨0, Nat.zero_lt_succ 0⟩
  leaves := ∅
  battery := 0
  minSoc := 0
  maxSoc := 0
  fromDepotEnergy := fun _ => 0
  toDepotEnergy := fun _ => 0
  driveEnergy := fun _ => 0
  deadEnergy := fun _ _ => 0
  chargerPower := fun _ => 0
  terminalLimit := fun _ => 0
  depotLimit := 0
  busPower := 0
  pvMax := fun _ => 0
  storageMax := fun _ => 0
  weather := fun _ _ _ => 0
  buyMax := fun _ => 0
  gridLimit := fun _ => 0
  chargeEfficiency := 1
  dischargeEfficiency := 1
  reactiveLimit := fun _ => 0
  background := fun _ _ => 0
  resistance := fun _ => 0
  reactance := fun _ => 0
  presentValue := 0
  busCost := 0
  plugCost := fun _ => 0
  pvCost := fun _ => 0
  storeCost := fun _ => 0
  tariff := fun _ _ => 0

private def plan173 : WholeReference.Plan dims173 where
  follow := fun _ _ => false
  first := fun _ => false
  last := fun _ => false
  soc := fun _ => 0
  depotSoc := fun _ => 0
  enabled := fun _ => false
  plugs := fun _ _ => 0
  depotPlugs := fun _ => 0
  connected := fun _ _ _ => false
  power := fun _ _ _ => 0
  depotConnected := fun _ _ _ => false
  depotPower := fun _ _ _ => 0
  energySite := fun _ => false
  photovoltaic := fun _ => 0
  storage := fun _ => 0
  energy := fun _ _ _ => ⟨0, 0, 0, 0, 0, false⟩
  reactive := fun _ _ => 0

private theorem feasible173 : WholeReference.feasible input173 plan173 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  · refine ⟨fun k => Fin.elim0 k, ?_, fun n => Fin.elim0 n⟩
    simp [input173, plan173]
  · intro s
    simp [input173, plan173, WholeReference.bit]
  · intro s w t
    simp [WholeReference.energyOk, WholeReference.siteLoad,
      WholeReference.terminalLoad, input173, plan173, WholeReference.bit]

end

-- The reference admits the zero plan, but every submitted lift requires a terminal at the depot site.
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  refine PlanGraph.refOnly (a := WholeReference.model dims173)
    (b := submitted dims173) input173 plan173 ?_ feasible173 ?_ (h dims173)
  · change (0 : ℝ) < 1
    exact zero_lt_one
  · rintro ⟨y, hy, _, _⟩
    have hchargers := hy.2.2.2.2.2.2.2.2
    have hsite := hchargers.2.2.2.1 input173.depotSite
    obtain ⟨n, _⟩ := hsite
    exact Fin.elim0 n

#print axioms verified
