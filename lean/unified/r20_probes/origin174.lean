import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
/- The public graph includes the clock at the artificial origin. The
   operational comparison in R20Probe separately permits normalizing it. -/
namespace Origin174
open WholeReference
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def p : Parameter := ⟨1,0,0,0,0⟩
def data : Input p where
  maxOrders := 1
  demand := fun _ _ => 0
  stock := fun _ _ => 0
  weight := fun _ => 1
  volume := fun _ => 1
  weightMax := 1
  volumeMax := 1
  robotWalk := fun _ _ _ => 0
  pickerWalk := fun _ _ _ => 0
  firstRobotWalk := fun _ _ => 0
  firstPickerWalk := fun _ _ => 0
  handling := 1
  pathM := 2
  serviceOrderM := 2
  robotWalkM := fun _ _ _ => 2
  pickerWalkM := fun _ _ _ => 2
  startM := fun _ => 2
  serviceM := fun _ _ _ => 2
  interchangeableRobots := fun _ _ => false
  interchangeablePickers := fun _ _ => false

def direct : Path 0 where
  arc := fun i j => decide (i = first 0 ∧ j = last 0)
  order := fun i => i.val
def unitRobot : Robot p := ⟨0,by decide⟩
def x : Plan p where
  assignment := fun _ => unitRobot
  robotVisits := fun _ _ => false
  pickerVisits := fun _ _ => false
  quantity := fun _ _ _ => 0
  item := fun _ _ _ => false
  robotPath := fun _ => direct
  pickerPath := fun _ => direct
  queue := fun _ => ⟨fun _ _ => false, fun _ => 0⟩
  robotArrival := fun _ _ => 1
  pickerArrival := fun _ _ => 0
  pickStart := fun _ _ => 0

theorem route (visit : Fin 0 → Bool) : pathOk direct visit 2 := by
  refine ⟨rfl, ?_, ?_, ?_, fun i => Fin.elim0 i, ?_⟩
  · change (∑ j : Fin 2, bit (direct.arc (first 0) j)) = 1
    norm_num [Fin.sum_univ_two, direct, bit, first, last]
  · change (∑ i : Fin 2, bit (direct.arc i (last 0))) = 1
    norm_num [Fin.sum_univ_two, direct, bit, first, last]
  · intro i
    have diff : last 0 ≠ first 0 := by decide
    simp [direct,diff]
    exact ⟨fun h => ne_of_eq_of_ne h diff.symm, fun _ => diff.symm⟩
  · intro i j _ hi hj
    have only : ∀ i j : Node 0, i ≠ last 0 → j ≠ first 0 → i = first 0 ∧ j = last 0 := by decide
    obtain ⟨ti,tj⟩ := only i j hi hj
    subst i
    subst j
    norm_num [direct,bit,first,last]

theorem standard : (model p).accepts data ∧ PlanGraph.Reachable (model p) data x 1 := by
  refine ⟨?_, ⟨(x,1), ?_, rfl, rfl⟩⟩
  · norm_num [model, data, p]
  · refine ⟨?_, ?_, fun _ => route _, fun _ => route _, fun s => Fin.elim0 s,
             fun _ => le_rfl, unitRobot, rfl⟩
    · norm_num [assignmentOk,x,data,Order,Product,Robot,Picker,Shelf,p]
      intro r
      split <;> norm_num [Order,p]
    · refine ⟨?_, fun a => Fin.elim0 a, fun _ s => Fin.elim0 s, fun a => Fin.elim0 a,
        fun _ s => Fin.elim0 s, fun _ s => Fin.elim0 s, fun _ _ s => Fin.elim0 s⟩
      norm_num [x,data]

theorem notSubmitted : ¬PlanGraph.Reachable (submitted p) data x 1 := by
  rintro ⟨z,h,observe,_⟩
  change z = x at observe
  subst z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ra,_⟩ := h
  have clock := ra unitRobot (first p.shelves)
  norm_num [first,x] at clock

theorem different : ¬ (∀ q, PlanGraph.Equivalent (model q) (submitted q)) := by
  intro h
  exact notSubmitted (((h p).2 data standard.1 x 1).mp standard.2)

end
end Origin174
#print axioms Origin174.standard
#print axioms Origin174.notSubmitted
#print axioms Origin174.different
