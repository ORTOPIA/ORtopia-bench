import Business
noncomputable section
open WholeReference Rail
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8200

namespace Resolution0360
variable {p : Parameter}

-- At an ordinary section any running time that can actually be selected
-- from the table by an allowed adjustment is an elapsed duration in seconds.
-- Unselected sentinels and the signed adjustment itself may be negative.
-- The turnaround is already constrained to [300,600] by the stated rows.
def durationData (d : Input p) : Prop :=
  ∀ (s : SectionIdx) (j : Train p), s ≠ 4 → ∀ u : ℝ, -30 ≤ u → u ≤ 30 →
    ∀ a, d.lower s a ≤ d.running s j + u + d.runNoise s j →
      0 ≤ d.running s j + u + d.runNoise s j

-- This is a disjunctive, data-only check. One may also allow a negative
-- first table sentinel whenever the adjustment range consists of durations.
theorem byTableOrRange (d : Input p)
    (source : ∀ (s : SectionIdx) (j : Train p), s ≠ 4 →
      (∀ a, 0 ≤ d.lower s a) ∨ 30 ≤ d.running s j + d.runNoise s j) :
    durationData d := by
  intro s j ordinary u lo _ a level
  rcases source s j ordinary with table|range
  · exact (table a).trans level
  · linarith

theorem actual (d : Input p) (source : durationData d) (x : State p)
    (t : timetable d x) (s : SectionIdx) (j : Train p) : 0 ≤ run d x s j := by
  by_cases h : s = 4
  · subst s
    exact le_trans (by norm_num : (0 : ℝ) ≤ 300) (t.2.2.1 j).1
  · have u := (t.2.1 s j).2
    exact source s j h _ u.1 u.2.1 _ u.2.2.1

def statement (p : Parameter) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { model p with accepts := fun d => (model p).accepts d ∧ durationData d }

-- No modification of a submission, observable, constraint or objective.
-- Negative controls, nonoptimal plans and all energy transfers are retained.
theorem allPairs (p : Parameter) :
    PlanGraph.Strict.AllFeasible (statement p) (_root_.submitted p) := by
  apply PlanGraph.Strict.allFeasible_iff.mpr
  refine ⟨rfl, ?_⟩
  intro d h
  apply Domain36.graph p d h.1
  intro x t s j
  have tr := actual d h.2 x t s j
  have stop := (t.2.2.2 s.castSucc j).2.2.1
  rw [(t.2.1 s j).1,depart]
  linarith

-- At unrestricted real-valued data this gives the exact scope: a failure
-- means that a submitted plan makes a following arrival strictly earlier.
theorem exactScope (p : Parameter) (d : Input p) :
    (∀ u v, PlanGraph.Reachable (model p) d u v ↔
            PlanGraph.Reachable (_root_.submitted p) d u v) ↔
    ∀ y, (_root_.submitted p).feasible d y →
      Domain37.forwardTime d ((_root_.submitted p).observe d y) := by
  constructor
  · intro h y hy
    exact ((Domain37.exactGraph p d _ _).mp ((h _ _).mpr ⟨y,hy,rfl,rfl⟩)).2
  · intro h u v
    rw [Domain37.exactGraph]
    refine and_iff_left_of_imp ?_
    rintro ⟨y,hy,rfl,_⟩
    exact h y hy

open Domain37 in
theorem negativeExample :
    run instance37 schedule 0 0 = -21 ∧
    schedule.arrive 1 0 - schedule.arrive 0 0 = -1 ∧
    ¬ durationData instance37 := by
  have a : run instance37 schedule 0 0 = -21 := by
    norm_num [run,instance37,schedule,nominal]
  refine ⟨a, ?_, ?_⟩
  · norm_num [schedule,origin]
  · intro h
    have r := actual instance37 h schedule dispatch 0 0
    linarith

end Resolution0360
end
#print axioms Resolution0360.byTableOrRange
#print axioms Resolution0360.actual
#print axioms Resolution0360.allPairs
#print axioms Resolution0360.exactScope
#print axioms Resolution0360.negativeExample
