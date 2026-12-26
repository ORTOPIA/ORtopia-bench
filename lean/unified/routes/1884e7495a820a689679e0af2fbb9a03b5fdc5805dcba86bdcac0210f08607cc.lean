import Proof
-- status: decoder
-- scope: 原历史标量按空闲终点和驻站位置读取。等候上限若无任何群组则截为非负，不影响安排或成本。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Shuttle
def clean {p : GParam} (x : GPlan p) : GPlan p := {x with waitBound := max 0 x.waitBound}
def answer (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan p
  accepts := fun d => (submitted p).accepts (historyMap d)
  feasible := fun d x => (submitted p).feasible (historyMap d) x
  observe := fun _ x => clean x
  value := fun d x => (submitted p).value (historyMap d) x
  sense := (submitted p).sense
theorem fixed {p : GParam} (x : GPlan p) (h : 0 ≤ x.waitBound) : clean x=x := by
  simp [clean,max_eq_right h]
theorem fixFeas {p : GParam} (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
    (submitted p).feasible d (clean x) := by
  by_cases e : Nonempty (Group p)
  · obtain ⟨g⟩ := e
    rw [fixed x ((h.2.2.1 g).2.2.1)]
    exact h
  · have he : IsEmpty (Group p) := not_nonempty_iff.mp e
    exact ⟨h.1,h.2.1,fun g => isEmptyElim g,h.2.2.2⟩
theorem R14 : ∀ p : GParam, PlanGraph.Equivalent (model p) (answer p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,((before d x).mp h).2,fixed x h.1,rfl⟩
  · exact fun d _ x h => ⟨clean x,(before d _).mpr ⟨le_max_left _ _,fixFeas _ x h⟩,rfl,rfl⟩
end
#print axioms R14
#check R14

