import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open Traffic
-- The two flags are calculated from the observed world, not independent inputs.
def prepare (d : GInput p) : GInput p := {d with
  targets := fun v => if d.cav v then d.targets v else {d.lane v}
  preSafe := fun v a => decide (safe d v a 0)
  preSpeed := fun v _ => decide (d.speed v ≥ d.changeSpeed)}
def valid (d : GInput p) : Prop :=
  (model p).accepts (prepare d) ∧ 0 ≤ d.minGreen ∧
  (∀ v, d.cav v = true → ∀ j ∈ d.targets v, 1 ≤ j ∧ j ≤ d.lanes (d.road v)) ∧
  (∀ g v, v ∈ d.gapLeft g → d.road v = d.gapRoad g ∧ d.lane v = d.gapLane g + 1) ∧
  (∀ g v, v ∈ d.gapRight g → d.road v = d.gapRoad g ∧ d.lane v = d.gapLane g - 1)
lemma derived (d : GInput p) (h : valid d) : coherent (prepare d) := by
  have pos := h.1.2.2.2.2.2.2.2.2
  have lane (v : Car p) : 1 ≤ d.lane v ∧ d.lane v ≤ d.lanes (d.road v) := (pos v).2
  refine ⟨h.2.1,?_,?_,?_,?_⟩
  · intro v
    refine ⟨(pos v).1,?_⟩
    intro j hj
    by_cases a : d.cav v = true
    · exact h.2.2.1 v a j (by simpa [prepare,a] using hj)
    · have eq : j = d.lane v := by simpa [prepare,a] using hj
      exact eq.symm ▸ lane v
  · intro v a _
    change (decide (safe d v a 0) = true ↔ safe d v a 0) ∧
      (decide (d.speed v ≥ d.changeSpeed) = true ↔ d.speed v ≥ d.changeSpeed)
    simp
  · intro g v hv
    obtain ⟨r,b⟩ := h.2.2.2.1 g v hv
    refine ⟨r,b,?_⟩
    change d.gapLane g ≠ d.lanes (d.gapRoad g)
    have q := (lane v).2
    rw [r] at q; omega
  · intro g v hv
    obtain ⟨r,b⟩ := h.2.2.2.2 g v hv
    refine ⟨r,b,?_⟩
    change d.gapLane g ≠ 1
    have q := (lane v).1
    omega
def baseline (p : GParam) := {model p with
  accepts := valid
  feasible := fun d x => (model p).feasible (prepare d) x
  value := fun d x => (model p).value (prepare d) x}
def entry (p : GParam) := {submitted p with
  feasible := fun d x => (submitted p).feasible (sides (prepare d)) x
  value := fun d x => (submitted p).value (sides (prepare d)) x}
theorem result (p : GParam) : PlanGraph.Equivalent (baseline p) (entry p) ∧
    ∀ d : GInput p, sides (sides d) = d := by
  refine ⟨⟨rfl,?_⟩,fun _ => rfl⟩
  intro d hd x v
  exact (Traffic.fullClaim p).2 (prepare d) ⟨hd.1,derived d hd⟩ x v
end R15
end
#check R15.result
#print axioms R15.result
