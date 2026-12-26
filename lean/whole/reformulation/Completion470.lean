noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
open Classical WholeReference
attribute [local instance] Classical.propDecidable
namespace Completion470

variable {p : GParam}
abbrev Aux (p : GParam) := Scenario p → Pair p → ℝ

-- A sink has no outgoing time equation. Its waiting coordinate is
-- nonnegative, but is not part of either cost expression.
def restore (x : Plan p) (a : Aux p) : Plan p :=
  { x with waiting := fun s k i => if i = terminal then a s k else x.waiting s k i }

def completed (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw d := (submitted p).Raw d × Aux p
  accepts := (submitted p).accepts
  feasible d z := (submitted p).feasible d z.1 ∧ ∀ s k, 0 ≤ z.2 s k
  observe d z := restore ((submitted p).observe d z.1) z.2
  value d z := (submitted p).value d z.1
  sense := (submitted p).sense

def extend (x : Decision p) (a : Aux p) : Decision p :=
  { x with toPlan := restore x.toPlan a }

theorem fill (d : Input p) (x : Decision p) (hx : (model p).feasible d x)
    (a : Aux p) (ha : ∀ s k, 0 ≤ a s k) : (model p).feasible d (extend x a) := by
  refine ⟨hx.1,hx.2.1,?_,?_,hx.2.2.2.2⟩
  · intro s k i j hij
    simp only [timing,extend,restore,if_neg hij.1]
    exact hx.2.2.1 s k i j hij
  · intro s i
    have h := hx.2.2.2.1 s i
    refine ⟨h.1,h.2.1,?_⟩
    intro k
    have e := h.2.2 k
    refine ⟨e.1,e.2.1,e.2.2.1,?_,e.2.2.2.2⟩
    change 0 ≤ if i = terminal then a s k else x.waiting s k i
    split
    · exact ha s k
    · exact e.2.2.2.1

theorem total (p : GParam) (d : GInput p) (_hd : (model p).accepts d)
    (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) :
    ∃ a, (completed p).feasible d (y,a) :=
  ⟨fun _ _ => 0,hy,fun _ _ => le_rfl⟩

theorem recover (p : GParam) : PlanGraph.Equivalent (WholeReference.model p) (completed p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    let a : Aux p := fun s k => x.waiting s k terminal
    have ha : ∀ s k, 0 ≤ a s k := fun s k => ((hx.2.2.2.1 s terminal).2.2 k).2.2.2.1
    refine ⟨(Fleet31.upload d x,a),⟨Fleet31.forward hd x hx,ha⟩,?_,Fleet31.forwardCost hd x hx⟩
    change restore (Fleet31.project x.toPlan) a = x.toPlan
    have eq : (fun s k i => if i = terminal then a s k else (Fleet31.project x.toPlan).waiting s k i) =
        x.waiting := by
      funext s k i
      by_cases e : i = terminal
      · subst i
        exact if_pos rfl
      · simp [Fleet31.project,e]
    unfold restore
    rw [eq]
    rfl
  · rintro d hd ⟨y,a⟩ ⟨hy,ha⟩
    exact ⟨extend (Fleet31.download d y) a,fill d _ (Fleet31.backward hd y hy) _ ha,
      rfl,Fleet31.backwardCost hd y hy⟩

end Completion470
end
#print axioms Completion470.total
#print axioms Completion470.recover
