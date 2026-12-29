import Business

set_option autoImplicit false
noncomputable section
namespace Resolution0027
open WholeReference PlanGraph
variable {p : GParam}

-- The cases in (15) specify one integer net flow at each node. Do not
-- allow a branch priority or add the two right-hand sides at a collision.
def balanceTable (d : GInput p) : Prop :=
  ∃ b : Trip p → N p → ℤ, ∀ r i,
    (i = d.origin r → b r i = 1) ∧
    (i = d.dest r → b r i = -1) ∧
    (i ≠ d.origin r → i ≠ d.dest r → b r i = 0)

theorem table_iff (d : GInput p) :
    balanceTable d ↔ Domain36.definedBalance d := by
  constructor
  · rintro ⟨b,h⟩ r
    exact ⟨b r,(h r _).1 rfl,(h r _).2.1 rfl⟩
  · intro h
    refine ⟨fun r i => if i = d.origin r then 1 else if i = d.dest r then -1 else 0,?_⟩
    intro r i
    refine ⟨fun e => if_pos e, ?_, fun eo ed => by simp [eo,ed]⟩
    rintro rfl
    simp [((Domain36.defined_iff d).mp h r).symm]

def statement (p : GParam) :=
  { model p with accepts := fun d => (model p).accepts d ∧ balanceTable d }

theorem allPairs (p : GParam) :
    Strict.AllFeasible (statement p) (submitted p) := by
  apply Strict.allFeasible_iff.mpr
  exact ⟨rfl,fun d h => Domain36.graph p d h.1 ((table_iff d).mp h.2)⟩
end Resolution0027
end
#print axioms Resolution0027.table_iff
#print axioms Resolution0027.allPairs

