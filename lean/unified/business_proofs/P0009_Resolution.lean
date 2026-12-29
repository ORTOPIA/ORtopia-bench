import Business

set_option autoImplicit false
noncomputable section
namespace Resolution0009
open WholeReference PlanGraph Rescue
variable {p : GParam}

-- At a node the agency pays charges. These are expenses, not receipts.
-- Only the incurred operating bill matters. No lower bound is imposed
-- on any decision, on a cost-to-go variable, or on an individual tariff.
def charges (d : GInput p) : Prop :=
  ∀ x, (model p).feasible d x → ∀ n, 0 ≤ cost d x n

theorem ordinaryFees (d : GInput p) (h : fees d) : charges d :=
  fun x hx => nonneg d h x hx

def statement (p : GParam) :=
  { model p with accepts := fun d => (model p).accepts d ∧ charges d }

theorem allPairs (p : GParam) :
    Strict.AllFeasible (statement p) (submitted p) := by
  apply Strict.allFeasible_iff.mpr
  refine ⟨rfl, ?_⟩
  intro d h x v
  have ok := (Business0009.exactCriterion d h.1).mpr
    (fun y hy => total_pos d h.1 y (h.2 y hy) (p.descendants + 1))
  exact ok x v

-- A subsidy is a different interpretation. The old witness has a negative
-- bill already at the root, before summing future charges.
theorem creditNotCharge : ¬ charges (Domain37.instance9 1) := by
  intro h
  have bad := h (Domain37.ship true) (Domain37.feasible 1 true) 0
  norm_num [cost,Domain37.instance9,Domain37.ship,Domain37.scenario,
    I,J,L,Fin.sum_univ_one,flag] at bad
end Resolution0009
end
#print axioms Resolution0009.ordinaryFees
#print axioms Resolution0009.creditNotCharge
#print axioms Resolution0009.allPairs

