import Business

set_option autoImplicit false
noncomputable section
namespace Resolution0028
open WholeReference PlanGraph Freight
variable {p : GParam}

-- Time and unreliability have a cost even for paths carrying zero units.
-- It suffices that the zero-wait charge and the marginal waiting charge
-- are nonnegative. Individual coefficient sign tests are not required.
def tariff (d : Input p) : Prop :=
  ∀ k, 0 ≤ d.timeValue k ∧ ∀ l,
    0 ≤ d.timeValue k * d.travel k l + d.reliabilityValue k * d.unreliable k l

theorem willingness (d : Input p) (h : R15.nonnegative d) : tariff d := by
  exact fun k => ⟨(h.1 k).1,fun l => add_nonneg
    (mul_nonneg (h.1 k).1 (h.2 k l).1) (mul_nonneg (h.1 k).2 (h.2 k l).2)⟩

theorem everyPath (d : Input p) (h : tariff d) (x : Plan p) :
    Business0028.nonnegativeCost d x := by
  intro k l
  have wait := mul_nonneg (h k).1 (total_nonneg d x k l)
  rw [mul_add,add_right_comm]
  exact add_nonneg ((h k).2 l) wait

def statement (p : GParam) :=
  { model p with accepts := fun d => (model p).accepts d ∧ tariff d }

theorem allPairs (p : GParam) :
    Strict.AllFeasible (statement p) (submitted p) := by
  apply Strict.allFeasible_iff.mpr
  refine ⟨rfl, ?_⟩
  intro d h x v
  exact ((Business0028.exactCriterion d h.1 x v).trans
    (and_iff_left (everyPath d h.2 x))).symm
end Resolution0028
end
#print axioms Resolution0028.willingness
#print axioms Resolution0028.everyPath
#print axioms Resolution0028.allPairs

