import Repair
set_option autoImplicit false
namespace Business0455
theorem rawMismatch :
    ¬ ∀ p : GParam, PlanGraph.Strict.AllFeasible (WholeReference.model p) (submitted p) :=
  fun pairs => checkedClaim (fun p => PlanGraph.Strict.allFeasible_iff.mp (pairs p))
end Business0455
#print axioms Business0455.rawMismatch
#print axioms R15.result

-- BUSINESS EXTENSION
namespace Business0455
theorem menuMismatch :
    (WholeReference.model par).accepts data ∧
    (submitted par).feasible data offer ∧ offer.price 2 = -2 ∧
    ¬ ∃ x, (WholeReference.model par).feasible data x ∧ x.price 2 = offer.price 2 := by
  refine ⟨good,yes,by norm_num [offer],?_⟩
  rintro ⟨x,h,e⟩
  have nonneg := h.2.1 (2:ℝ)
  rw [e] at nonneg
  norm_num [offer] at nonneg
end Business0455
#print axioms Business0455.menuMismatch
