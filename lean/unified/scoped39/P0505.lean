/- Keep attainment separate from a uniform gap between infima. -/
namespace Scope39
open Scope31 WholeReference
theorem valid :
    (model par).accepts slots ∧ (model par).sense = .min ∧ (submitted par).sense = .min ∧
    (submitted par).feasible slots running ∧ (submitted par).value slots running = 0 ∧
    (∀ y, (model par).feasible slots y → 0 < (model par).value slots y) := by
  refine ⟨?_,rfl,rfl,allowed,?_,reserve⟩
  · norm_num [model,par,slots]
  · dsimp only [submitted]
    simp only [par,Fin.sum_univ_two]
    norm_num [slots,par,running,Fin.sum_univ_two]
end Scope39
#print axioms Scope39.valid
