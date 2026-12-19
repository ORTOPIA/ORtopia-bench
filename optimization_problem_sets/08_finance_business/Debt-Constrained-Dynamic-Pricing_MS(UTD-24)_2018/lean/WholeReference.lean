import SelectedModel

namespace WholeReference
/- The final sale has exactly the same stock and debt transition as preceding
periods. The initial positive-inventory subfamily belongs to either convention
for the printed natural numbers. A zero stock during operation is allowed. -/
open scoped ENNReal
abbrev Parameter := DebtPricingScopes.Parameter
abbrev Input (p : Parameter) := DebtPricingScopes.Input p
abbrev Plan (p : Parameter) := DebtPricingScopes.Policy p
abbrev Value (_ : Parameter) := ℝ≥0∞
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  let base := DebtPricingScopes.model .finalSale p
  { base with accepts := fun d => base.accepts d ∧ 0<d.units ∧ 0≤d.debt }
end WholeReference
