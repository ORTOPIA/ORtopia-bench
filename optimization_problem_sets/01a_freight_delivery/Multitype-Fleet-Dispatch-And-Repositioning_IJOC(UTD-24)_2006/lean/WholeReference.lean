import SelectedModel

namespace WholeReference
/- Finite-support instance family, rolling arrival window including the last
dispatch and zero carry outside the previous window. Every positive initial
arrival is reachable from a pre-horizon departure. -/
abbrev Parameter := FleetArrivalScopes.Parameter
abbrev Input (p : Parameter) := FleetArrivalScopes.Input p
abbrev Plan (p : Parameter) := FleetArrivalScopes.Plan p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  let base := FleetArrivalScopes.model .rolling p
  { base with accepts := fun d => base.accepts d ∧
      0<p.locations ∧ 0<p.types ∧ 0<p.customers ∧
      (∀ j k n, 0<d.initial j k n → ∃ i, n.val+1≤d.travel i j) ∧
      ∀ t, t<p.periods →
       {v | 0<d.mass t v}.Finite ∧
       ∀ v, 0<d.mass t v → ∃ a b : Nat, 0<a ∧ 0<b ∧ d.mass t v=(a : ℝ)/b }
end WholeReference
