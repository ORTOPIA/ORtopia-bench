import SelectedModel

namespace WholeReference
/- Numbered control (6), with integer seat capacities, uniform positive fares,
the actual conditional probability law, and the additional pre-decision
observations through the published last known period. -/
abbrev Parameter := AdaptedBookingScopes.Parameter
abbrev Input (p : Parameter) := AdaptedBookingScopes.Input p
abbrev Plan (p : Parameter) := AdaptedBookingScopes.Rule p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  let base := AdaptedBookingScopes.model .printedHorizon .probabilityLaw .uniformDescription p
  { base with accepts := fun d => base.accepts d ∧ 0<p.legs ∧ 0<p.itineraries }
end WholeReference
