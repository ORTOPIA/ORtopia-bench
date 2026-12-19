import SelectedModel

namespace WholeReference
abbrev Parameter := RenewalMaintenance.Parameter
abbrev Input (p : Parameter) := RenewalMaintenance.Input p
abbrev Plan (p : Parameter) := RenewalMaintenance.Plan p
abbrev Value (_ : Parameter) := RenewalMaintenance.Value
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := RenewalMaintenance.model p
end WholeReference
