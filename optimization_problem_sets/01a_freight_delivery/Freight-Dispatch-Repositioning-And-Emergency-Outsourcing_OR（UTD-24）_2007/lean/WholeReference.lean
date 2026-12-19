import SelectedModel

namespace WholeReference
/- The submission description explicitly supplies terminal slopes. Restrict
this binding to finite costs in every movement mode, so no multiplication of
zero by infinity is required. The two inputs check both (11)–(17), including
nonoptimal feasible decisions and their scores, and the full induced policy. -/
abbrev Parameter := FleetContinuationScopes.Parameter
abbrev Stage (p : Parameter) := FleetContinuationScopes.StageInput p
abbrev Horizon (p : Parameter) := FleetContinuationScopes.Input p
abbrev Input (p : Parameter) := Sum (Stage p) (Horizon p)
abbrev DispatchRule (p : Parameter) :=
  Nat → FleetContinuationScopes.State p → FleetContinuationScopes.Demand p →
    FleetContinuationScopes.I p → FleetContinuationScopes.I p → FleetContinuationScopes.Mode p → Nat
abbrev Plan (p : Parameter) := Sum (FleetContinuationScopes.Decision p) (DispatchRule p)
abbrev Value (_ : Parameter) := WithTop ℝ

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  let stage := FleetContinuationScopes.stageModel .supplied p
  let horizon := FleetContinuationScopes.model .supplied p
  { Raw := fun d => match d with
      | .inl z => stage.Raw z
      | .inr z => horizon.Raw z
    accepts := fun d => match d with
      | .inl z => stage.accepts z ∧ ∀ l, z.data.allowed l = true
      | .inr z => horizon.accepts z ∧ ∀ l, z.allowed l = true
    feasible := fun d => match d with
      | .inl z => stage.feasible z
      | .inr z => horizon.feasible z
    observe := fun d => match d with
      | .inl z => fun x => .inl (stage.observe z x)
      | .inr z => fun x => .inr (horizon.observe z x)
    value := fun d => match d with
      | .inl z => stage.value z
      | .inr z => fun x => ((horizon.value z x : ℝ) : WithTop ℝ)
    sense := .min }
end WholeReference
