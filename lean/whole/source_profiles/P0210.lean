/- Both versions are evaluated against the very same frozen term. -/
namespace FixedDispatch.Version
open WholeReference PlanGraph
inductive Edition | delivered | current
noncomputable def reference (v : Edition) (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  match v with
  | .delivered => refGraph p
  | .current => model p

theorem classify (v : Edition) :
    (∀ p, Equivalent (reference v p) (submitted p)) ↔ v = .delivered := by
  cases v with
  | delivered => exact ⟨fun _ => rfl,fun _ => operational⟩
  | current => exact ⟨fun h => (separation h).elim,fun h => by cases h⟩

theorem currentGap : ¬ ∀ p, Equivalent (reference .current p) (submitted p) :=
  (classify .current).not.mpr (by intro h; cases h)
end FixedDispatch.Version
#print axioms FixedDispatch.Version.classify
#print axioms FixedDispatch.Version.currentGap
