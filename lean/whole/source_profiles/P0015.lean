/- Both versions are evaluated against the very same frozen term. -/
namespace MasterRoutes.Version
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
end MasterRoutes.Version
#print axioms MasterRoutes.Version.classify
#print axioms MasterRoutes.Version.currentGap
