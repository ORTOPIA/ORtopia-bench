import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open FleetContinuationScopes Dispatch
lemma nullCalls (d : FleetContinuationScopes.Input p) (f g : MapRule p) (w : Forecast p)
    (same : ∀ t s v, d.mass t s v ≠ 0 → f t s v = g t s v)
    (n t : ℕ) (s : State p) : certificate d f w n t s ↔ certificate d g w n t s := by
  induction n generalizing t s with
  | zero => simp [certificate]
  | succ n ih =>
    rw [certificate,certificate]
    apply and_congr
    · refine forall_congr' (fun v => forall_congr' (fun hv => ?_))
      rw [same _ _ _ hv.ne',ih]
    · have z : (∑' v, d.mass t s v * (actual d t (f t s v) + w (t+1) (arrived (f t s v)))) =
          ∑' v, d.mass t s v * (actual d t (g t s v) + w (t+1) (arrived (g t s v))) := by
        apply tsum_congr
        intro v
        by_cases h : d.mass t s v = 0
        · simp [h]
        · rw [same _ _ _ h]
      rw [z]
theorem result (p : GParam) : PlanGraph.Equivalent (WholeReference.model p) (faithful p) ∧
    ∀ (d : FleetContinuationScopes.Input p) (f g : MapRule p) (w : Forecast p),
      (∀ t s v, d.mass t s v ≠ 0 → f t s v = g t s v) →
      ((faithful p).feasible (.inr d) (.inr f,w) ↔ (faithful p).feasible (.inr d) (.inr g,w)) := by
  refine ⟨effective p,?_⟩
  intro d f g w h
  change (∃ a, Sum.inr (α:=Decision p) f = Sum.inr a ∧ certificate d a w p.periods 0 d.initial) ↔
    (∃ a, Sum.inr (α:=Decision p) g = Sum.inr a ∧ certificate d a w p.periods 0 d.initial)
  simpa only [Sum.inr.injEq,exists_eq_left'] using nullCalls d f g w h p.periods 0 d.initial
end R15
end
#check R15.result
#print axioms R15.result
