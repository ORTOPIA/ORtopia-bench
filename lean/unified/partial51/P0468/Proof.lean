import Clock
import Static
open MeasureTheory LearningQueues.JointInput
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Joint468
variable {S : Type} [MeasurableSpace S]
abbrev Env (S : Type) [MeasurableSpace S] :=
  WholeReference.Environment (q468_parameter S) q468_data
abbrev SubmissionModel (S : Type) [MeasurableSpace S] :=
  ModelJudge.Model (WholeReference.Input (q468_parameter S))
    (WholeReference.Plan (q468_parameter S)) (WholeReference.Value (q468_parameter S))

/-- At this particular input the submitted limit-flow requirement is
    equivalent to just the antidiagonal flow. No uniqueness assumption. -/
theorem fragmentIff (e : Env S) (p : WholeReference.Plan (q468_parameter S)) :
    q468_original_fragment (q468_input e) p ↔ p.limits = some q468_opposite := by
  constructor
  · rintro ⟨f,z,hf,hz,hvalid,hop⟩
    have he : f = z := funext fun i => funext (hz i)
    have hh := Static468.unique z hvalid hop
    exact hf.trans (congrArg some (he.trans hh))
  · intro hp
    exact ⟨q468_opposite,q468_opposite,hp,fun _ _ => rfl,q468_opposite_valid,
      fun y hv => Static468.optimal y hv⟩

/-- Requirement on the submitted plan/value pairs at one input only.
    This does not insert the LP as a replacement for the routing model. -/
def submitsLimits (e : Env S) (m : SubmissionModel S) : Prop :=
  ∀ p v, PlanGraph.Reachable m (q468_input e) p v →
    q468_original_fragment (q468_input e) p

theorem fromPrior (e : Env S) (m : SubmissionModel S) (h : q468_preserves_fragment m) :
    submitsLimits e m := by
  rintro p v ⟨z,hz,hp,_⟩
  exact hp ▸ h (q468_input e) z rfl hz

/-- No hypotheses about an unrelated input or an alternative reference
    branch. The clock's expected counts and probability of each last mark
    are consequences, not assumptions. -/
theorem conditionalDifference (e : Env S) (hn : WholeReference.validNoise e)
    (ha : Marked e.process) (m : SubmissionModel S) (hm : submitsLimits e m) :
    (WholeReference.model (q468_parameter S)).accepts (q468_input e) ∧
    PlanGraph.Reachable (WholeReference.model (q468_parameter S))
      (q468_input e) (q468_plan S) (3 / 8) ∧
    (∀ v, ¬ PlanGraph.Reachable m (q468_input e) (q468_plan S) v) ∧
    ¬ PlanGraph.Equivalent (WholeReference.model (q468_parameter S)) m := by
  have h0 := q468_accepted e hn
  have h1 := q468_reachable e (clock _ ha)
  have h2 : ∀ v, ¬ PlanGraph.Reachable m (q468_input e) (q468_plan S) v := by
    intro v h
    have hp := (fragmentIff e _).mp (hm _ v h)
    have he : q468_diagonal = q468_opposite := Option.some.inj hp
    exact (ne_of_lt q468_gap) (congrArg (LearningQueues.rewardRate q468_data) he)
  exact ⟨h0,h1,h2,fun he => h2 _ ((he.2 _ h0 _ _).mp h1)⟩

end Joint468
end
#print axioms Joint468.fragmentIff
#print axioms Joint468.fromPrior
#print axioms Joint468.conditionalDifference
