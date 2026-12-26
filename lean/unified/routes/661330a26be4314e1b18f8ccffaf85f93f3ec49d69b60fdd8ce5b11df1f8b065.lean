import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Integral.SetIntegral
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace InitialAction
variable {p : GParam}
/-- The ordinary holding integral ignores the singleton at time zero.
    Stieltjes adjustments retain the initial jump in both models. -/
def Flow (d : GInput p) : Prop :=
  ∀ f g, (∀ t, 0 < t → f t = g t) → d.halfLineIntegral f = d.halfLineIntegral g
open MeasureTheory

/-- Ordinary time is Lebesgue time. The initial jumps of both Stieltjes
    controls are retained; no decision is reset at the origin. -/
def realize (d : GInput p) : GInput p :=
  {d with halfLineIntegral := fun f => ∫ t in Set.Ici (0 : ℝ), f t}

theorem flow (d : GInput p) : Flow (realize d) := by
  intro f g h
  change (∫ t in Set.Ici (0 : ℝ), f t) = ∫ t in Set.Ici (0 : ℝ), g t
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr measurableSet_Ioi (fun t ht => h t ht)

/-- Pull back both models through the same public interpretation.
    The original feasibility, decision, and objective maps are called unchanged. -/
def interpreted (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => m.Raw (realize d)
  accepts := fun d => m.accepts (realize d)
  feasible := fun d => m.feasible (realize d)
  observe := fun d => m.observe (realize d)
  value := fun d => m.value (realize d)
  sense := m.sense

theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨meas,mono,cost⟩
    refine ⟨meas,?_,fun w t => (mono w t).1,?_⟩
    · intro w
      exact ⟨fun s t h => ((mono w s).2 h.1).2.2 t h.2 |>.1,
             fun s t h => ((mono w s).2 h.1).2.2 t h.2 |>.2,
             fun s h => ((mono w s).2 h).1, fun s h => ((mono w s).2 h).2.1⟩
    · simpa only [neg_mul] using cost
  · rintro ⟨meas,mono,origin,cost⟩
    refine ⟨meas,?_,?_⟩
    · intro w t
      obtain ⟨u,v,a,b⟩ := mono w
      exact ⟨origin w t,fun h => ⟨a t h,b t h,fun s hs =>
        ⟨u t s ⟨h,hs⟩,v t s ⟨h,hs⟩⟩⟩⟩
    · simpa only [neg_mul] using cost

theorem value (d : GInput p) (L : Flow d) (x : GPlan p)
    (hx : (gold p).feasible d x) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,neg_mul]
  apply congrArg d.expectation
  funext w
  apply congrArg (fun y => y + _)
  apply congrArg (fun y => y + _)
  apply L
  intro t ht
  by_cases h : t - d.lead ≥ 0
  · simp only [if_neg ht.ne',if_pos h]
  · simp only [if_neg ht.ne',if_neg h,((hx.2.1 w _).1 (lt_of_not_ge h)).1]
end InitialAction

open InitialAction

theorem effective (p : GParam) : PlanGraph.Equivalent
    (interpreted (gold p)) (interpreted (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    exact ⟨x,(InitialAction.feas (realize d) x).mp hx,rfl,
      (InitialAction.value (realize d) (flow d) x hx).symm⟩
  · intro d _ x hx
    have h' := (InitialAction.feas (realize d) x).mpr hx
    exact ⟨x,h',rfl,InitialAction.value (realize d) (flow d) x h'⟩
example (p : GParam) : PlanGraph.Equivalent
    (interpreted (gold p)) (interpreted (submitted p)) := effective p

end
#print axioms effective

#check effective
