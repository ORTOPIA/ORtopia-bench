import Upgrade
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option linter.unusedVariables false
noncomputable section
open WholeReference Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace R15
-- 原稿 support、observed_data、information、resources、transition 各项明确支撑集概率为一、数据只读已知历史、同历史同决策和几乎处处满足约束。
open MeasureTheory Trace82
variable {p : GParam}
def historyRule (x : GPlan p) : Prop :=
  ∀ t, (∀ w u, trunc t w = trunc t u → x.action t w = x.action t u) ∧
    ∀ i, Measurable (fun w => x.action t w i)
theorem histories (x : GPlan p) : historyRule x ↔ adapted x := by
  constructor
  · intro h t
    have e (w : Path p) : x.action t w = x.action t (trunc t w) := by
      apply (h t).1
      funext s i
      by_cases b : s ≤ t <;> simp [trunc,b]
    refine ⟨e, fun i => ?_⟩
    have f : (fun w => x.action t (trunc t w) i) = fun w => x.action t w i :=
      funext fun w => congrFun (e w).symm i
    rw [f]
    exact (h t).2 i
  · intro h t
    refine ⟨fun w u b => ((h t).1 w).trans ?_,fun i => ?_⟩
    · rw [b]
      exact ((h t).1 u).symm
    · have f : (fun w => x.action t w i) = fun w => x.action t (trunc t w) i :=
        funext fun w => congrFun ((h t).1 w) i
      rw [f]
      exact (h t).2 i
def supportModel (p : GParam) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ ∀ᵐ w ∂d.law, w ∈ d.support}
/-- Original information and almost sure recourse clauses, without the
    transcription's integral-of-an-indicator test or sigma-algebra oracle. -/
def historyModel (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan p
  accepts := (supportModel p).accepts
  feasible := fun d x =>
    historyRule x ∧ (∀ᵐ w ∂d.law, traced d x w) ∧
    Integrable (fun w => cost d w (direct x w)) d.law
  observe := fun _ x => x
  value := fun d x => (submitted p).value (historyData d) x
  sense := .min
theorem costs (d : GInput p) (hd : (supportModel p).accepts d) (x : GPlan p) (h : adapted x) :
    (gold p).value d x = (historyModel p).value d x := by
  change (∫ w, cost d w (usePast x w) ∂d.law) =
    ∫ w, (if w ∈ d.support then cost d w (direct x w) else 0) ∂d.law
  apply integral_congr_ae
  filter_upwards [hd.2] with w hw
  have e : direct x w = usePast x w := funext fun t => (h t).1 w
  simp only [if_pos hw,e]
theorem result (p : GParam) :
    PlanGraph.Equivalent (supportModel p) (historyModel p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    have h : adapted x := hx.1
    have e (w : Path p) : direct x w = usePast x w := funext fun t => (h t).1 w
    refine ⟨x,⟨(histories x).mpr h,?_,?_⟩,rfl,(costs d hd x h).symm⟩
    · filter_upwards [hd.2,hx.2] with w hw hr
      refine ⟨hw,?_⟩
      rw [e]
      exact fun t => ⟨(hr t).1.1,(hr t).1.2,(hr t).2⟩
    · simp only [e]
      exact hd.1.2.2.2.2.2.2.2.2 x hx
  · intro d hd x hx
    have h := (histories x).mp hx.1
    refine ⟨x,⟨h,?_⟩,rfl,costs d hd x h⟩
    filter_upwards [hx.2.1] with w hw
    have e : direct x w = usePast x w := funext fun t => (h t).1 w
    have hr : row d w (usePast x w) := e ▸ hw.2
    exact fun t => ⟨⟨(hr t).1,(hr t).2.1⟩,(hr t).2.2⟩

end R15
end
#check R15.result
#print axioms R15.result

