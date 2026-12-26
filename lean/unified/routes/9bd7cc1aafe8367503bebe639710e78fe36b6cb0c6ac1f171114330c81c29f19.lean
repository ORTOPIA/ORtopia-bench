import Proof
import Mathlib.MeasureTheory.Integral.Bochner
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Transfers MeasureTheory
variable {p : GParam}
structure Input (p : GParam) [MeasurableSpace p.Shock] where
  raw : GInput p
  law : Measure p.Shock
  prob : IsProbabilityMeasure law
  passenger : ∀ n, Integrable (fun w => raw.passengerIntegral w n) law
  retiring : ∀ m n, Integrable (retirement raw m n) law
variable [MeasurableSpace p.Shock]
def data (a : Input p) : GInput p :=
  {a.raw with expectation := fun f => ∫ w, f w ∂a.law}
def means (a : Input p) : Expect (data a) := by
  letI := a.prob
  refine ⟨fun f => Integrable f a.law,fun t => integrable_const t,
     fun hf hg => hf.add hg,fun t {_} hf => hf.smul t,?_,?_,?_,a.passenger,a.retiring⟩
  · intro t
    simp [data]
  · exact fun hf hg => integral_add hf hg
  · exact fun t {f} _ => integral_smul t f

def model (p : GParam) [MeasurableSpace p.Shock] (first : Bool) :
    ModelJudge.Model (Input p) (GPlan p) (GValue p) where
  Raw _ := GPlan p
  accepts a := (gold p).accepts (data a)
  feasible a x :=
    (if first then (gold p).feasible (data a) x ∧ covered (data a) x
     else (submitted p).feasible (data a) x) ∧
    Integrable (cont (data a) x (fun _ _ => 0)) a.law
  observe _ x := x
  value a x :=
    if first then stage (data a) x + (data a).expectation (cont (data a) x (fun _ _ => 0))
    else (submitted p).value (data a) x
  sense := if first then (gold p).sense else (submitted p).sense

theorem result (p : GParam) [MeasurableSpace p.Shock] :
    PlanGraph.Equivalent (model p true) (model p false) ∧
      ∀ (a : Input p) (x : GPlan p) (c : Census p),
        Integrable (cont (data a) x c) a.law →
        joint (data a) x c = stage (data a) x + (data a).expectation (cont (data a) x c) := by
  refine ⟨?_,fun a x c h => eqStage (data a) x (means a) c h⟩
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro a _ x ⟨hx,hc⟩
    exact ⟨x,⟨(Transfers.feasible (data a) x).mpr hx,hc⟩,rfl,
      (typed (data a) x).trans (eqStage (data a) x (means a) _ hc)⟩
  · rintro a _ x ⟨hx,hc⟩
    exact ⟨x,⟨(Transfers.feasible (data a) x).mp hx,hc⟩,rfl,
      ((typed (data a) x).trans (eqStage (data a) x (means a) _ hc)).symm⟩
end R15
end
#print axioms R15.result
#check R15.result
