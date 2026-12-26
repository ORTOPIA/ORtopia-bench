import Upgrade

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Fleet MeasureTheory
variable {p : GParam} [MeasurableSpace p.Omega]
structure Paths (p : GParam) [MeasurableSpace p.Omega] where
  raw : GInput p
  law : Measure p.Omega
  prob : IsProbabilityMeasure law
  pulses : ∀ n, Discrete (joint raw n)
def data (a : Paths p) : GInput p := probabilistic a.raw a.law
def ref (p : GParam) [MeasurableSpace p.Omega] :
    ModelJudge.Model (Paths p) (GPlan p) (GValue p) where
  Raw a := (gold p).Raw (data a)
  accepts a := (gold p).accepts (data a)
  feasible a x := (gold p).feasible (data a) x ∧ finiteMean a.law (data a) x
  observe a := (gold p).observe (data a)
  value a := (gold p).value (data a)
  sense := (gold p).sense
def sub (p : GParam) [MeasurableSpace p.Omega] :
    ModelJudge.Model (Paths p) (GPlan p) (GValue p) where
  Raw a := (submitted p).Raw (data a)
  accepts a := (submitted p).accepts (data a)
  feasible a := (submitted p).feasible (data a)
  observe a := (submitted p).observe (data a)
  value a := (submitted p).value (data a)
  sense := (submitted p).sense
theorem result (p : GParam) [MeasurableSpace p.Omega] :
    PlanGraph.Equivalent (ref p) (sub p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro a ha x ⟨hx,hf⟩
    letI := a.prob
    exact (distribution a.raw a.law ha a.pulses).1 x hx hf
  · intro a ha u hu
    letI := a.prob
    obtain ⟨x,hx,hf,e,v⟩ := (distribution a.raw a.law ha a.pulses).2 u hu
    exact ⟨x,⟨hx,hf⟩,e,v⟩
end R15
end
#print axioms R15.result
#check R15.result
