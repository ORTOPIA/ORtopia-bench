import Upgrade
import Mathlib.MeasureTheory.Integral.Bochner
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open MeasureTheory
variable {p : GParam}
structure Shop (p : GParam) [MeasurableSpace p.Omega] where
  raw : GInput p
  code : Fin p.nPeriod → Pricing.Vec p → p.Hist
  law : Measure p.Omega
  prob : IsProbabilityMeasure law

variable [MeasurableSpace p.Omega]
def available (a : Shop p) (post : p.Hist → Pricing.Vec p) (w : p.Omega) :
    ℕ → Pricing.Vec p
  | 0 => a.raw.initial
  | n+1 =>
    let s := available a post w n
    if h : n < p.nPeriod then
      let i : Fin p.nPeriod := ⟨n,h⟩
      let price := post (a.code i s)
      fun j => s j - min (a.raw.rate price j + a.raw.noise w i price j) (s j)
    else s
def data (a : Shop p) : GInput p :=
  {a.raw with stock := available a
              observed := fun f w i => a.code i (available a f w i.val)
              almostSure := fun _ e => ∀ᵐ w ∂a.law, e w
              expect := fun _ g => ∫ w, g w ∂a.law}
theorem source (a : Shop p) : Pricing.Generated (data a) := by
  refine ⟨⟨a.code,fun _ _ _ => rfl⟩,fun _ _ => rfl,?_,?_⟩
  · intro post w t i
    dsimp only [data]
    rw [available, dif_pos t.isLt]
    exact (Pricing.capped _ _).symm
  · exact fun _ _ h => Filter.eventually_of_forall h

def read (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Shop p) (GPlan p) (GValue p) where
  Raw a := m.Raw (data a)
  accepts a := m.accepts (data a)
  feasible a := m.feasible (data a)
  observe a := m.observe (data a)
  value a := m.value (data a)
  sense := m.sense

theorem result (p : GParam) [MeasurableSpace p.Omega] :
    PlanGraph.Equivalent (read (gold p)) (read (submitted p)) := by
  refine ⟨rfl,?_⟩
  intro a ha x v
  exact (effective p).2 (data a) ⟨ha,source a⟩ x v
end R15
end
#print axioms R15.result
#check R15.result
