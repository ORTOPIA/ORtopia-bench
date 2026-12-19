import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {Ω T R V : Type} [Add R] [Sub R]

def source (d : System Ω T R V) (p : Allocation Ω T R) (v : V) : Prop :=
  ∃ deps, (∀ i k o t, deps i k o t = completed d p i k o t) ∧
    valid d p deps ∧ d.discountedHolding (population d deps) = v

def reconstructed (d : System Ω T R V) (p : Allocation Ω T R) (v : V) : Prop :=
  valid d p (completed d p) ∧ d.discountedHolding (population d (completed d p)) = v

/-- Observe all four cumulative service clocks together with the cost to minimize; departures are internal to both the state balance and filtration. -/
theorem certified (d : System Ω T R V) :
    ModelJudge.Equivalent (OutcomeModels.atInput .min (source d))
      (OutcomeModels.atInput .min (reconstructed d)) :=
  OutcomeModels.ofIff .min (fun p v => equivalent d p v)

end Judgement

