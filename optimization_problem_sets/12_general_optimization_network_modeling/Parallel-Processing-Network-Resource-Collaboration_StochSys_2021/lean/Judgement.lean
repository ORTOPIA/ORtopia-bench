import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {J I Ω T R V : Type} [Sub R] [LE R] [LT R]

def source (d : System J I Ω T R V) (p : Service J Ω T R) (v : V) : Prop :=
  ∃ idleness q, (∀ i o t, idleness i o t = idle d p i o t) ∧
    (∀ j o t, q j o t = queue d p j o t) ∧ admissible d p idleness q ∧ d.discountedScaledHolding q = v

def reconstructed (d : System J I Ω T R V) (p : Service J Ω T R) (v : V) : Prop :=
  admissible d p (idle d p) (queue d p) ∧ d.discountedScaledHolding (queue d p) = v

/-- Observe the entire sample-dependent cumulative service-time allocation by job class; minimize the discounted scaled holding cost. -/
theorem certified (d : System J I Ω T R V) :
    ModelJudge.Equivalent (OutcomeModels.atInput .min (source d))
      (OutcomeModels.atInput .min (reconstructed d)) :=
  OutcomeModels.ofIff .min (fun p v => equivalent d p v)

end Judgement

