import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {Time Zone R : Type} [Add R] [Sub R] [Mul R] [Div R] [LE R]
  [OfNat R 0] [OfNat R 1] [OfNat R 2]

def source (d : Data Time Zone R) (p : Schedule Time Zone R) (v : R) : Prop :=
  admissibleBounds d p ∧ balances d p (outflow d p) ∧ cost d p = v

def reconstructed (d : Data Time Zone R) (p : Schedule Time Zone R) (v : R) : Prop :=
  ∃ flow, (∀ t z, flow t z = outflow d p t z) ∧ admissibleBounds d p ∧
    balances d p flow ∧ cost d p = v

/-- Observe the shared pooling interval, zonal radii and both density fields; minimize the terminal-plus-running cost. -/
theorem certified (d : Data Time Zone R) :
    ModelJudge.Equivalent (OutcomeModels.atInput .min (source d))
      (OutcomeModels.atInput .min (reconstructed d)) :=
  OutcomeModels.ofIff .min (fun p v => equivalent d p v)

end Judgement

