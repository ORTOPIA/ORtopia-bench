import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {Trip Spare Shock R : Type} [Add R] [Sub R] [Mul R] [Neg R] [LE R]
  [LT R] [OfNat R 0] [OfNat R 1] [Max R]

def source (d : Epoch Trip Spare Shock R) (p : (Spare → Trip → Bool) × (Spare → Bool)) (v : R) : Prop :=
  ∃ pos, (∀ s m, pos s m = retiringPosition d p.1 s m) ∧
    allowed d p.1 p.2 ∧ score d p.1 pos = v

def reconstructed (d : Epoch Trip Spare Shock R) (p : (Spare → Trip → Bool) × (Spare → Bool)) (v : R) : Prop :=
  allowed d p.1 p.2 ∧ score d p.1 (retiringPosition d p.1) = v

/-- Observe the dispatch matrix and availability flags for the fixed epoch; minimize the same one-step Bellman cost. -/
theorem certified (d : Epoch Trip Spare Shock R) :
    ModelJudge.Equivalent (OutcomeModels.atInput .min (source d))
      (OutcomeModels.atInput .min (reconstructed d)) :=
  OutcomeModels.ofIff .min (fun p v => equivalent d p.1 p.2 v)

end Judgement

