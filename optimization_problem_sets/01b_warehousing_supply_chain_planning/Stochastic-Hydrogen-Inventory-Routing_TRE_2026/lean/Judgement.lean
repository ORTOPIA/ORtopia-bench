import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {Customer Shock R : Type} [Add R] [Sub R] [Mul R] [Neg R] [LE R] [OfNat R 0] [Min R]

def source (d : Data Customer Shock R) (p : Action Customer R) (v : R) : Prop :=
  ∃ s0 s, s0 = afterDepot d p ∧ (∀ i, s i = afterStore d p i) ∧
    allowed d p ∧ bellmanScore d p s0 s = v

def reconstructed (d : Data Customer Shock R) (p : Action Customer R) (v : R) : Prop :=
  allowed d p ∧ bellmanScore d p (afterDepot d p) (afterStore d p) = v

/-- Observe external sale, deliveries and truck counts for a fixed legal state and continuation; minimize the action score. -/
theorem certified (d : Data Customer Shock R) :
    ModelJudge.Equivalent (OutcomeModels.atInput .min (source d))
      (OutcomeModels.atInput .min (reconstructed d)) :=
  OutcomeModels.ofIff .min (fun p v => equivalent d p v)

end Judgement

