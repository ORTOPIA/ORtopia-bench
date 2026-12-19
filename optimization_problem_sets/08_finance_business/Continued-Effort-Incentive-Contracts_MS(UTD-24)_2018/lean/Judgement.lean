import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {C E H Ω S V : Type}

def source [LE S] [OfNat S 0] [Add S] (d : Data C E H Ω S V) : ModelJudge.Model Unit (C) V :=
  OutcomeModels.atInput .max (fun p z => sourceOutcomes d p z)

def rebuilt [LE S] [OfNat S 0] [Add S] (d : Data C E H Ω S V) : ModelJudge.Model Unit (C) V :=
  OutcomeModels.atInput .max (fun p z => rebuiltOutcomes d p z)

theorem certified [LE S] [OfNat S 0] [Add S]
    (refl : ∀ s : S, s ≤ s)
    (trans : ∀ {a b c : S}, a ≤ b → b ≤ c → a ≤ c)
    (d : Data C E H Ω S V) :
    ModelJudge.Equivalent (source d) (rebuilt d) :=
  OutcomeModels.ofIff .max (fun p z => equivalent refl trans d p z)

end Judgement
