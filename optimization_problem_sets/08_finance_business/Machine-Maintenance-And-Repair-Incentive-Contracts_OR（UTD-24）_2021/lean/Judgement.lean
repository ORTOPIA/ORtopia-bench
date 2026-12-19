import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {C E H S : Type}

def source [LE S] [OfNat S 0] (d : Data C E H S) (initial : Machine) : ModelJudge.Model Unit (C) S :=
  OutcomeModels.atInput .max (fun p z => sourceOutcomes d p initial z)

def rebuilt [LE S] [OfNat S 0] (d : Data C E H S) (initial : Machine) : ModelJudge.Model Unit (C) S :=
  OutcomeModels.atInput .max (fun p z => rebuiltOutcomes d p initial z)

theorem certified [LE S] [OfNat S 0]
    (d : Data C E H S) (initial : Machine) :
    ModelJudge.Equivalent (source d initial) (rebuilt d initial) :=
  OutcomeModels.ofIff .max (fun p z => equivalent d p initial z)

end Judgement
