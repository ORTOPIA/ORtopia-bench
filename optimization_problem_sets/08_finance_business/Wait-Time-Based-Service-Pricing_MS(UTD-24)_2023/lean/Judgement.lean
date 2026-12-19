import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {H S V : Type}

def source [LE S] [OfNat S 0] [Sub S] [Mul S] (d : Data H S V) : ModelJudge.Model Unit ((H → S) × (H → S)) V :=
  OutcomeModels.atInput .max (fun p z => sourceOutcomes d p.1 p.2 z)

def rebuilt [LE S] [OfNat S 0] [Sub S] [Mul S] (d : Data H S V) : ModelJudge.Model Unit ((H → S) × (H → S)) V :=
  OutcomeModels.atInput .max (fun p z => rebuiltOutcomes d p.1 p.2 z)

theorem certified [LE S] [OfNat S 0] [Sub S] [Mul S]
    (d : Data H S V) :
    ModelJudge.Equivalent (source d) (rebuilt d) :=
  OutcomeModels.ofIff .max (fun p z => equivalent d p.1 p.2 z)

end Judgement
