import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {I S V : Type}

def source [LE S] [Min S] [OfNat S 0] [Sub S] [Neg S] [Mul S] (d : Data I S V) : ModelJudge.Model Unit (Feedback I S) V :=
  OutcomeModels.atInput .min (fun p z => sourceOutcomes d p z)

def rebuilt [LE S] [Min S] [OfNat S 0] [Sub S] [Neg S] [Mul S] (d : Data I S V) : ModelJudge.Model Unit (Feedback I S) V :=
  OutcomeModels.atInput .min (fun p z => rebuiltOutcomes d p z)

theorem certified [LE S] [Min S] [OfNat S 0] [Sub S] [Neg S] [Mul S]
    (d : Data I S V) :
    ModelJudge.Equivalent (source d) (rebuilt d) :=
  OutcomeModels.ofIff .min (fun p z => equivalent d p z)

end Judgement
