import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {C S : Type}

def source [LE S] [Add S] [Mul S] (d : Data C S) : ModelJudge.Model Unit (C × Option C) S :=
  OutcomeModels.atInput .max (fun p z => sourceOutcomes d p.1 p.2 z)

def rebuilt [LE S] [Add S] [Mul S] (d : Data C S) : ModelJudge.Model Unit (C × Option C) S :=
  OutcomeModels.atInput .max (fun p z => rebuiltOutcomes d p.1 p.2 z)

theorem certified [LE S] [Add S] [Mul S]
    (d : Data C S) :
    ModelJudge.Equivalent (source d) (rebuilt d) :=
  OutcomeModels.ofIff .max (fun p z => equivalent d p.1 p.2 z)

end Judgement
