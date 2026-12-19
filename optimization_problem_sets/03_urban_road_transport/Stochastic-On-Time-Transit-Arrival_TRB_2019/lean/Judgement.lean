import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {Station : Type}

def source (d : Network Station) (p : Policy Station × Table Station) (v : Nat) : Prop :=
  bellmanWithAction d p.2 p.1 v

def reconstructed (d : Network Station) (p : Policy Station × Table Station) (v : Nat) : Prop :=
  tightWithAction d p.2 p.1 v

/-- Observe every deterministic action (including ties) and every table entry, together with the origin numerator over the source network's common denominator. -/
theorem certified (d : Network Station) :
    ModelJudge.Equivalent (OutcomeModels.atInput .max (source d))
      (OutcomeModels.atInput .max (reconstructed d)) :=
  OutcomeModels.ofIff .max (fun p v => equivalent d p.2 p.1 v)

end Judgement

