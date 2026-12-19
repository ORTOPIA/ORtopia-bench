import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {H S V : Type}

/-- Cumulative payments L, planned switch count D and random-switch intensity q
are the three public contract controls. Mode and promise paths are derived
from that same triple by the supplied interpretation. -/
structure SwitchingContract (H S : Type) where
  payments : H → S
  plannedSwitches : H → Nat
  switchIntensity : H → S

structure Environment (H S V : Type) where
  paths : SwitchingContract H S → Data H S V
  cap : S
  effortCost : S
  beta : S
  startCost : S

def Environment.forPlan (e : Environment H S V) (p : SwitchingContract H S) : Data H S V :=
  { e.paths p with cap := e.cap, effortCost := e.effortCost, beta := e.beta, startCost := e.startCost }

def source [LE S] [OfNat S 0] [Neg S] (environment : Environment H S V) : ModelJudge.Model Unit (SwitchingContract H S) V :=
  OutcomeModels.atInput .max (fun p z => sourceOutcomes (environment.forPlan p) z)

def rebuilt [LE S] [OfNat S 0] [Neg S] (environment : Environment H S V) : ModelJudge.Model Unit (SwitchingContract H S) V :=
  OutcomeModels.atInput .max (fun p z => rebuiltOutcomes (environment.forPlan p) z)

theorem certified [LE S] [OfNat S 0] [Neg S]
    (environment : Environment H S V) :
    ModelJudge.Equivalent (source environment) (rebuilt environment) :=
  OutcomeModels.ofIff .max (fun p z => equivalent (environment.forPlan p) z)

end Judgement
