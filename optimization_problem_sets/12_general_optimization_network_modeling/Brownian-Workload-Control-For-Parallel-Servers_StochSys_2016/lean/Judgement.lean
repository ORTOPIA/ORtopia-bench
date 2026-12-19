import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {Ω T W V U : Type}

def source (d : Workload Ω T W V) (m : Controls Ω T W U) (p : U) (v : V) : Prop :=
  ∃ w : Ω → T → W, d.adaptedWorkload w ∧ d.cadlagWorkload w ∧
    m.adapted p ∧ m.cadlag p ∧ d.ae (fun o => m.initialAndMonotone p o) ∧
    d.ae (fun o => ∀ t, w o t = workloadPath d m p o t) ∧
    d.ae (fun o => ∀ t, d.inWorkloadCone (w o t)) ∧ d.cost w = v

def reconstructed (d : Workload Ω T W V) (m : Controls Ω T W U) (p : U) (v : V) : Prop :=
  feasible d m p ∧ d.cost (workloadPath d m p) = v

/-- Observe the same reduced control on one fixed filtered Brownian space, retaining the regularity of its canonical workload and its expected discounted cost. -/
theorem certified (d : Workload Ω T W V) (m : Controls Ω T W U)
    (adaptedSum : ∀ u, m.adapted u → d.adaptedWorkload (workloadPath d m u))
    (cadlagSum : ∀ u, m.cadlag u → d.cadlagWorkload (workloadPath d m u)) :
    ModelJudge.Equivalent (OutcomeModels.atInput .min (source d m))
      (OutcomeModels.atInput .min (reconstructed d m)) :=
  OutcomeModels.ofIff .min (fun p v => equivalent d m p v (adaptedSum p) (cadlagSum p))

end Judgement

