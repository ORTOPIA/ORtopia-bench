import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {K W : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [Div K] [Max K] [LE K]
variable (m : Market K W)

/-- Project the reference constraints onto the business plan and its exact score. -/
def source (stock order : Path W K) (u value : K) : Prop :=
  ∃ (j l : Path W K),
    (∀ ω t, j ω t = max (stock ω t - m.demand ω t) 0) ∧
    (∀ ω t, l ω t = max (m.demand ω t - stock ω t) 0) ∧
    policy m u stock order j ∧ averageCost m j l = value

/-- Project the alternative representation onto the same plan and score. -/
def rebuilt (stock order : Path W K) (u value : K) : Prop :=
  policy m u stock order (ending m stock) ∧
    averageCost m (ending m stock) (lost m stock) = value

theorem certified :
    ModelJudge.Equivalent (OutcomeModels.atInput .min (fun (p : Path W K × Path W K × K) v => source m p.1 p.2.1 p.2.2 v))
      (OutcomeModels.atInput .min (fun (p : Path W K × Path W K × K) v => rebuilt m p.1 p.2.1 p.2.2 v)) :=
  OutcomeModels.ofIff .min (fun p v => ReformulationCheck.equivalent m p.1 p.2.1 p.2.2 v)

end Judgement
