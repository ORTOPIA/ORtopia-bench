import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {K W : Type} [OfNat K 0] [Add K] [LE K]
variable (m : Market K W)

/-- Project the reference constraints onto the business plan and its exact score. -/
def source (rule : Paired K) (z : Trace K W) (value : K) : Prop :=
  ∃ π, pack π = rule ∧ priceBounds m π ∧ splitQuotes m π z ∧ dynamics m z ∧ revenue m z = value

/-- Project the alternative representation onto the same plan and score. -/
def rebuilt (rule : Paired K) (z : Trace K W) (value : K) : Prop :=
  pairedBounds m rule ∧ pairedQuotes m rule z ∧ dynamics m z ∧ revenue m z = value

theorem certified :
    ModelJudge.Equivalent (OutcomeModels.atInput .max (fun (p : Paired K × Trace K W) v => source m p.1 p.2 v))
      (OutcomeModels.atInput .max (fun (p : Paired K × Trace K W) v => rebuilt m p.1 p.2 v)) :=
  OutcomeModels.ofIff .max (fun p v => ReformulationCheck.equivalent m p.1 p.2 v)

end Judgement
