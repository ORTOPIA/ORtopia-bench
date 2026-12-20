import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {K W H : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [Min K] [Max K] [LE K]
variable (m : Market K W H)

/-- Project the reference constraints onto the business plan and its exact score. -/
def source (π : Decisions K H) (value : K) : Prop :=
  ∃ (o q : Path K W), base m π o ∧
     (∀ ω t, o ω t = min (demand m π ω t) (π (m.history π ω t)).2) ∧
     (∀ ω t, q ω t = profit m π o ω t) ∧ expectedTotal m π q = value

/-- Project the alternative representation onto the same plan and score. -/
def rebuilt (π : Decisions K H) (value : K) : Prop :=
  base m π (sales m π) ∧ expectedTotal m π (profit m π (sales m π)) = value

theorem certified :
    ModelJudge.Equivalent (OutcomeModels.atInput .max (source m))
      (OutcomeModels.atInput .max (rebuilt m)) :=
  OutcomeModels.ofIff .max (ReformulationCheck.equivalent m)

end Judgement
