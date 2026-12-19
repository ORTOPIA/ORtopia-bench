import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {K W H P D : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [Min K] [Max K]
variable (m : Market K W H P D)

/-- Project the reference constraints onto the business plan and its exact score. -/
def source (posted : H → P) (value : K) : Prop :=
  ∃ p, p = posted ∧ stockBalance m p (m.rate ∘ p) ∧ revenue m p (m.rate ∘ p) = value

/-- Project the alternative representation onto the same plan and score. -/
def rebuilt (posted : H → P) (value : K) : Prop :=
  ∃ d, m.price ∘ d = posted ∧ stockBalance m (m.price ∘ d) d ∧
    revenue m (m.price ∘ d) d = value

theorem certified (pr : ∀ p, m.price (m.rate p) = p)
    (rp : ∀ d, m.rate (m.price d) = d) :
    ModelJudge.Equivalent (OutcomeModels.atInput .max (source m))
      (OutcomeModels.atInput .max (rebuilt m)) :=
  OutcomeModels.ofIff .max (ReformulationCheck.equivalent m pr rp)

end Judgement
