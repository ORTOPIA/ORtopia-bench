import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {K W H I : Type} [OfNat K 0] [Add K] [Mul K] [LE K]
variable (m : Market K W H I)

/-- Project the reference constraints onto the business plan and its exact score. -/
def source (π : Policy H I K) (value : K) : Prop :=
  ∃ (p : W → Nat → K), inRange m π ∧
    (∀ ω t, p ω t = π (m.openingInfo ω t) (m.viewed ω t)) ∧ expectedRevenue m π p = value

/-- Project the alternative representation onto the same plan and score. -/
def rebuilt (π : Policy H I K) (value : K) : Prop :=
  inRange m π ∧
    (List.range m.periods).foldl (fun a t => a + m.expectation π
      (fun ω => let i := m.viewed ω t
                let q := π (m.openingInfo ω t) i
                q * m.link (m.contextScore ω t i + m.priceSlope i * q))) 0 = value

theorem certified :
    ModelJudge.Equivalent (OutcomeModels.atInput .max (source m))
      (OutcomeModels.atInput .max (rebuilt m)) :=
  OutcomeModels.ofIff .max (ReformulationCheck.equivalent m)

end Judgement
