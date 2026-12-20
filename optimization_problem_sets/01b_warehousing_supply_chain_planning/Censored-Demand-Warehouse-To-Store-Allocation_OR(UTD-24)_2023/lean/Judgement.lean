import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {K W H S : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [Max K] [Min K] [LE K]
variable (m : Market K W H S)

/-- Project the reference constraints onto the business plan and its exact score. -/
def source (shipments : H → S → K) (value : K) : Prop :=
  ∃ y, shipmentOf m y = shipments ∧
    balances m y (shipmentOf m y) (fun h i => m.opening h i ≤ y h i) ∧
    cost m y (shipmentOf m y) = value

/-- Project the alternative representation onto the same plan and score. -/
def rebuilt (shipments : H → S → K) (value : K) : Prop :=
  ∃ q, q = shipments ∧ balances m (levelOf m q) q (fun h i => 0 ≤ q h i) ∧
    cost m (levelOf m q) q = value

theorem certified (addSub : ∀ a b : K, (a + b) - a = b)
    (subAdd : ∀ a b : K, a + (b - a) = b)
    (orderedSub : ∀ a b : K, 0 ≤ b - a ↔ a ≤ b) :
    ModelJudge.Equivalent (OutcomeModels.atInput .min (source m))
      (OutcomeModels.atInput .min (rebuilt m)) :=
  OutcomeModels.ofIff .min (ReformulationCheck.equivalent m addSub subAdd orderedSub)

end Judgement
