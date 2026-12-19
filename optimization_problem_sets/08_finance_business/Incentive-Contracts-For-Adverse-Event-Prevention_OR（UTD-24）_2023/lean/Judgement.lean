import OutcomeModels
import ReformulationCheck

namespace Judgement
open ReformulationCheck

variable {T I S : Type}

/-- Public business decisions are a history-dependent allocation of traffic
and a cumulative transfer stream. The post-event kernel stays private. -/
structure TrafficContract (T I S : Type) where
  allocation : T → I → S
  payments : T → I → S

/-- For fixed primitives, interpret the promises, information and process
conditions on each proposed contract. Discounted transfers are evaluated
on its public payment stream. -/
structure Environment (T I S : Type) where
  paths : TrafficContract T I S → Data T I S
  beta : S
  upperPromise : S
  baseProfit : S
  sum : (I → S) → S
  expectedTransfers : (T → I → S) → S

def Environment.forPlan (e : Environment T I S) (p : TrafficContract T I S) : Data T I S :=
  { e.paths p with
    share := p.allocation
    beta := e.beta
    upperPromise := e.upperPromise
    sum := e.sum
    baseProfit := e.baseProfit
    discountedPayments := e.expectedTransfers p.payments }

def source [LE S] [OfNat S 0] [OfNat S 1] [Sub S] [Mul S] (environment : Environment T I S) : ModelJudge.Model Unit (TrafficContract T I S) S :=
  OutcomeModels.atInput .max (fun p z => sourceOutcomes (environment.forPlan p) z)

def rebuilt [LE S] [OfNat S 0] [OfNat S 1] [Sub S] [Mul S] (environment : Environment T I S) : ModelJudge.Model Unit (TrafficContract T I S) S :=
  OutcomeModels.atInput .max (fun p z => rebuiltOutcomes (environment.forPlan p) z)

theorem certified [LE S] [OfNat S 0] [OfNat S 1] [Sub S] [Mul S]
    (invol : ∀ a b : S, a - (a - b) = b)
    (orderSub : ∀ a b : S, b ≤ a ↔ 0 ≤ a - b)
    (environment : Environment T I S) :
    ModelJudge.Equivalent (source environment) (rebuilt environment) :=
  OutcomeModels.ofIff .max (fun p z => equivalent invol orderSub (environment.forPlan p) z)

end Judgement
