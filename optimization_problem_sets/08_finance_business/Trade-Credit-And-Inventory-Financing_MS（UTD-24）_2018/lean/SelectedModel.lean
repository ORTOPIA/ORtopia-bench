import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Stieltjes

namespace TradeCreditEconomicResponse
open MeasureTheory
noncomputable section
/- Full economic price/retailer-response formulation (7), with the inner
maximization evaluated against *all* contracts' admissible financing choices
at the fixed offered prices. No inverse or zero-principal interest division is
used. An IFR demand law and the narrower uniform submission family are explicit
alternative input scopes. The undefined printed threshold name in Proposition 1
is not used to manufacture a second definition of optimal retailer behavior. -/
inductive Scope | generalIFR | uniformDescription
structure Input where
  demand : Measure ℝ
  density : ℝ → ℝ
  cash : ℝ
  cost : ℝ
  bankLoss : ℝ
  creditLoss : ℝ
structure Prices where
  cash : ℝ
  credit : ℝ
structure Response where
  quantity : ℝ
  cashQuantity : ℝ
  bankThreshold : ℝ
  totalThreshold : ℝ
structure Plan where
  prices : Prices
  response : Response
private def survival (d : Input) (x : ℝ) : ℝ := (d.demand (Set.Ioi x)).toReal
private def integrated (d : Input) (a b : ℝ) : ℝ :=
  (∫ x in Set.Ioc a b, survival d x ∂StieltjesFunction.id.measure) -
   ∫ x in Set.Ioc b a, survival d x ∂StieltjesFunction.id.measure
private def bank (d : Input) (z : ℝ) : ℝ :=
  (1-d.bankLoss)*(∫ x in Set.Ioc 0 z, x ∂d.demand) + z*survival d z
private def finance (d : Input) (w : Prices) (y : Response) : Prop :=
  0 ≤ y.cashQuantity ∧ y.cashQuantity ≤ y.quantity ∧ 0 ≤ y.bankThreshold ∧
  y.totalThreshold=y.bankThreshold+w.credit*(y.quantity-y.cashQuantity) ∧
  (if w.cash*y.cashQuantity<d.cash then y.quantity=y.cashQuantity ∧ y.bankThreshold=0
   else bank d y.bankThreshold=w.cash*y.cashQuantity-d.cash ∧
        (w.cash*y.cashQuantity=d.cash → y.bankThreshold=0))
private def retailer (d : Input) (w : Prices) (y : Response) : ℝ :=
  if w.cash*y.cashQuantity<d.cash then integrated d 0 y.quantity-w.cash*y.quantity
  else integrated d y.totalThreshold y.quantity-d.cash
private def supplier (d : Input) (w : Prices) (y : Response) : ℝ :=
  -d.cost*y.quantity+w.cash*y.cashQuantity+
   (1-d.creditLoss)*(∫ x in Set.Ioc y.bankThreshold y.totalThreshold, (x-y.bankThreshold) ∂d.demand)+
   (y.totalThreshold-y.bankThreshold)*survival d y.totalThreshold
private def regular (d : Input) : Prop :=
  0 < d.cash ∧ d.bankLoss ∈ Set.Icc 0 1 ∧ d.creditLoss ∈ Set.Icc 0 1 ∧
  IsProbabilityMeasure d.demand ∧ (∀ᵐ x ∂d.demand, 0 ≤ x) ∧
  Measurable d.density ∧ (∀ᵐ x ∂StieltjesFunction.id.measure, 0 ≤ d.density x) ∧
  Integrable d.density StieltjesFunction.id.measure ∧
  (∀ x : ℝ, (d.demand (Set.Iic x)).toReal =
    ∫ z in Set.Iic x, d.density z ∂StieltjesFunction.id.measure) ∧
  ∃ hazard : ℝ → ℝ, MonotoneOn hazard {x | 0 ≤ x ∧ 0 < survival d x} ∧
    ∀ᵐ x ∂StieltjesFunction.id.measure, 0 ≤ x → 0 < survival d x → hazard x*survival d x=d.density x
private def uniform (d : Input) : Prop :=
  0<d.cost ∧ d.cost≤1 ∧ ∃ upper : ℝ, 0<upper ∧ ∀ x : ℝ,
    (d.demand (Set.Iic x)).toReal = max 0 (min 1 (x/upper))
def model (scope : Scope) : ModelJudge.Model Input Plan ℝ where
  Raw := fun _ => Plan
  accepts := fun d => regular d ∧ (match scope with | .generalIFR => True | .uniformDescription => uniform d)
  feasible := fun d x => d.cost≤x.prices.cash ∧ x.prices.cash≤x.prices.credit ∧ x.prices.credit≤1 ∧
    finance d x.prices x.response ∧ ∀ y, finance d x.prices y →
      retailer d x.prices y ≤ retailer d x.prices x.response
  observe := fun _ x => x
  value := fun d x => supplier d x.prices x.response
  sense := .max
end
end TradeCreditEconomicResponse
