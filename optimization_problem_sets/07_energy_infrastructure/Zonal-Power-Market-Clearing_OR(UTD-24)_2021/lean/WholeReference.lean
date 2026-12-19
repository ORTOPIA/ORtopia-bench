import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  nodes : Nat
  zones : Nat
  generators : Nat
  bids : Nat
  consumers : Nat
  reserves : Nat
  facets : Nat

abbrev Gen (p : Parameter) := Fin p.generators
abbrev Bid (p : Parameter) := Fin p.bids
abbrev Consumer (p : Parameter) := Fin p.consumers
abbrev Area (p : Parameter) := Fin p.reserves
abbrev Zone (p : Parameter) := Fin p.zones
abbrev Facet (p : Parameter) := Fin p.facets
structure Input (p : Parameter) where
  slow : Gen p → Bool
  owner : Bid p → Gen p
  genNode : Gen p → Fin p.nodes
  consumerNode : Consumer p → Fin p.nodes
  zone : Fin p.nodes → Zone p
  area : Gen p → Area p
  parentCost : Gen p → ℝ
  minPower : Gen p → ℝ
  reserveOffer : Gen p → ℝ
  totalPower : Gen p → ℝ
  bigM : Gen p → ℝ
  bidPrice : Bid p → ℝ
  bidVolume : Bid p → ℝ
  demandPrice : Consumer p → ℝ
  demand : Consumer p → ℝ
  reservePrice : Area p → ℝ
  reserveVolume : Area p → ℝ
  facetCoef : Facet p → Zone p → ℝ
  facetBound : Facet p → ℝ

structure Plan (p : Parameter) where
  parent : Gen p → Bool
  production : Bid p → ℝ
  offered : Gen p → ℝ
  demandResponse : Consumer p → ℝ
  reserveResponse : Area p → ℝ
  netExport : Zone p → ℝ
  price : Zone p → ℝ
  reservePrice : Area p → ℝ

structure Decision (p : Parameter) extends Plan p where
  genSurplus : Gen p → ℝ
  bidSurplus : Bid p → ℝ
  offerSurplus : Gen p → ℝ
  capacityDual : Gen p → ℝ
  consumerSurplus : Consumer p → ℝ
  reserveSurplus : Area p → ℝ
  facetDual : Facet p → ℝ
  balanceDual : ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def forGen {p : Parameter} (d : Input p) (g : Gen p) (f : Bid p → ℝ) : ℝ :=
  ∑ i, if d.owner i = g then f i else 0

def objective {p : Parameter} (d : Input p) (x : Decision p) : ℝ :=
  (∑ g, if d.slow g then d.parentCost g * bit (x.parent g) else 0) +
  (∑ i, d.bidPrice i * d.bidVolume i * x.production i) +
  (∑ c, d.demandPrice c * d.demand c * x.demandResponse c) +
  ∑ r, d.reservePrice r * d.reserveVolume r * x.reserveResponse r

def genOk {p : Parameter} (d : Input p) (x : Decision p) (g : Gen p) : Prop :=
  let block := bit (x.parent g)
  let price := x.price (d.zone (d.genNode g))
  let sold := forGen d g (fun i => d.bidVolume i * x.production i) + d.reserveOffer g * x.offered g
  0 ≤ x.offered g ∧ 0 ≤ x.offerSurplus g ∧ 0 ≤ x.capacityDual g ∧ 0 ≤ x.genSurplus g ∧
  d.reserveOffer g * (x.reservePrice (d.area g) - x.capacityDual g) ≤ x.offerSurplus g ∧
  if d.slow g then
    x.offered g ≤ block ∧ d.minPower g * block + sold ≤ d.totalPower g ∧
    d.minPower g * price + forGen d g x.bidSurplus + x.offerSurplus g - d.minPower g * x.capacityDual g -
      d.parentCost g - d.bigM g * (1-block) ≤ x.genSurplus g
  else x.parent g = false ∧ x.offered g ≤ 1 ∧ sold ≤ d.totalPower g

def net {p : Parameter} (d : Input p) (x : Decision p) (z : Zone p) : ℝ :=
  (∑ g, if d.slow g = true ∧ d.zone (d.genNode g) = z then d.minPower g * bit (x.parent g) else 0) +
  (∑ i, if d.zone (d.genNode (d.owner i)) = z then d.bidVolume i * x.production i else 0) -
  ∑ c, if d.zone (d.consumerNode c) = z then d.demand c * (1-x.demandResponse c) else 0

def pricingSupport {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  let energy := ∑ c, x.price (d.zone (d.consumerNode c)) * d.demand c
  let reserve := ∑ r, d.reserveVolume r * x.reservePrice r
  let slowSurplus := ∑ g, if d.slow g then x.genSurplus g else 0
  let fastSurplus := ∑ g, if d.slow g then 0 else forGen d g x.bidSurplus + x.offerSurplus g
  objective d x ≤ energy + reserve - (slowSurplus - fastSurplus + (∑ g, d.totalPower g * x.capacityDual g) +
    (∑ c, x.consumerSurplus c) + (∑ r, x.reserveSurplus r) + ∑ f, d.facetBound f * x.facetDual f)

def feasible {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ g, genOk d x g) ∧
  (∀ i, let g := d.owner i
        0 ≤ x.production i ∧ x.production i ≤ (if d.slow g then bit (x.parent g) else 1) ∧
        0 ≤ x.bidSurplus i ∧ d.bidVolume i * (x.price (d.zone (d.genNode g)) - x.capacityDual g -
          d.bidPrice i) ≤ x.bidSurplus i) ∧
  (∀ c, 0 ≤ x.demandResponse c ∧ x.demandResponse c ≤ 1 ∧ 0 ≤ x.consumerSurplus c ∧
    d.demand c * (x.price (d.zone (d.consumerNode c)) - d.demandPrice c) ≤ x.consumerSurplus c) ∧
  (∀ r, 0 ≤ x.reserveResponse r ∧ x.reserveResponse r ≤ 1 ∧ 0 ≤ x.reservePrice r ∧ 0 ≤ x.reserveSurplus r ∧
    d.reserveVolume r * (1-x.reserveResponse r) ≤
      (∑ g, if d.area g = r then d.reserveOffer g * x.offered g else 0) ∧
    d.reserveVolume r * (x.reservePrice r - d.reservePrice r) ≤ x.reserveSurplus r) ∧
  (∀ z, x.netExport z = net d x z ∧
    x.price z + x.balanceDual + (∑ f, d.facetCoef f z * x.facetDual f) = 0) ∧
  (∑ z, x.netExport z) = 0 ∧
  (∀ f, 0 ≤ x.facetDual f ∧ (∑ z, d.facetCoef f z * x.netExport z) ≤ d.facetBound f) ∧ pricingSupport d x

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun _ => True
  feasible := feasible
  observe := fun _ x => x.toPlan
  value := objective
  sense := .min

end
end WholeReference
