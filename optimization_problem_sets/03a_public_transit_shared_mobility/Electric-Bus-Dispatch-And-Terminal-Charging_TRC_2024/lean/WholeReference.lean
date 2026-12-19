import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  buses : Nat
  routes : Nat
  maxDepartures : Nat
  cells : Nat
abbrev B (p : Parameter) := Fin p.buses
abbrev K (p : Parameter) := Fin p.routes
abbrev H (p : Parameter) := Fin p.maxDepartures
abbrev I (p : Parameter) := Fin p.cells
structure Input (p : Parameter) where
  duration : ℝ
  serviceTarget : K p → Nat
  emptyTarget : K p → Nat
  arrival : B p → ℝ
  soc : B p → ℝ
  serviceRun : K p → ℝ
  emptyRun : K p → ℝ
  conversion : ℝ
  margin : ℝ
  chargeRate : ℝ
  chargers : Nat
  serviceCost : ℝ
  emptyCost : ℝ
  chargeReward : ℝ
  deficitCost : ℝ
  bigM : ℝ
structure Plan (p : Parameter) where
  assigned : B p → H p → K p → Bool
  service : H p → K p → Bool
  countSelected : H p → K p → Bool
  occupies : B p → I p → Bool
  tripTime : H p → K p → ℝ
  busTime : B p → ℝ
  addedSOC : B p → ℝ
  count : K p → ℝ
  headway : K p → ℝ
  serviceDeviation : K p → ℝ
  emptyDeviation : K p → ℝ
  deficit : ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def number {n : Nat} (h : Fin n) : ℝ := (h.val : ℝ) + 1
private def fills {p : Parameter} (x : Plan p) (h : H p) (k : K p) := ∑ b, bit (x.assigned b h k)
private def bounded (x center radius : ℝ) : Prop := center-radius ≤ x ∧ x ≤ center+radius

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.cells ∧ 0 < d.duration ∧ 0 ≤ d.margin ∧ 0 < d.bigM ∧
    0 ≤ d.serviceCost ∧ 0 ≤ d.emptyCost ∧ 0 ≤ d.chargeReward ∧ 0 ≤ d.deficitCost ∧
    (∀ b, 0 ≤ d.soc b ∧ d.soc b ≤ 100)
  feasible := fun d x =>
    0 ≤ x.deficit ∧
    (∀ k, let trips := ∑ h, fills x h k
          let services := ∑ h, bit (x.service h k)
          0 ≤ x.serviceDeviation k ∧ 0 ≤ x.emptyDeviation k ∧ 0 ≤ x.headway k ∧ 0 ≤ x.count k ∧
          bounded ((d.serviceTarget k : ℝ)-services) 0 (x.serviceDeviation k) ∧
          bounded ((d.emptyTarget k : ℝ)-(trips-services)) 0 (x.emptyDeviation k) ∧
          trips = x.count k ∧ (∑ n : H p, number n * bit (x.countSelected n k)) = x.count k ∧
          (∑ n, bit (x.countSelected n k)) ≤ 1 ∧
          (∑ n : H p, d.duration / number n * bit (x.countSelected n k)) = x.headway k ∧ services ≤ trips ∧
          (∀ h j : H p, h.val+1 = j.val → fills x j k ≤ fills x h k ∧ fills x h k ≤ 1) ∧
          ∀ h, let used := fills x h k
               let midpoint := x.headway k*(number h-1/2)
               let time := x.tripTime h k
               0 ≤ time ∧ d.duration*(1-used)-d.bigM*used ≤ time ∧ time ≤ midpoint+d.bigM*(1-used) ∧
               midpoint-d.bigM*(1-used) ≤ time ∧ time ≤ d.duration*(1-used)+d.bigM*used ∧
               number h-d.bigM*(1-bit (x.service h k)) ≤ trips) ∧
    (∀ b, let dispatched := ∑ h, ∑ k, bit (x.assigned b h k)
          dispatched ≤ 1 ∧ 0 ≤ x.busTime b ∧ bounded (x.busTime b) (d.duration*(1-dispatched)) (d.bigM*dispatched) ∧
          0 ≤ x.addedSOC b ∧ x.addedSOC b ≤ d.duration*d.chargeRate/(p.cells : ℝ)*(∑ i, bit (x.occupies b i)) ∧
          (∀ i : I p, let start := (i.val : ℝ)*d.duration/(p.cells : ℝ)
                      let finish := number i*d.duration/(p.cells : ℝ)
                      bit (x.occupies b i) ≤ max 0 (start-d.arrival b) ∧
                      bit (x.occupies b i) ≤ max 0 (x.busTime b-finish)) ∧
          ∀ h k, let drive := bit (x.assigned b h k)
                 let service := bit (x.service h k)
                 let slack := d.bigM*(1-drive)
                 100-x.addedSOC b-d.soc b-d.bigM*(1-(drive-2*service)) ≤ x.deficit ∧
                 bounded (x.busTime b) (x.tripTime h k) slack ∧ d.arrival b-slack ≤ x.tripTime h k ∧
                 d.conversion*((1+d.margin)*d.serviceRun k*service+d.emptyRun k*(1-service))-slack ≤
                   d.soc b+x.addedSOC b ∧ d.soc b+x.addedSOC b ≤ 100) ∧
    (∀ i, (∑ b, bit (x.occupies b i)) ≤ (d.chargers : ℝ))
  observe := fun _ x => x
  value := fun d x => (∑ k, d.serviceCost*x.serviceDeviation k) + (∑ k, d.emptyCost*x.emptyDeviation k) -
    d.chargeReward*(∑ b, x.addedSOC b) + d.deficitCost*x.deficit
  sense := .min
end
end WholeReference
