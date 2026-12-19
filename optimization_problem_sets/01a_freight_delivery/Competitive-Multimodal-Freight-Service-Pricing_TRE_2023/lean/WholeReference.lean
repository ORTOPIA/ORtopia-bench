import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  shipments : Nat
  arcs : Nat
  nodes : Nat
  frequencies : Fin arcs → Nat
  paths : Fin shipments → Nat
  competitor : Fin shipments → Bool
abbrev K (p : Parameter) := Fin p.shipments
abbrev A (p : Parameter) := Fin p.arcs
abbrev V (p : Parameter) := Fin p.nodes
abbrev F {p : Parameter} (a : A p) := Fin (p.frequencies a)
abbrev L {p : Parameter} (k : K p) := Fin (p.paths k)
structure Input (p : Parameter) where
  tail : A p → V p
  head : A p → V p
  origin : K p → V p
  destination : K p → V p
  path : (k : K p) → L k → List (A p)
  truck : A p → Bool
  freq : (a : A p) → F a → Nat
  perTrip : A p → ℝ
  fixedCost : A p → ℝ
  demand : K p → ℝ
  timeValue : K p → ℝ
  reliabilityValue : K p → ℝ
  travel : (k : K p) → L k → ℝ
  unreliable : (k : K p) → L k → ℝ
  variableCost : (k : K p) → L k → ℝ
  deadline : K p → ℝ
  outside : K p → ℝ
  rival : K p → ℝ
  waitCost : ℝ
  idlePenalty : ℝ
structure Plan (p : Parameter) where
  chooseFreq : (a : A p) → F a → Bool
  selected : (k : K p) → L k → Bool
  outsideChosen : K p → Bool
  rivalChosen : K p → Bool
  volume : (k : K p) → L k → ℝ
  outsideVolume : K p → ℝ
  rivalVolume : K p → ℝ
  price : (k : K p) → L k → ℝ
  marginalCost : K p → ℝ
  -- Records outside nontruck arcs on the path are represented canonically by zero.
  assigned : (k : K p) → L k → (a : A p) → F a → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def connected {p : Parameter} (d : Input p) (u v : V p) : List (A p) → Prop
  | [] => u = v
  | a :: rest => d.tail a = u ∧ connected d (d.head a) v rest
private def simplePath {p : Parameter} (d : Input p) (k : K p) (as : List (A p)) : Prop :=
  connected d (d.origin k) (d.destination k) as ∧ (d.origin k :: as.map d.head).Nodup
private def waiting {p : Parameter} (d : Input p) (a : A p) (i : F a) : ℝ :=
  if d.truck a then 0 else 720 / (2*(d.freq a i : ℝ))
private def maxWait {p : Parameter} (d : Input p) (a : A p) : ℝ :=
  Classical.epsilon (fun z : ℝ => (∃ i, z = waiting d a i) ∧ ∀ i, waiting d a i ≤ z)
private def frequency {p : Parameter} (d : Input p) (x : Plan p) (a : A p) : ℝ :=
  ∑ i, (d.freq a i : ℝ) * bit (x.chooseFreq a i)
private def loadOn {p : Parameter} (d : Input p) (x : Plan p) (a : A p) : ℝ :=
  ∑ k, ∑ l, if a ∈ d.path k l then x.volume k l else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ a, 0 < p.frequencies a ∧ Function.Injective (d.freq a) ∧ ∀ i, 0 < d.freq a i) ∧
    (∀ k, Function.Injective (d.path k) ∧ (∀ as, (∃ l, d.path k l = as) ↔ simplePath d k as) ∧
      0 < d.demand k ∧ 0 < d.outside k ∧ (p.competitor k = true → 0 < d.rival k))
  feasible := fun d x =>
    (∀ a, (∑ i, bit (x.chooseFreq a i)) = 1 ∧ loadOn d x a ≤ d.perTrip a * frequency d x a) ∧
    (∀ k, (∑ l, x.volume k l) + x.outsideVolume k + x.rivalVolume k = d.demand k ∧
      0 ≤ x.outsideVolume k ∧ x.outsideVolume k ≤ d.demand k * bit (x.outsideChosen k) ∧
      d.outside k - x.marginalCost k ≤ d.outside k * (1-bit (x.outsideChosen k)) ∧
      0 ≤ x.marginalCost k ∧ x.marginalCost k ≤ d.outside k ∧
      (p.competitor k = true → x.marginalCost k ≤ d.rival k ∧ 0 ≤ x.rivalVolume k ∧
        x.rivalVolume k ≤ d.demand k * bit (x.rivalChosen k) ∧
        d.rival k - x.marginalCost k ≤ d.rival k * (1 - bit (x.rivalChosen k))) ∧
      (p.competitor k = false → x.rivalChosen k = false ∧ x.rivalVolume k = 0)) ∧
    (∀ k l,
      let path := d.path k l
      let wait := (path.map (fun a => ∑ i, waiting d a i * bit (x.chooseFreq a i))).sum
      let upper := (path.map (maxWait d)).sum
      let cost := d.timeValue k * (d.travel k l + wait) + d.reliabilityValue k * d.unreliable k l
      let m := d.outside k + d.timeValue k * (d.travel k l + upper) + d.reliabilityValue k * d.unreliable k l
      0 ≤ x.volume k l ∧ x.volume k l ≤ d.demand k * bit (x.selected k l) ∧
      0 ≤ x.price k l ∧ x.price k l ≤ d.outside k ∧ 0 ≤ x.price k l + cost - x.marginalCost k ∧
      x.price k l + cost - x.marginalCost k ≤ m * (1 - bit (x.selected k l)) ∧
      d.travel k l + wait ≤ d.deadline k + (d.travel k l + upper) * (1 - bit (x.selected k l))) ∧
    (∀ k l a i, if a ∈ d.path k l ∧ d.truck a = false then
      0 ≤ x.assigned k l a i ∧ x.assigned k l a i ≤ x.volume k l ∧
      x.assigned k l a i ≤ d.demand k * bit (x.chooseFreq a i) ∧
      x.volume k l - d.demand k * (1-bit (x.chooseFreq a i)) ≤ x.assigned k l a i
      else x.assigned k l a i = 0)
  observe := fun _ x => x
  value := fun d x =>
    (∑ k, (d.demand k * x.marginalCost k - d.outside k*x.outsideVolume k - d.rival k*x.rivalVolume k)) -
    (∑ k, ∑ l, (d.timeValue k*d.travel k l + d.reliabilityValue k*d.unreliable k l + d.variableCost k l)*x.volume k l) -
    (∑ k, ∑ l, ∑ a, ∑ i, (d.timeValue k+d.waitCost)*waiting d a i*x.assigned k l a i) -
    (∑ a, (d.fixedCost a * frequency d x a + d.idlePenalty*(d.perTrip a * frequency d x a - loadOn d x a)))
  sense := .max
end
end WholeReference
