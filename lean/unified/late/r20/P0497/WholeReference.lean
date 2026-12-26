import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.BigOperators.Fin
namespace WholeReference
noncomputable section
open MeasureTheory Classical
open scoped BigOperators ENNReal
structure Parameter where
  trucks : Nat
  nodes : Nat
  last : Nat
abbrev Truck (p : Parameter) := Fin p.trucks
abbrev Node (p : Parameter) := Fin p.nodes
abbrev Day (p : Parameter) := Fin (p.last+1)
abbrev Clock (p : Parameter) := Fin (p.last+2)
abbrev Errors (p : Parameter) := Node p → Day p → ℝ
abbrev Edge (p : Parameter) := Day p × Node p × Node p
structure Input (p : Parameter) where
  bins : Finset (Node p)
  dumps : Finset (Node p)
  depots : Finset (Node p)
  start : Truck p → Clock p → Finset (Node p)
  finish : Truck p → Day p → Finset (Node p)
  accessible : Truck p → Day p → Node p → Bool
  levels : Node p → Finset ℝ
  calendar : Node p → Finset (Finset (Day p))
  size : Node p → ℝ
  observed : Node p → ℝ
  mean : Node p → Day p → ℝ
  distance : Node p → Node p → ℝ
  time : Truck p → Node p → Node p → ℝ
  service : Node p → ℝ
  early : Node p → ℝ
  late : Node p → ℝ
  capacity : Truck p → ℝ
  hours : Truck p → Day p → ℝ
  activate : Truck p → ℝ
  mileage : Truck p → ℝ
  wage : Truck p → ℝ
  overflowFee : Node p → ℝ
  emergency : Node p → ℝ
  detour : Truck p → Node p → Day p → ℝ
  fraction : ℝ
  joint : Measure (Errors p)
  marginal : Measure ℝ
  finiteMarginal : SigmaFinite marginal
structure Plan (p : Parameter) where
  arc : Truck p → Day p → Node p → Node p → Bool
  visit : Truck p → Day p → Node p → Bool
  used : Truck p → Day p → Bool
  chosen : Node p → Finset (Day p)
  target : Node p → Day p → Option ℝ
  quantity : Truck p → Day p → Node p → ℝ
  load : Truck p → Day p → Node p → ℝ
  beginAt : Truck p → Day p → Node p → ℝ
  inventory : Node p → Clock p → ℝ
  lower : Truck p → Day p → ℝ
  upper : Truck p → Day p → ℝ
  minimum : ℝ
  maximum : ℝ
abbrev Value (_ : Parameter) := ℝ
variable {p : Parameter}
def domain (d : Input p) :=
  0 < p.trucks ∧ d.depots.Nonempty ∧ Disjoint d.bins d.dumps ∧ Disjoint d.depots (d.bins ∪ d.dumps) ∧
  (∀ i ∈ d.depots, d.service i = 0) ∧
  (∀ i ∈ d.bins, 0 ≤ d.size i ∧ ∀ z ∈ d.levels i, 0 ≤ z ∧ z ≤ d.size i) ∧
  0 ≤ d.fraction ∧ d.fraction ≤ 1 ∧
  d.joint Set.univ = 1 ∧ d.marginal Set.univ = 1 ∧ Integrable (fun x => x) d.marginal ∧
  (∫ x, x ∂d.marginal) = 0 ∧
  (∀ i ∈ d.bins, ∀ t, Measure.map (fun ξ => ξ i t) d.joint = d.marginal) ∧
  ∀ k (t : Day p), d.start k t.castSucc ⊆ d.depots ∧ d.finish k t ⊆ d.depots ∧
    d.start k t.succ ⊆ d.depots ∧ (d.finish k t ∩ d.start k t.succ).Nonempty ∧
    (d.hours k t = 0 → ∃ a ∈ d.start k t.castSucc, ∃ b ∈ d.finish k t, d.distance a b = 0)
def bit (b : Bool) : ℝ := if b then 1 else 0
def outgoing (x : Plan p) (k : Truck p) (t : Day p) (i : Node p) := ∑ j, bit (x.arc k t i j)
def incoming (x : Plan p) (k : Truck p) (t : Day p) (j : Node p) := ∑ i, bit (x.arc k t i j)
def hours (d : Input p) (x : Plan p) (k : Truck p) (t : Day p) :=
  (∑ i ∈ d.finish k t, x.beginAt k t i) - ∑ i ∈ d.start k t.castSucc, x.beginAt k t i
def nodes (d : Input p) (k : Truck p) (t : Day p) :=
  d.start k t.castSucc ∪ d.finish k t ∪ d.bins ∪ d.dumps
def route (d : Input p) (x : Plan p) (k : Truck p) (t : Day p) :=
  let a := d.start k t.castSucc
  let b := d.finish k t
  let ns := nodes d k t
  (∑ i ∈ a, outgoing x k t i) = (∑ i ∈ b, incoming x k t i) ∧
  (∀ i ∈ a, incoming x k t i = 0) ∧ (∀ i ∈ b, outgoing x k t i = 0) ∧
  (∀ t' : Day p, t.val+1=t'.val →
    (∀ i ∈ b ∩ d.start k t'.castSucc, incoming x k t i = outgoing x k t' i) ∧
    (∀ i ∈ a, ∀ j ∈ b, x.load k t j ≤ if i ∈ nodes d k t' then x.load k t' i else 0)) ∧
  (∀ i, bit (x.visit k t i) = (if i ∈ b then incoming x k t i else outgoing x k t i) ∧
    0 ≤ x.load k t i ∧ 0 ≤ x.beginAt k t i ∧
    d.early i * bit (x.visit k t i) ≤ x.beginAt k t i ∧ x.beginAt k t i ≤ d.late i * bit (x.visit k t i)) ∧
  (∀ i ∈ d.bins ∪ d.dumps, incoming x k t i = outgoing x k t i ∧
    (x.visit k t i → d.accessible k t i)) ∧
  (∀ i ∈ d.dumps ∪ b, x.load k t i = 0) ∧
  (∀ i j, (x.arc k t i j → i ∈ ns ∧ j ∈ ns ∧ i ≠ j) ∧
    (i ∈ ns → j ∈ ns → i ≠ j →
      let off := 1 - bit (x.arc k t i j)
      (j ∉ d.dumps → x.load k t i + (if j ∈ d.bins then x.quantity k t j else 0)
                        ≤ x.load k t j + d.capacity k * off) ∧
      x.beginAt k t i + d.service i + d.time k i j ≤ x.beginAt k t j +
        (d.late i + d.service i + d.time k i j) * off)) ∧
  0 ≤ x.lower k t ∧ x.lower k t ≤ hours d x k t ∧ hours d x k t ≤ x.upper k t ∧
  x.upper k t ≤ d.hours k t * bit (x.used k t)
def level (x : Plan p) (i : Node p) (t : Day p) := (x.target i t).getD 0
def stock (d : Input p) (x : Plan p) (i : Node p) :=
  x.chosen i ∈ d.calendar i ∧ x.inventory i 0 = d.observed i ∧ (∀ t, 0 ≤ x.inventory i t) ∧
  -d.observed i ≤ d.size i * (∑ k, bit (x.visit k 0 i)) ∧
  ∀ t : Day p,
    (∑ k, bit (x.visit k t i)) = (if t ∈ x.chosen i then 1 else 0) ∧
    ((x.target i t).isSome = true ↔ t ∈ x.chosen i) ∧ (∀ z, x.target i t = some z → z ∈ d.levels i) ∧
    x.inventory i t.succ = x.inventory i t.castSucc + (∑ k, x.quantity k t i) - d.mean i t ∧
    ∀ k, let m := d.size i * (if t.val = 0 then 2 else 1)
         let q := x.quantity k t i
         let v := bit (x.visit k t i)
         let delta := level x i t - x.inventory i t.castSucc
         0 ≤ q ∧ q ≤ m*v ∧ delta-m*(1-v) ≤ q ∧ q ≤ delta+d.size i*(1-v) ∧
           q ≤ x.load k t i ∧ x.load k t i ≤ d.capacity k
def feasible (d : Input p) (x : Plan p) :=
  0 ≤ x.minimum ∧ 0 ≤ x.maximum ∧ (∀ i ∈ d.bins, stock d x i) ∧
  ∀ k, x.minimum ≤ (∑ t, x.lower k t) ∧ (∑ t, x.upper k t) ≤ x.maximum ∧ ∀ t, route d x k t
def previous (x : Plan p) (i : Node p) (n : Nat) :=
  ((x.chosen i).filter fun t => t.val < n).sup Fin.val
def total (d : Input p) (i : Node p) (g n : Nat) (ξ : Errors p) :=
  ∑ t : Day p, if g ≤ t.val ∧ t.val < n then d.mean i t + ξ i t else 0
def hit (d : Input p) (i : Node p) (g n : Nat) (a : ℝ) :=
  let prev := {ξ | total d i g n ξ < a}
  let now := {ξ | a ≤ total d i g (n+1) ξ}
  if g = n then (d.joint now).toReal
  else (d.joint (prev ∩ now)).toReal / (d.joint prev).toReal
-- A service at the start of day n changes the next morning only.
def risk (d : Input p) (x : Plan p) (i : Node p) (n g : Nat) (a : ℝ) : Nat → ℝ
  | 0 => 0
  | m+1 =>
    let h := hit d i g n a
    if m = 0 then h else
    let next := (x.chosen i).filter fun t => t.val = n+1
    if next.Nonempty then risk d x i (n+1) (n+1) (∑ t ∈ next, level x i t) m
    else h * risk d x i (n+1) (n+1) (d.size i) m + (1-h)*risk d x i (n+1) g a m
def overflow (d : Input p) (x : Plan p) (i : Node p) (n : Nat) :=
  if n = 0 then (if d.observed i ≤ 0 then (1:ℝ) else 0)
  else risk d x i 0 0 (if 0 ∈ x.chosen i then level x i 0
                        else if d.observed i ≤ 0 then d.size i else d.observed i) n
def follows (d : Input p) (a b : Edge p) :=
  a.2.2 = b.2.1 ∧ ((a.2.2 ∈ d.bins ∧ a.1 = b.1) ∨ (a.2.2 ∈ d.depots ∧ a.1.val+1 = b.1.val))
def segments (d : Input p) (x : Plan p) (k : Truck p) :=
  let edges := Finset.univ.filter (fun a : Edge p => x.arc k a.1 a.2.1 a.2.2)
  let adj := fun a b => a ∈ edges ∧ b ∈ edges ∧ (follows d a b ∨ follows d b a)
  let group := fun a => (edges.filter fun b => Relation.ReflTransGen adj a b ∧ b.2.2 ∈ d.bins).image
    (fun b => (b.2.2,b.1))
  (edges.image group).filter Finset.Nonempty
def tour (d : Input p) (x : Plan p) (k : Truck p) (s : Finset (Node p × Day p)) :=
  let cost := (∑ a ∈ s, d.detour k a.1 a.2) / s.card
  let mean := ∑ a ∈ s, let g := previous x a.1 a.2.val
                       let last := ∑ t ∈ x.chosen a.1, if t.val=g then level x a.1 t else 0
                       let base := if ∃ t ∈ x.chosen a.1, t.val = g then last else d.observed a.1
                       level x a.1 a.2 - base + total d a.1 g a.2.val (fun _ _ => 0)
  let n := ∑ a ∈ s, (a.2.val - previous x a.1 a.2.val)
  letI : SigmaFinite d.marginal := d.finiteMarginal
  let law := Measure.pi (fun _ : Fin n => d.marginal)
  let fail := (law {ξ | d.capacity k < mean + ∑ j, ξ j}).toReal
  d.fraction * cost * fail
def planned (d : Input p) (x : Plan p) := ∑ k, ∑ t,
  (d.activate k * bit (x.used k t) + d.wage k * hours d x k t +
   d.mileage k * ∑ i, ∑ j, d.distance i j * bit (x.arc k t i j))
def penalty (d : Input p) (x : Plan p) := ∑ i ∈ d.bins, ∑ t : Clock p,
  (d.overflowFee i + (if ∃ u ∈ x.chosen i, u.val=t.val then 0 else d.emergency i)) * overflow d x i t.val
def failure (d : Input p) (x : Plan p) := ∑ k, ∑ s ∈ segments d x k, tour d x k s
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => planned d x + penalty d x + failure d x
  sense := .min
end
end WholeReference
