import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
namespace WholeReference
noncomputable section
open MeasureTheory Classical
open scoped BigOperators ENNReal
structure Parameter where
  nodes : Nat
  edges : Nat
  markets : Nat
  classes : Nat
  paths : Nat
  hops : Fin paths → Nat
abbrev Node (p : Parameter) := Fin p.nodes
abbrev Arc (p : Parameter) := Fin p.edges
abbrev OD (p : Parameter) := Fin p.markets
abbrev Kind (p : Parameter) := Fin p.classes
abbrev Route (p : Parameter) := Fin p.paths
abbrev Pos (p : Parameter) (r : Route p) := Fin (p.hops r + 1)
abbrev Flow (p : Parameter) := Route p → Kind p → ℝ
structure Input (p : Parameter) where
  edge : Arc p → Node p × Node p
  od : OD p → Node p × Node p
  market : Route p → OD p
  point : (r : Route p) → Pos p r → Node p
  link : (r : Route p) → Fin (p.hops r) → Arc p
  length : Arc p → ℝ
  free : Arc p → ℝ
  capacity : Arc p → ℝ
  center : Arc p → ℝ
  electric : Kind p → Bool
  risk : Kind p → ℝ → ℝ
  demand : OD p → Kind p → ℝ
  mu : Node p → ℝ
  siteCost : Node p → ℝ
  equipment : Node p → ℝ
  limit : Node p → Nat
  alpha : ℝ
  maxFlow : ℝ
  valueTime : ℝ
  coCost : ℝ
  phi : ℝ
  errors : Measure (Arc p → ℝ)
structure Plan (p : Parameter) where
  built : Node p → Bool
  units : Node p → Nat
  active : Route p → Kind p → Bool
  flow : Flow p
structure Decision (p : Parameter) extends Plan p where
  charge : (r : Route p) → Kind p → Pos p r → ℝ
abbrev Value (_ : Parameter) := ℝ
variable {p : Parameter}
def gaussian (s t : ℝ) : ℝ≥0∞ :=
  if s=0 then (if 0 ≤ t then 1 else 0)
  else let density := fun x : ℝ => Real.exp (-(x/s)^2 / 2)
       ENNReal.ofReal ((∫ x in Set.Iic t, density x) / ∫ x, density x)
def domain (d : Input p) :=
  (∀ r, 0 < p.hops r ∧ (d.point r 0,d.point r (Fin.last _)) = d.od (d.market r) ∧
    ∀ i, d.edge (d.link r i) = (d.point r i.castSucc,d.point r i.succ)) ∧
  (∀ a, 0 < d.length a ∧ 0 < d.free a ∧ 0 < d.capacity a) ∧
  (∀ n, 0 < d.mu n) ∧ (∀ w c, 0 < d.demand w c ∧ ∃ r, d.market r = w) ∧
  (∀ c, d.electric c → Monotone (d.risk c) ∧
    (∀ t, 0 ≤ d.risk c t ∧ d.risk c t ≤ 1 ∧ (t < 0 → d.risk c t = 0)) ∧
    (∀ t, ContinuousWithinAt (d.risk c) (Set.Ici t) t) ∧
    Filter.Tendsto (d.risk c) Filter.atTop (nhds 1)) ∧
  0 ≤ d.phi ∧ 0 ≤ d.alpha ∧ d.alpha ≤ 1 ∧ 0 ≤ d.maxFlow ∧
  d.errors Set.univ = 1 ∧
  ∀ t : Arc p → ℝ, d.errors {e | ∀ a, e a ≤ t a} = ∏ a, gaussian (d.phi*d.free a) (t a)
def dist (d : Input p) (r : Route p) (i j : Pos p r) :=
  ∑ k, if i.val ≤ k.val ∧ k.val < j.val then d.length (d.link r k) else 0
def stop (d : Input p) (x : Plan p) (r : Route p) (i : Pos p r) :=
  i.val = 0 ∨ i.val = p.hops r ∨ (x.built (d.point r i) = true ∧ 0 < x.units (d.point r i))
def installs (limit : Nat) (built : Bool) (n : Nat) := n ≤ if built then limit else 0
def design (d : Input p) (x : Plan p) :=
  (∀ n, installs (d.limit n) (x.built n) (x.units n)) ∧
  ∀ r c, d.electric c → x.active r c → ∀ i j, i < j → stop d x r i → stop d x r j →
    (∀ k, i < k → k < j → ¬stop d x r k) → d.risk c (dist d r i j) ≤ d.alpha
def routes (d : Input p) (x : Plan p) (f : Flow p) :=
  (∀ r c, 0 ≤ f r c ∧ f r c ≤ if x.active r c then d.maxFlow else 0) ∧
  ∀ w c, (∑ r, if d.market r = w then f r c else 0) = d.demand w c
def containsArc (d : Input p) (r : Route p) (a : Arc p) := ∃ k, d.link r k = a
def road (d : Input p) (f : Flow p) (a : Arc p) (c : Kind p) :=
  ∑ r, if containsArc d r a then f r c else 0
def travel (d : Input p) (f : Flow p) (a : Arc p) : ℝ :=
  let q := ∑ c, road d f a c
  let κ := 3*d.free a/(20*d.capacity a^4)
  d.free a + κ*q^4 + 6*κ*(d.center a)^2*q
def perceived (d : Input p) (f : Flow p) (e : Arc p → ℝ) (r : Route p) :=
  ∑ a, if containsArc d r a then travel d f a + e a else 0
def cheapest (d : Input p) (f : Flow p) (w : OD p) (e : Arc p → ℝ) :=
  sInf (perceived d f e '' {r | d.market r = w})
def lower (d : Input p) (f : Flow p) :=
  -(∑ w, ∑ c, d.demand w c * (∫ e, cheapest d f w e ∂d.errors))
def predecessors (d : Input p) (x : Plan p) (r : Route p) (c : Kind p) (j : Pos p r) :=
  Finset.univ.filter fun i => i < j ∧ stop d x r i ∧ d.risk c (dist d r i j) < d.alpha
def backward (d : Input p) (x : Decision p) :=
  ∀ r c, d.electric c → x.charge r c (Fin.last _) = x.flow r c ∧
    ∀ i, stop d x.toPlan r i → 0 ≤ x.charge r c i ∧
      (0 < i.val → 0 < x.charge r c i → (predecessors d x.toPlan r c i).Nonempty) ∧
      (i.val < p.hops r → x.charge r c i = ∑ j,
         let a := predecessors d x.toPlan r c j
         if stop d x.toPlan r j ∧ i ∈ a then x.charge r c j / a.card else 0)
def inflow (d : Input p) (x : Decision p) (n : Node p) :=
  ∑ r, ∑ c, ∑ i : Pos p r, if d.electric c ∧ 0 < i.val ∧ i.val < p.hops r ∧
    stop d x.toPlan r i ∧ d.point r i = n then x.charge r c i else 0
def stable (d : Input p) (x : Decision p) :=
  ∀ n, let q := inflow d x n
       q = 0 ∨ (0 < q ∧ q < x.units n * d.mu n)
def coeff (mu q : ℝ) : Nat → ℝ
  | 0 => 1
  | j+1 => 1 + mu/q*(j+1:ℕ)*coeff mu q j
def station (d : Input p) (x : Decision p) (n : Node p) :=
  let q := inflow d x n
  let μ := d.mu n
  let gap := x.units n * μ - q
  if q = 0 then 0 else q*(1/μ + q/(gap^2*(coeff μ q (x.units n - 1) + q/gap)))
def expense (d : Input p) (x : Decision p) :=
  (∑ n, ((if x.built n then d.siteCost n else 0) + x.units n * d.equipment n +
    d.valueTime * station d x n)) +
  ∑ a, let t := travel d x.flow a
       let gas := ∑ c, if d.electric c then 0 else road d x.flow a c
       d.valueTime * (∑ c, road d x.flow a c)*t +
         d.coCost * gas * (11063927/1000000) * t * Real.exp ((8493/1000000)*d.length a/t)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p
  accepts := domain
  feasible := fun d x => design d x.toPlan ∧ routes d x.toPlan x.flow ∧
    (∀ f, routes d x.toPlan f → lower d x.flow ≤ lower d f) ∧ backward d x ∧ stable d x
  observe := fun _ x => x.toPlan
  value := expense
  sense := .min
end
end WholeReference
