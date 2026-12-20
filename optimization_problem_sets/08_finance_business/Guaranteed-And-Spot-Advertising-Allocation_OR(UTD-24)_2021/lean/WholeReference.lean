import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  segments : Nat
  guaranteed : Nat
  spot : Nat
  extraPieces : Nat
abbrev Viewer (p : Parameter) := Fin p.segments
abbrev Guarantee (p : Parameter) := Fin p.guaranteed
abbrev Spot (p : Parameter) := Fin p.spot
abbrev Piece (p : Parameter) := Fin (p.extraPieces+1)
abbrev Knot (p : Parameter) := Fin (p.extraPieces+2)
structure Input (p : Parameter) where
  targetG : Guarantee p → Finset (Viewer p)
  targetS : Spot p → Finset (Viewer p)
  demand : Guarantee p → ℝ
  reach : Guarantee p → ℝ
  deliveryRisk : Guarantee p → ℝ
  reachRisk : Guarantee p → ℝ
  budget : Spot p → ℝ
  rate : Viewer p → Spot p → ℝ
  mean : Viewer p → ℝ
  width : Viewer p → ℝ
  people : Viewer p → Nat
  slots : ℝ
  revenueRisk : ℝ
  knots : Viewer p → Knot p → ℝ
structure Plan (p : Parameter) where
  guaranteed : Viewer p → Guarantee p → ℝ
  spot : Viewer p → Spot p → ℝ
structure Decision (p : Parameter) extends Plan p where
  x : ℝ
  h : Spot p → ℝ
  m : Viewer p → Spot p → ℝ
  hDelivery : Guarantee p → ℝ
  hReach : Guarantee p → ℝ
  mDelivery : Viewer p → Guarantee p → ℝ
  mReach : Viewer p → Guarantee p → ℝ
abbrev Value (_ : Parameter) := ℝ

def expReal (z : ℝ) : ℝ :=
  let e := sSup (Set.range fun n : Nat => ∑ k ∈ Finset.range n, |z|^k/(k.factorial:ℝ))
  if z < 0 then e⁻¹ else e
def powReal (b s : ℝ) : ℝ :=
  if b=0 then (if s=0 then 1 else 0) else expReal (s*sSup {v : ℝ | expReal v ≤ b})
def reachCurve {p : Parameter} (d : Input p) (v : Viewer p) (s a : ℝ) :=
  let pop : ℝ := d.people v
  pop-pop*powReal (1-1/pop+powReal (1-a) d.slots/pop) s
def reachLine {p : Parameter} (d : Input p) (v : Viewer p) (k : Piece p) (s a : ℝ) :=
  let lower := d.knots v k.castSucc
  let upper := d.knots v k.succ
  let mean := d.mean v
  let width := d.width v
  let height := fun u =>
    ((s-(mean-width))*reachCurve d v (mean+width) u + (mean+width-s)*reachCurve d v (mean-width) u)/(2*width)
  ((a-lower)*height upper + (upper-a)*height lower)/(upper-lower)

def tailBound (n : Nat) (gamma : ℝ) : ℝ :=
  let x := (gamma+n)/2
  let f := Nat.floor x
  ((1-x+f)*n.choose f + ∑ m ∈ Finset.range (n+1), if f < m then (n.choose m:ℝ) else 0) / (2:ℝ)^n
def calibrated (n : Nat) (risk : ℝ) : ℝ :=
  if risk < 1/(2:ℝ)^n then n else sInf {g : ℝ | 1 ≤ g ∧ g ≤ n ∧ tailBound n g ≤ risk}
def revenue {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ v, (∑ w, if v ∈ d.targetS w then x.m v w else 0) ≤ x.x) ∧
  ∀ w, x.h w-(∑ v ∈ d.targetS w, x.m v w) ≤
    ∑ v ∈ d.targetS w, d.slots*d.rate v w*(d.mean v-d.width v)*x.spot v w ∧ x.h w ≤ d.budget w ∧
    ∀ v ∈ d.targetS w, 0 ≤ x.m v w ∧ x.m v w ≤ d.slots*d.rate v w*d.width v*x.spot v w
def promises {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  ∀ j, let vs := d.targetG j
       (∑ v ∈ vs, d.slots*d.mean v*x.guaranteed v j) - (∑ v ∈ vs, x.mDelivery v j) -
         calibrated vs.card (d.deliveryRisk j)*x.hDelivery j ≥ d.demand j ∧
       (∑ v ∈ vs, x.mReach v j)-calibrated vs.card (d.reachRisk j)*x.hReach j ≥ d.reach j ∧
       0 ≤ x.hDelivery j ∧ 0 ≤ x.hReach j ∧ ∀ v ∈ vs, 0 ≤ x.mDelivery v j ∧
         d.slots*d.width v*x.guaranteed v j ≤ x.hDelivery j+x.mDelivery v j ∧
         ∀ k, let a := x.guaranteed v j
              x.mReach v j-x.hReach j ≤ reachLine d v k (d.mean v-d.width v) a ∧
              x.mReach v j ≤ reachLine d v k (d.mean v) a
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  -- The LP takes precomputed breakpoints. Only guaranteed targets need a reach curve.
  accepts := fun d => 0 < p.segments ∧ 1 ≤ d.slots ∧ 0 ≤ d.revenueRisk ∧ d.revenueRisk ≤ 1 ∧
    (∀ j, (d.targetG j).Nonempty ∧ 0 ≤ d.deliveryRisk j ∧ d.deliveryRisk j ≤ 1 ∧
      0 ≤ d.reachRisk j ∧ d.reachRisk j ≤ 1) ∧
    (∀ v, 0 ≤ d.width v ∧ ∀ j, v ∈ d.targetG j →
      0 < d.people v ∧ 0 < d.width v ∧ (d.people v = 1 → d.width v < d.mean v) ∧
      StrictMono (d.knots v) ∧ d.knots v 0 = 0 ∧ d.knots v (Fin.last _) = 1)
  feasible := fun d x => revenue d x ∧ promises d x ∧ ∀ v,
    (∀ j, (v ∈ d.targetG j → 0 ≤ x.guaranteed v j ∧ x.guaranteed v j ≤ 1) ∧
      (v ∉ d.targetG j → x.guaranteed v j=0)) ∧
    (∀ w, (v ∈ d.targetS w → 0 ≤ x.spot v w ∧ x.spot v w ≤ 1) ∧
      (v ∉ d.targetS w → x.spot v w=0)) ∧ (∑ j, x.guaranteed v j) + (∑ w, x.spot v w) ≤ 1
  observe := fun _ x => x.toPlan
  value := fun d x => -calibrated p.segments d.revenueRisk*x.x + ∑ w, x.h w
  sense := .max

end
end WholeReference
