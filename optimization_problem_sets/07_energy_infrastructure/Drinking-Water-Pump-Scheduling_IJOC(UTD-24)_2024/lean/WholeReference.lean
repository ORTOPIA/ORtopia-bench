import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev Dir := Bool -- true is the forward flow direction
inductive NodeKind | demand | reservoir | tank deriving DecidableEq
inductive LinkKind | pipe | valve | pump deriving DecidableEq
structure Parameter where
  nodes : Nat
  links : Nat
  extraPeriods : Nat
  extraPoints : Fin links → Fin (extraPeriods+1) → Dir → Nat
abbrev Node (p : Parameter) := Fin p.nodes
abbrev Link (p : Parameter) := Fin p.links
abbrev Time (p : Parameter) := Fin (p.extraPeriods+1)
abbrev Date (p : Parameter) := Fin (p.extraPeriods+2)
abbrev Point {p : Parameter} (e : Link p) (t : Time p) (s : Dir) := Fin (p.extraPoints e t s+2)

structure Input (p : Parameter) where
  node : Node p → NodeKind
  link : Link p → LinkKind
  source : Link p → Node p
  dest : Link p → Node p
  loHead : Node p → Date p → ℝ
  hiHead : Node p → Date p → ℝ
  prescribed : Node p → Date p → ℝ
  bottom : Node p → Date p → ℝ
  demand : Node p → Time p → ℝ
  minTankFlow : Node p → Time p → ℝ
  maxTankFlow : Node p → Time p → ℝ
  diameter : Node p → ℝ
  initialVolume : Node p → ℝ
  low : Link p → Time p → ℝ
  high : Link p → Time p → ℝ
  dirLow : Link p → Time p → Dir → ℝ
  length : Link p → ℝ
  resistance : Link p → ℝ
  pumpA : Link p → ℝ
  pumpB : Link p → ℝ
  pumpC : Link p → ℝ
  rate : Link p → Time p → ℝ
  fee : Link p → Time p → ℝ
  maxStarts : Link p → Nat
  minOn : ℝ
  minOff : ℝ
  stamp : Time p → ℝ
  duration : Time p → ℝ
  point : (e : Link p) → (t : Time p) → (s : Dir) → Point e t s → ℝ
structure Plan (p : Parameter) where
  head : Node p → Date p → ℝ
  flow : Link p → Time p → ℝ
  running : Link p → Time p → Bool
structure Decision (p : Parameter) extends Plan p where
  direction : Link p → Time p → Bool
  start : Link p → Time p → Bool
  stop : Link p → Time p → Bool
  drop : Link p → Time p → Dir → ℝ
  gain : Link p → Time p → ℝ
  part : (e : Link p) → (t : Time p) → (s : Dir) → Point e t s → ℝ
  segment : (e : Link p) → (t : Time p) → (s : Dir) → Point e t s → Bool
abbrev Value (_ : Parameter) := ℝ

-- π/4 is the supremum of the paired (increasing) partial Leibniz sums.
def quarterPi : ℝ := sSup (Set.range fun n : Nat =>
  ∑ k ∈ Finset.range n, ((1:ℝ)/(4*k+1)-1/(4*k+3)))
def expReal (z : ℝ) : ℝ :=
  let e := sSup (Set.range fun n : Nat => ∑ k ∈ Finset.range n, |z|^k/(k.factorial:ℝ))
  if z < 0 then e⁻¹ else e
def power (b x : ℝ) : ℝ :=
  if b = 0 then (if x = 0 then 1 else 0) else
    expReal (x*sSup {z : ℝ | expReal z ≤ b})
def box (a x b : ℝ) := a ≤ x ∧ x ≤ b
def bit (b : Bool) : ℝ := if b then 1 else 0
def volume {p : Parameter} (d : Input p) (x : Plan p) (i : Node p) (t : Date p) :=
  quarterPi*(d.diameter i)^2*(x.head i t-d.bottom i t)
def nodeFlow {p : Parameter} (d : Input p) (x : Plan p) (i : Node p) (t : Time p) : ℝ :=
  (∑ e, if d.source e = i then x.flow e t else 0)-(∑ e, if d.dest e = i then x.flow e t else 0)
def nodesOK {p : Parameter} (d : Input p) (x : Decision p) (i : Node p) : Prop :=
  (∀ t, box (d.loHead i t) (x.head i t) (d.hiHead i t) ∧ (d.node i = .reservoir → x.head i t = d.prescribed i t)) ∧
  (d.node i = .tank → volume d x.toPlan i 0 = d.initialVolume i ∧ d.initialVolume i ≤ volume d x.toPlan i (Fin.last _)) ∧
  ∀ t, let q := nodeFlow d x.toPlan i t
       let outD := (Finset.univ.filter fun e => d.source e = i).card
       let inD := (Finset.univ.filter fun e => d.dest e = i).card
       let outY := ∑ e, if d.source e = i then bit (x.direction e t) else 0
       let inY := ∑ e, if d.dest e = i then bit (x.direction e t) else 0
       (d.node i = .tank → box (d.minTankFlow i t) q (d.maxTankFlow i t) ∧
         volume d x.toPlan i t.succ = volume d x.toPlan i t.castSucc-d.duration t*q) ∧
       (d.node i = .reservoir → 0 ≤ q ∧ 1 ≤ outY) ∧
       (d.node i = .demand → q = d.demand i t ∧ (0 < q → 1 ≤ outY) ∧ (q < 0 → 1 ≤ inY+(outD:ℝ)-outY) ∧
         (q = 0 → outD=1 → inD=1 → inY-outY=0) ∧
         (q = 0 → ((outD=2 ∧ inD=0) ∨ (outD=0 ∧ inD=2)) → inY+outY=1))
def dirFlow (q : ℝ) (s : Dir) := max 0 (if s then q else -q)
def dirFlag (b s : Bool) := if s then bit b else 1-bit b
def localArc {p : Parameter} (d : Input p) (x : Decision p) (e : Link p) (t : Time p) : Prop :=
  let i := d.source e
  let j := d.dest e
  let h := x.head i t.castSucc-x.head j t.castSucc
  let hlo := d.loHead i t.castSucc-d.hiHead j t.castSucc
  let hhi := d.hiHead i t.castSucc-d.loHead j t.castSucc
  let z := bit (x.running e t)
  let q := x.flow e t
  (∀ s, let y := dirFlag (x.direction e t) s
        let upper := max 0 (if s then d.high e t else -d.low e t)
        box (d.dirLow e t s*y) (dirFlow q s) (upper*y)) ∧
  (d.link e = .valve → box (d.low e t*z) q (d.high e t*z) ∧ box ((1-z)*hlo) h ((1-z)*hhi)) ∧
  (d.link e = .pump → box (d.dirLow e t true*z) q (d.high e t*z) ∧ dirFlow q false = 0 ∧ 0 ≤ x.gain e t ∧
    box ((1-z)*hlo) (h+x.gain e t) ((1-z)*hhi)) ∧
  (d.link e = .pipe → x.running e t = false ∧ x.drop e t true-x.drop e t false=h ∧
    ∀ s, box 0 (x.drop e t s) (dirFlag (x.direction e t) s * max 0 (if s then hhi else -hlo)))
def pumpTime {p : Parameter} (d : Input p) (x : Decision p) (e : Link p) : Prop :=
  (∑ t, bit (x.start e t)) ≤ d.maxStarts e ∧
  ∀ t u : Time p,
    (t.val+1=u.val → bit (x.running e u)-bit (x.running e t) ≤ bit (x.start e u) ∧
                       bit (x.running e t)-bit (x.running e u) ≤ bit (x.stop e u)) ∧
    (d.stamp t ≤ d.stamp u → d.stamp u ≤ d.stamp t+d.minOn → bit (x.start e t) ≤ bit (x.running e u)) ∧
    (d.stamp t ≤ d.stamp u → d.stamp u ≤ d.stamp t+d.minOff → bit (x.running e u) ≤ 1-bit (x.stop e t))
def envelope {p : Parameter} (d : Input p) (x : Decision p) (e : Link p) (t : Time p) (s : Dir) : Prop :=
  let pump := decide (d.link e = .pump)
  let z := if pump then bit (x.running e t) else dirFlag (x.direction e t) s
  let q := dirFlow (x.flow e t) s
  let off := if pump then d.pumpA e else 0
  let coef := if pump then d.pumpB e else d.resistance e
  let exponent := if pump then d.pumpC e else (1852:ℝ)/1000
  let val := if pump then x.gain e t else x.drop e t s/d.length e
  let points := d.point e t s
  let f := fun b => off+coef*power b exponent
  let weights := x.part e t s
  let intervals := x.segment e t s
  let interp := ∑ i, (f (points i))*weights i
  q = (∑ i, points i*weights i) ∧ (∑ i, weights i)=z ∧ intervals 0 = false ∧ (∑ i, bit (intervals i))=z ∧
  (if pump then interp ≤ val else val ≤ interp) ∧
  ∀ i, let b := points i
       let tangent := f b*z + coef*exponent*power b (exponent-1)*(q-b*z)
       box 0 (weights i) 1 ∧ (if pump then val ≤ tangent else tangent ≤ val) ∧
       weights i ≤ bit (intervals i) + ∑ j : Point e t s, if i.val+1=j.val then bit (intervals j) else 0
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => (∀ e, (d.link e = .pipe → 0 < d.length e) ∧
    (d.link e = .pump → 0 < d.pumpA e ∧ d.pumpB e < 0 ∧ 0 < d.pumpC e)) ∧
    (∀ e t s, 0 ≤ d.dirLow e t s ∧ (d.link e = .pump → 0 < d.dirLow e t true ∧ d.dirLow e t false = 0 ∧ 0 ≤ d.low e t) ∧
      ((d.link e = .pipe ∨ (d.link e = .pump ∧ s=true)) →
        (∀ i, 0 ≤ d.point e t s i ∧ (d.link e = .pump → d.point e t s i=0 → 1 ≤ d.pumpC e)) ∧
        StrictMono (d.point e t s))) ∧ ∀ i t, d.node i = .tank → d.bottom i t ≤ d.loHead i t
  feasible := fun d x => (∀ i, nodesOK d x i) ∧ (∀ e t, localArc d x e t) ∧
    (∀ e, d.link e = .pump → pumpTime d x e) ∧
    ∀ e t s, (d.link e = .pipe ∨ (d.link e = .pump ∧ s=true)) → envelope d x e t s
  observe := fun _ x => x.toPlan
  value := fun d x => ∑ t, ∑ e, if d.link e = .pump then d.rate e t*x.flow e t + d.fee e t*bit (x.running e t) else 0
  sense := .min

end
end WholeReference
