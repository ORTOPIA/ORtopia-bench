import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  requests : Nat
  vehicles : Nat
abbrev I (p : Parameter) := Fin p.requests
abbrev K (p : Parameter) := Fin p.vehicles
abbrev C (p : Parameter) := I p × Bool
abbrev N (p : Parameter) := Sum (Fin 4) (C p)
private def pick {p : Parameter} (i : I p) : N p := .inr (i,false)
private def dropOff {p : Parameter} (i : I p) : N p := .inr (i,true)
private def leftEnd {p : Parameter} (q : Fin 4) : N p := .inl q
private def firstFrom {p : Parameter} : N p → Bool
  | .inl b => b == 0
  | .inr (_,b) => !b
private def firstTo {p : Parameter} : N p → Bool
  | .inl b => b == 1
  | .inr (_,b) => !b
private def secondFrom {p : Parameter} : N p → Bool
  | .inl b => b == 2
  | .inr (_,b) => b
private def secondTo {p : Parameter} : N p → Bool
  | .inl b => b == 3
  | .inr (_,b) => b
structure Input (p : Parameter) where
  arc : N p → N p → Bool
  time : N p → N p → ℝ
  cost : N p → N p → K p → ℝ
  people : I p → ℝ
  cap : K p → ℝ
  early : N p → ℝ
  late : N p → ℝ
  legLimit : K p → ℝ
  rideLimit : ℝ
  fixedHandling : ℝ
  perPassenger : ℝ
  threshold : ℝ
  crowdFactor : ℝ
  bigM : ℝ
structure Plan (p : Parameter) where
  takes : N p → N p → K p → Bool
  unload : I p → K p → Bool
  reload : I p → K p → Bool
  anyUnload : K p → Bool
  anyReload : K p → Bool
  actual : N p → K p → ℝ
  perceived : N p → K p → ℝ
  load : N p → K p → ℝ
  doneUnloading : K p → ℝ
  ready : K p → ℝ
  available : I p → ℝ
  ride : I p → ℝ
  unifiedActual : C p → ℝ
  unifiedPerceived : C p → ℝ
  loadSlack : N p → N p → K p → ℝ
  timeSlack : N p → N p → K p → ℝ
  actualLink : N p → C p → K p → ℝ
  perceivedLink : N p → C p → K p → ℝ
  excess : N p → K p → ℝ
  side : N p → K p → Bool
  factor : N p → K p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def demand {p : Parameter} (d : Input p) : N p → ℝ
  | .inl _ => 0
  | .inr (r,_) => d.people r
private def route {p : Parameter} (x : Plan p) (i j : N p) (k : K p) := bit (x.takes i j k)
private def sends {p : Parameter} (x : Plan p) (i : N p) (k : K p) := ∑ j, route x i j k
private def receives {p : Parameter} (x : Plan p) (i : N p) (k : K p) := ∑ j, route x j i k
private def picked {p : Parameter} (d : Input p) (x : Plan p) (k : K p) := ∑ r, d.people r * sends x (pick r) k
private def delivered {p : Parameter} (d : Input p) (x : Plan p) (k : K p) := ∑ r, d.people r * sends x (dropOff r) k
private def symmetricBound (slack radius : ℝ) : Prop := -radius ≤ slack ∧ slack ≤ radius
private def flows {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i : C p, (∑ k, sends x (.inr i) k) = 1) ∧
  (∀ k, picked d x k ≤ d.cap k ∧ delivered d x k ≤ d.cap k ∧
    sends x (leftEnd 0) k = 1 ∧ receives x (leftEnd 1) k = 1 ∧
    sends x (leftEnd 2) k = 1 ∧ receives x (leftEnd 3) k = 1 ∧
    ∀ i : C p, sends x (.inr i) k = receives x (.inr i) k) ∧
  (∀ i : C p, ∀ k, let n : N p := .inr i
    d.early n + (∑ j, max 0 (d.early j-d.early n+d.time n j)*route x j n k) ≤ x.actual n k ∧
    x.actual n k ≤ d.late n + ∑ j, max 0 (d.late n-d.late j+d.time n j)*route x n j k)
private def exchange {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ r k, let u := bit (x.unload r k)
          let v := bit (x.reload r k)
          u-v = (∑ j : N p, if firstTo j then route x (pick r) j k else 0) -
                (∑ j : N p, if secondTo j then route x (dropOff r) j k else 0) ∧
          u+v ≤ 1 ∧ x.available r - d.bigM*(1-v) ≤ x.ready k ∧
          x.doneUnloading k - d.bigM*(1-u) ≤ x.available r) ∧
  (∀ k, let su := ∑ r, bit (x.unload r k)
        let sv := ∑ r, bit (x.reload r k)
        su / d.bigM ≤ bit (x.anyUnload k) ∧ bit (x.anyUnload k) ≤ su ∧
        sv / d.bigM ≤ bit (x.anyReload k) ∧ bit (x.anyReload k) ≤ sv ∧
        0 ≤ x.doneUnloading k ∧ 0 ≤ x.ready k ∧ x.doneUnloading k ≤ x.ready k ∧
        x.doneUnloading k = x.actual (leftEnd 1) k + d.fixedHandling*bit (x.anyUnload k) +
          d.perPassenger*(∑ r, d.people r * bit (x.unload r k)) ∧
        x.actual (leftEnd 2) k = x.ready k + d.fixedHandling*bit (x.anyReload k) +
          d.perPassenger*(∑ r, d.people r * bit (x.reload r k)) ∧
        x.actual (leftEnd 1) k - x.actual (leftEnd 0) k ≤ d.legLimit k ∧
        x.actual (leftEnd 3) k - x.actual (leftEnd 2) k ≤ d.legLimit k)
private def loadAndTime {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i k, let overflow := x.load i k - d.threshold * d.cap k
          let side := bit (x.side i k)
          0 ≤ x.load i k ∧ x.load i k ≤ d.cap k ∧
          0 ≤ x.excess i k ∧ overflow ≤ x.excess i k ∧ x.excess i k ≤ overflow+d.bigM*side ∧
          x.excess i k ≤ d.bigM*(1-side) ∧ 1 ≤ x.factor i k ∧ x.factor i k = 1+d.crowdFactor*x.excess i k ∧
          0 ≤ x.actual i k ∧ d.early i ≤ x.actual i k ∧ x.actual i k ≤ d.late i ∧ 0 ≤ x.perceived i k) ∧
  (∀ k, x.load (leftEnd 0) k = 0 ∧ x.load (leftEnd 2) k = delivered d x k ∧
    x.perceived (leftEnd 0) k = x.actual (leftEnd 0) k ∧
    x.perceived (leftEnd 2) k = x.actual (leftEnd 2) k + (x.perceived (leftEnd 1) k - x.actual (leftEnd 1) k)) ∧
  (∀ i j k, d.arc i j = true →
    let m := d.bigM * (1-route x i j k)
    x.actual i k + d.time i j - m ≤ x.actual j k ∧ symmetricBound (x.loadSlack i j k) m ∧
    (firstFrom i = true → x.load j k + x.loadSlack i j k = x.load i k + demand d j) ∧
    (secondFrom i = true → x.load j k + x.loadSlack i j k = x.load i k - demand d j) ∧
    symmetricBound (x.timeSlack i j k) m ∧
    x.perceived j k + x.timeSlack i j k = x.actual j k + (x.perceived i k - x.actual i k) +
      d.time i j * x.factor i k - d.time i j) ∧
  (∀ r, 0 ≤ x.available r ∧ 0 ≤ x.ride r ∧ x.ride r ≤ d.rideLimit ∧
     x.ride r = x.unifiedPerceived (r,true) - x.unifiedPerceived (r,false)) ∧
  (∀ j, 0 ≤ x.unifiedActual j ∧ 0 ≤ x.unifiedPerceived j ∧
    ∀ i k, d.arc i (.inr j) = true →
      let m := d.bigM*(1-route x i (.inr j) k)
      symmetricBound (x.actualLink i j k) m ∧ symmetricBound (x.perceivedLink i j k) m ∧
      x.unifiedActual j + x.actualLink i j k = x.actual (.inr j) k ∧
      x.unifiedPerceived j + x.perceivedLink i j k = x.perceived (.inr j) k)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.bigM ∧ (∀ r, 0 ≤ d.people r) ∧ (∀ k, 0 ≤ d.cap k) ∧
    (∀ i j, d.arc i j = true → i ≠ j ∧
      ((firstFrom i = true ∧ firstTo j = true) ∨ (secondFrom i = true ∧ secondTo j = true))) ∧
    d.arc (leftEnd 0) (leftEnd 1) = false ∧ d.arc (leftEnd 2) (leftEnd 3) = false
  feasible := fun d x => flows d x ∧ exchange d x ∧ loadAndTime d x ∧
    (∀ i j k, d.arc i j = false → x.takes i j k = false ∧ x.loadSlack i j k = 0 ∧ x.timeSlack i j k = 0) ∧
    (∀ i j k, d.arc i (.inr j) = false → x.actualLink i j k = 0 ∧ x.perceivedLink i j k = 0)
  observe := fun _ x => x
  value := fun d x => ∑ k, ∑ i, ∑ j, d.cost i j k * route x i j k
  sense := .min
end
end WholeReference
