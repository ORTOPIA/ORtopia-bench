import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  extraCars : Nat
  horizon : Nat
  samples : Nat
abbrev Car (p : Parameter) := Fin (p.extraCars+1)
abbrev T (p : Parameter) := Fin p.horizon
abbrev Date (p : Parameter) := Fin (p.horizon+1)
abbrev Sample (p : Parameter) := Fin p.samples
abbrev Features := Fin 2 → ℝ
structure Input (p : Parameter) where
  dt : ℝ
  accelWeight : ℝ
  leadWeight : ℝ
  followWeight : ℝ
  safeDistance : ℝ
  probability : ℝ
  quantile : ℝ
  loSpeed : ℝ
  hiSpeed : ℝ
  loAccel : ℝ
  hiAccel : ℝ
  startPos : Car p → ℝ
  startSpeed : Car p → ℝ
  reference : Date p → ℝ
  humanPos : ℝ
  humanSpeed : ℝ
  oldHuman : Fin 4 → ℝ -- index 0 = k-1
  oldLast : Fin 4 → ℝ -- index 0 = k-1
  ar : Fin 4 → ℝ
  exogenous : Fin 4 → ℝ
  sample : Sample p → Features
  discrepancy : Sample p → ℝ
  kernelScale : ℝ
  noiseVariance : ℝ
  metric : Fin 2 → Fin 2 → ℝ
  metricInverse : Fin 2 → Fin 2 → ℝ
  gramInverse : Sample p → Sample p → ℝ
abbrev Plan (p : Parameter) := T p → Car p → ℝ
structure Decision (p : Parameter) where
  accel : Plan p
  pos : Date p → Car p → ℝ
  speed : Date p → Car p → ℝ
  nominalHuman : T p → ℝ
  mean : Date p → ℝ
  variance : Date p → ℝ
abbrev Value (_ : Parameter) := ℝ

def exponential (z : ℝ) : ℝ :=
  let e := sSup (Set.range fun n : Nat => ∑ k ∈ Finset.range n, |z|^k/(k.factorial:ℝ))
  if z < 0 then e⁻¹ else e
def kernel {p : Parameter} (d : Input p) (u v : Features) :=
  d.kernelScale * exponential (-(∑ i, ∑ j, (u i-v i)*d.metricInverse i j*(u j-v j))/2)
def gram {p : Parameter} (d : Input p) (i j : Sample p) :=
  kernel d (d.sample i) (d.sample j) + if i=j then d.noiseVariance else 0
def inverse {n : Nat} (a b : Fin n → Fin n → ℝ) :=
  ∀ i j, (∑ k, a i k*b k j) = (if i=j then 1 else 0) ∧ (∑ k, b i k*a k j) = (if i=j then 1 else 0)
def prediction {p : Parameter} (d : Input p) (v : Features) :=
  ∑ i, ∑ j, kernel d v (d.sample i)*d.gramInverse i j*d.discrepancy j
def uncertainty {p : Parameter} (d : Input p) (v : Features) :=
  kernel d v v - ∑ i, ∑ j, kernel d v (d.sample i)*d.gramInverse i j*kernel d (d.sample j) v
def lag {p : Parameter} (d : Input p) (x : Decision p) (t : T p) (i : Fin 4) : Features :=
  if h : i.val < t.val then
    let prev : T p := ⟨t.val-1-i.val, by omega⟩
    fun m => if m=0 then x.nominalHuman prev else x.speed prev.castSucc (Fin.last _)
  else
    let old : Fin 4 := ⟨i.val-t.val, by omega⟩
    fun m => if m=0 then d.oldHuman old else d.oldLast old

-- The globally convergent integral of the normal-density power series pins
-- the supplied quantile to exactly the printed probability.
def normalQuantile (z prob : ℝ) : Prop :=
  let pi := 4*sSup (Set.range fun n : Nat => ∑ k ∈ Finset.range n, ((1:ℝ)/(4*k+1)-1/(4*k+3)))
  let partialSum := fun n : Nat => (1:ℝ)/2 + (∑ k ∈ Finset.range n,
    (-1:ℝ)^k*z^(2*k+1)/((2:ℝ)^k*(k.factorial:ℝ)*(2*k+1)))/Real.sqrt (2*pi)
  ∀ e : ℝ, 0 < e → ∃ n : Nat, ∀ k, n ≤ k → |partialSum k-prob| < e

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < p.horizon ∧ 0 < d.dt ∧ 0 < d.accelWeight ∧ 0 < d.leadWeight ∧ 0 < d.followWeight ∧
    0 < d.probability ∧ d.probability < 1 ∧ normalQuantile d.quantile d.probability ∧
    inverse d.metric d.metricInverse ∧ inverse (gram d) d.gramInverse ∧
    d.humanSpeed = ∑ i, (-d.ar i*d.oldHuman i+d.exogenous i*d.oldLast i)
  feasible := fun d x => (∀ c, x.pos 0 c=d.startPos c ∧ x.speed 0 c=d.startSpeed c) ∧
    x.mean 0=d.humanPos ∧ x.variance 0=0 ∧
    (∀ t c, d.loSpeed ≤ x.speed t c ∧ x.speed t c ≤ d.hiSpeed ∧
      (∀ j : Car p, j.val+1=c.val → d.safeDistance ≤ x.pos t j-x.pos t c)) ∧
    (∀ t, 0 ≤ x.variance t ∧ d.safeDistance+d.quantile*Real.sqrt (x.variance t) ≤ x.pos t (Fin.last _)-x.mean t) ∧
    ∀ t, (∀ c, d.loAccel ≤ x.accel t c ∧ x.accel t c ≤ d.hiAccel ∧
      x.speed t.succ c=x.speed t.castSucc c+d.dt*x.accel t c ∧ x.pos t.succ c=x.pos t.castSucc c+d.dt*x.speed t.castSucc c) ∧
      x.nominalHuman t = (∑ i, (-d.ar i*lag d x t i 0 + d.exogenous i*lag d x t i 1)) ∧
      x.mean t.succ=x.mean t.castSucc + d.dt*x.nominalHuman t + d.dt*prediction d (lag d x t 0) ∧
      x.variance t.succ=x.variance t.castSucc+d.dt^2*uncertainty d (lag d x t 0)
  observe := fun _ x => x.accel
  value := fun d x => ∑ t, ((∑ c, d.accelWeight*(x.accel t c)^2) + d.leadWeight*(x.speed t.succ 0-d.reference t.succ)^2 +
    ∑ c, ∑ j : Car p, if j.val+1=c.val then d.followWeight*(x.speed t.succ c-x.speed t.succ j)^2 else 0)
  sense := .min

end
end WholeReference
