import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  horizon : Nat
abbrev Stage (p : Parameter) := Fin (p.horizon+1)
abbrev Date (p : Parameter) := Fin (p.horizon+2)
abbrev Vec (n : Nat) := Fin n → ℝ
abbrev Mat (n : Nat) := Fin n → Fin n → ℝ
structure Input (p : Parameter) where
  step : Nat
  redStart : ℝ
  redEnd : ℝ
  dt : ℝ
  minGapTime : ℝ
  jamSpacing : ℝ
  limit : ℝ
  loAccel : ℝ
  hiAccel : ℝ
  gammaOne : ℝ
  gammaTwo : ℝ
  gammaThree : ℝ
  gammaFour : ℝ
  current : Vec 2
  mean : Stage p → Vec 4
  covariance : Stage p → Mat 4
  precedingMean : Stage p → Vec 2
  signalCov : Stage p → Mat 2
  safeCov : Stage p → Mat 2
abbrev Plan (p : Parameter) := Stage p → ℝ
structure Decision (p : Parameter) where
  accel : Plan p
  state : Date p → Vec 2
  Q : Stage p → Mat 4
  P : Stage p → Mat 4
  vector : Stage p → Vec 4
  r : Stage p → ℝ
  s : Stage p → ℝ
  liftedAction : Stage p → ℝ
  liftedState : Stage p → Mat 2
abbrev Value (_ : Parameter) := ℝ

def dot {n : Nat} (x y : Vec n) : ℝ := ∑ i, x i*y i
def act {n : Nat} (a : Mat n) (x : Vec n) : Vec n := fun i => ∑ j, a i j*x j
def frob {n : Nat} (a b : Mat n) : ℝ := ∑ i, ∑ j, a i j*b i j
def sym {n : Nat} (a : Mat n) := ∀ i j, a i j=a j i
def psd {n : Nat} (a : Mat n) := sym a ∧ ∀ x, 0 ≤ dot x (act a x)
-- Quadratic characterization of a real symmetric bordered positive semidefinite matrix.
def bordered {n : Nat} (a : Mat n) (b : Vec n) (c : ℝ) :=
  sym a ∧ ∀ z : Vec n, ∀ f : ℝ, 0 ≤ dot z (act a z)+2*f*dot b z+f^2*c
def stageOK {p : Parameter} (d : Input p) (x : Decision p) (t : Stage p) : Prop :=
  let z := x.state t.castSucc
  let next := x.state t.succ
  let a := x.accel t
  let tau := d.minGapTime
  let moment := d.mean t
  let q := fun i => -x.vector t i-act (x.Q t) moment i
  let left := fun i j => x.Q t i j - if i=j then 1 else 0
  let cross := fun (i : Fin 4) => q i/2 +
    (if i=0 then z 0+tau*z 1 else if i=1 then z 1 else if i=2 then z 0 else z 1)
  let lift := x.liftedState t
  let trace := 2*lift 0 0+tau*lift 1 0+tau*lift 0 1+(tau^2+2)*lift 1 1
  let var := fun (g : ℝ) (sigma : Mat 2) => Real.sqrt (g/(1-g)*sigma 0 0)
  psd (x.Q t) ∧ 0 ≤ x.r t ∧ bordered (x.P t) (x.vector t) (x.s t) ∧ psd lift ∧
  0 ≤ x.liftedAction t ∧ bordered left cross (x.r t-trace-x.liftedAction t) ∧
  (d.redStart ≤ (d.step+t.val:Nat) → (d.step+t.val:Nat) ≤ d.redEnd →
      var d.gammaOne (d.signalCov t)+z 0-d.precedingMean t 0 ≤ -d.jamSpacing) ∧
  var d.gammaTwo (d.safeCov t)+z 0+tau*z 1-d.precedingMean t 0 ≤ -d.jamSpacing ∧
  next 0=z 0+d.dt*z 1+d.dt^2/2*a ∧ next 1=z 1+d.dt*a ∧
  d.loAccel ≤ a ∧ a ≤ d.hiAccel ∧ z 1 ≤ d.limit

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < d.step ∧ 0 < d.dt ∧ 0 < d.gammaOne ∧ d.gammaOne < 1 ∧
    0 < d.gammaTwo ∧ d.gammaTwo < 1 ∧ 0 ≤ d.gammaThree ∧ 1 ≤ d.gammaFour ∧
    ∀ t, psd (d.covariance t) ∧ psd (d.signalCov t) ∧ psd (d.safeCov t)
  feasible := fun d x => x.state 0=d.current ∧ ∀ t, stageOK d x t
  observe := fun _ x => x.accel
  value := fun d x => ∑ t, (d.gammaFour*frob (d.covariance t) (x.Q t) -
    dot (d.mean t) (act (x.Q t) (d.mean t)) + x.r t + frob (d.covariance t) (x.P t) -
    2*dot (d.mean t) (x.vector t) + d.gammaThree*x.s t)
  sense := .min

end
end WholeReference
