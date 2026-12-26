import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.NormNum
namespace Audit528
noncomputable section
open Set MeasureTheory
open scoped ENNReal
inductive Rates
  | fixed (time km : ℝ)
  | coefficients (a b c e f : ℝ)
structure Data where
  L : ℝ
  W : ℝ
  ht : ℝ
  vw : ℝ
  vi : ℝ
  theta : ℝ
  K : ℝ
  lo : ℝ
  hi : ℝ
  dwell : ℝ
  off : ℝ
  board : ℝ
  ft : ℝ
  tf : ℝ
  site : ℝ
  rates : Rates
  pickup : ℝ → ℝ → ℝ
  drop : ℝ → ℝ → ℝ
def prices (d : Data) : ℝ × ℝ :=
  match d.rates with
  | .fixed m v => (m,v)
  | .coefficients a b c e f => (a+b*d.K+c*d.theta,e+f*d.K)
structure Design where
  s : ℝ → ℝ
  hp : ℝ → ℝ
  hd : ℝ → ℝ
  b : ℝ → ℝ → ℝ
def flow (d : Data) (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  ∫ z in Icc y d.W, f x z
def perLine (d : Data) (f : ℝ → ℝ) :=
  ∫⁻ x in Icc (0:ℝ) d.L, ENNReal.ofReal (f x)
def area (d : Data) (f : ℝ → ℝ → ℝ) :=
  ∫⁻ x in Icc (0:ℝ) d.L, ∫⁻ y in Icc (0:ℝ) d.W, ENNReal.ofReal (f x y)
def total (d : Data) (f : ℝ → ℝ → ℝ) :=
  ∫ x in Icc (0:ℝ) d.L, flow d f x 0
def feasible (d : Data) (z : Design) :=
  (∀ x ∈ Icc (0:ℝ) d.L, 0 < z.s x ∧ 0 < z.hp x ∧ 0 < z.hd x ∧
    (∀ y ∈ Icc (0:ℝ) d.W, 0 < z.b x y) ∧
    flow d d.pickup x 0 * z.s x * z.hp x ≤ d.K ∧
    flow d d.drop x 0 * z.s x * z.hd x ≤ d.K ∧
    z.hp x ∈ Icc d.lo d.hi ∧ z.hd x ∈ Icc (max d.lo d.ht) d.hi) ∧
  Measurable z.s ∧ Measurable z.hp ∧ Measurable z.hd ∧ Measurable (Function.uncurry z.b) ∧
  perLine d (fun x => z.s x+z.hp x+z.hd x) + area d z.b < ⊤
def freq (z : Design) (x : ℝ) := 1/z.hp x + 1/z.hd x
def walk (d : Data) (z : Design) :=
  area d fun x y => (z.s x + z.b x y)/(4*d.vw)*(d.pickup x y+d.drop x y)
def waitCost (d : Data) (z : Design) :=
  (area d fun x y => (z.hp x/2+d.off*z.s x*z.hp x*flow d d.pickup x 0/2+d.ft+d.ht/2)*d.pickup x y) +
  (area d fun x y => (d.tf+z.hd x/2+d.board*z.s x*d.ht*flow d d.drop x 0/2)*d.drop x y)
def cruise (d : Data) :=
  area d fun x y => (x+y)/d.vi*(d.pickup x y+d.drop x y)
def dwellBase (d : Data) (z : Design) :=
  area d fun x y => (flow d d.pickup x y+flow d d.drop x y)/z.b x y
def onboard (d : Data) (z : Design) :=
  area d fun x y => z.s x*(d.board*z.hp x*d.pickup x y*flow d d.pickup x y+
    d.off*z.hd x*d.drop x y*flow d d.drop x y)
def stops (d : Data) (z : Design) := area d fun x y => 1/(z.s x*z.b x y)
def km (d : Data) (z : Design) := perLine d fun x => (d.W+x)/z.s x*freq z x
def fleet (d : Data) (z : Design) :=
  (perLine d fun x => (d.W+x)/(z.s x*d.vi)*freq z x) +
  (area d fun x y => d.dwell/(z.s x*z.b x y)*freq z x) +
  ENNReal.ofReal ((d.off+d.board)*(total d d.pickup + total d d.drop))
def scale (a : ℝ) (x : ℝ≥0∞) : Option ℝ≥0∞ :=
  if a = 0 ∧ x = ⊤ then none else some (ENNReal.ofReal a * x)
def cost (d : Data) (z : Design) : Option ℝ≥0∞ := do
  let cs ← scale (d.site/d.theta) (stops d z)
  let cv ← scale ((prices d).2/d.theta) (km d z)
  let ch ← scale ((prices d).1/d.theta) (fleet d z)
  let ct ← scale d.dwell (dwellBase d z)
  return cs+cv+ch+walk d z+waitCost d z+(cruise d+ct+onboard d z)
def value (d : Data) :=
  sInf {v | ∃ z, feasible d z ∧ cost d z = some v}
theorem zeroDivergent (d : Data) (z : Design)
    (h : d.site = 0) (hd : stops d z = ⊤) : cost d z = none := by
  simp [cost,scale,h,hd]
theorem defined (d : Data) (z : Design) :
    (∃ v, cost d z = some v) ↔
    ¬ (d.site/d.theta = 0 ∧ stops d z = ⊤) ∧
    ¬ ((prices d).2/d.theta = 0 ∧ km d z = ⊤) ∧
    ¬ ((prices d).1/d.theta = 0 ∧ fleet d z = ⊤) ∧
    ¬ (d.dwell = 0 ∧ dwellBase d z = ⊤) := by
  unfold cost scale
  split_ifs <;> simp_all
#print axioms zeroDivergent
#print axioms defined
end
end Audit528
