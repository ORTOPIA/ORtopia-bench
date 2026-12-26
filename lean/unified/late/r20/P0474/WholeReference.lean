import SignedIntegral
import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace WholeReference
open MeasureTheory Set
noncomputable section
abbrev Parameter := Unit
structure Data where
  retail : ℝ
  wholesale : ℝ
  cost : ℝ
  marketMean : ℝ
  marketVariance : ℝ
  signalVariance : ℝ
  efficiency : ℝ
abbrev Input (_ : Parameter) := Data
structure Menu where
  commission : ℝ → ℝ
  constant : ℝ
abbrev Plan (_ : Parameter) := Menu
abbrev Value (_ : Parameter) := EReal

def density (z : ℝ) := Real.exp (-(z^2)/2) / Real.sqrt (2*Real.pi)
def cdf (z : ℝ) : ℝ := ∫ y in Iic z, density y
def marketPrecision (d : Data) := 1 / d.marketVariance
def signalPrecision (d : Data) := 1 / d.signalVariance
def totalPrecision (d : Data) := marketPrecision d + signalPrecision d
def share (d : Data) := signalPrecision d / totalPrecision d
def standardized (d : Data) (y : ℝ) := (y - d.marketMean) / Real.sqrt (d.marketVariance + d.signalVariance)
def orderQuantile (d : Data) : ℝ :=
  sInf {q : ℝ | (d.retail-d.wholesale)/d.retail ≤ cdf (q*Real.sqrt (totalPrecision d))}
def envelope (d : Data) (x : Menu) (y : ℝ) :=
  x.constant + share d * ∫ z in Iic y, x.commission z
def earningsDensity (d : Data) (x : Menu) (y : ℝ) :=
  let a := x.commission y
  let k := d.efficiency
  (k*(d.wholesale-d.cost)*a - (k/2)*a^2) *
    Real.sqrt (marketPrecision d*signalPrecision d/totalPrecision d) * density (standardized d y) -
    share d*(1-cdf (standardized d y))*a
def model (_ : Parameter) : ModelJudge.Model Data Menu EReal where
  Raw := fun _ => Menu
  accepts := fun d => 0 < d.cost ∧ d.cost < d.wholesale ∧ d.wholesale < d.retail ∧
    0 < d.marketVariance ∧ 0 < d.signalVariance ∧ 0 < d.efficiency
  feasible := fun d x => (∀ y, 0 ≤ x.commission y ∧ 0 ≤ envelope d x y ∧
    Integrable x.commission (volume.restrict (Iic y))) ∧ SignedIntegral.pos volume (earningsDensity d x) ≠ ⊤
  observe := fun _ x => x
  value := fun d x => ((-x.constant + (d.wholesale-d.cost)*(orderQuantile d+d.marketMean) : ℝ) : EReal) +
     SignedIntegral.integral volume (earningsDensity d x)
  sense := .max
end
end WholeReference
