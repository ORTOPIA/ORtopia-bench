import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
abbrev Parameter := Unit
structure ContractData where
  mean : ℝ
  priorVariance : ℝ
  noiseVariance : ℝ
  unitCost : ℝ
  emergency : ℝ
  salvage : ℝ
  infoCost : ℝ → ℝ
abbrev Input (_ : Parameter) := ContractData
structure Menu where
  commission : ℝ → ℝ
  transfer : ℝ → ℝ
abbrev Plan (_ : Parameter) := Menu
abbrev Value (_ : Parameter) := ℝ
structure Decision where
  contract : Menu
  precision : ℝ

def domain := Set.Ioc (0:ℝ) 1
def posterior (d : ContractData) (s : ℝ) : Measure ℝ :=
  gaussianReal d.mean (Real.toNNReal (d.priorVariance*(1-s^2)))
def sellerPay (m : Menu) (actual report : ℝ) : ℝ :=
  m.commission report*(actual+m.commission report/2)+m.transfer report
def payoff (d : ContractData) (m : Menu) (s : ℝ) : ℝ :=
  (∫ x, sellerPay m x x ∂posterior d s) - d.infoCost s
def criticalFractile (d : ContractData) : ℝ :=
  let law := gaussianReal 0 1
  sInf {z : ℝ | (d.emergency-d.unitCost)/(d.emergency-d.salvage) ≤ (law (Set.Iic z)).toReal}
def mismatch (d : ContractData) :=
  (d.emergency-d.salvage)*gaussianPDFReal 0 1 (criticalFractile d)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision
  accepts := fun d => 0 ≤ d.priorVariance ∧ 0 ≤ d.noiseVariance ∧ d.salvage < d.unitCost ∧
    d.unitCost < d.emergency ∧ d.emergency < 1+d.unitCost ∧ d.infoCost 1=0 ∧
    ∀ s ∈ domain, derivWithin d.infoCost domain s < 0 ∧ 0 < derivWithin (derivWithin d.infoCost domain) domain s
  feasible := fun d x =>
    let m := x.contract
    let s := x.precision
    s ∈ domain ∧ (∀ a, 0 ≤ m.commission a) ∧
    (∀ a b, sellerPay m a b ≤ sellerPay m a a) ∧
    (∀ t ∈ domain, Integrable (fun a => sellerPay m a a) (posterior d t) ∧ payoff d m t ≤ payoff d m s) ∧
    0 ≤ payoff d m s ∧ Integrable (fun a => a+m.commission a) (posterior d s) ∧
    Integrable (fun a => (m.commission a)^2/2) (posterior d s)
  observe := fun _ x => x.contract
  value := fun d x =>
    let m := x.contract
    let s := x.precision
    (∫ a, a+m.commission a ∂posterior d s) - (∫ a, (m.commission a)^2/2 ∂posterior d s) -
      d.infoCost s - mismatch d * Real.sqrt (d.priorVariance*s^2+d.noiseVariance) - payoff d m s
  sense := .max

end
end WholeReference
