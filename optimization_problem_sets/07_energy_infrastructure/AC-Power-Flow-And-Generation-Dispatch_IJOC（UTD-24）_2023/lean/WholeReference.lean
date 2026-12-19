import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  buses : Nat
  branches : Nat

abbrev Bus (p : Parameter) := Fin p.buses
abbrev Edge (p : Parameter) := Fin p.branches
structure Input (p : Parameter) where
  generator : Bus p → Bool
  fromBus : Edge p → Bus p
  toBus : Edge p → Bus p
  demandP : Bus p → ℝ
  demandQ : Bus p → ℝ
  shuntG : Bus p → ℝ
  shuntH : Bus p → ℝ
  conductance : Edge p → ℝ
  susceptance : Edge p → ℝ
  thermal : Edge p → ℝ
  minAngleTangent : Edge p → ℝ
  maxAngleTangent : Edge p → ℝ
  lowerP : Bus p → ℝ
  upperP : Bus p → ℝ
  lowerQ : Bus p → ℝ
  upperQ : Bus p → ℝ
  lowerV : Bus p → ℝ
  upperV : Bus p → ℝ
  quadratic : Bus p → ℝ
  linear : Bus p → ℝ
  fixed : Bus p → ℝ

structure Plan (p : Parameter) where
  generateP : Bus p → ℝ
  generateQ : Bus p → ℝ
  realV : Bus p → ℝ
  imagV : Bus p → ℝ

abbrev Value (_ : Parameter) := ℝ
def magnitudeSq {p : Parameter} (x : Plan p) (i : Bus p) : ℝ := (x.realV i)^2 + (x.imagV i)^2
def dotV {p : Parameter} (d : Input p) (x : Plan p) (a : Edge p) : ℝ :=
  x.realV (d.fromBus a) * x.realV (d.toBus a) + x.imagV (d.fromBus a) * x.imagV (d.toBus a)
def crossV {p : Parameter} (d : Input p) (x : Plan p) (a : Edge p) : ℝ :=
  x.realV (d.toBus a) * x.imagV (d.fromBus a) - x.realV (d.fromBus a) * x.imagV (d.toBus a)
def flowP {p : Parameter} (d : Input p) (x : Plan p) (a : Edge p) : ℝ :=
  -d.conductance a * (magnitudeSq x (d.fromBus a) - dotV d x a) + d.susceptance a * crossV d x a
def flowQ {p : Parameter} (d : Input p) (x : Plan p) (a : Edge p) : ℝ :=
  d.susceptance a * (magnitudeSq x (d.fromBus a) - dotV d x a) + d.conductance a * crossV d x a

def legal {p : Parameter} (d : Input p) : Prop := ∀ i, d.generator i = true → 0 ≤ d.quadratic i

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i, if d.generator i then d.lowerP i ≤ x.generateP i ∧ x.generateP i ≤ d.upperP i ∧
    d.lowerQ i ≤ x.generateQ i ∧ x.generateQ i ≤ d.upperQ i
    else x.generateP i = 0 ∧ x.generateQ i = 0) ∧
  (∀ i, (d.lowerV i)^2 ≤ magnitudeSq x i ∧ magnitudeSq x i ≤ (d.upperV i)^2) ∧
  (∀ i, x.generateP i - d.demandP i = d.shuntG i * magnitudeSq x i +
    ∑ a, if d.fromBus a = i then flowP d x a else 0) ∧
  (∀ i, x.generateQ i - d.demandQ i = -d.shuntH i * magnitudeSq x i +
    ∑ a, if d.fromBus a = i then flowQ d x a else 0) ∧
  (∀ a, (flowP d x a)^2 + (flowQ d x a)^2 ≤ (d.thermal a)^2 ∧
    d.minAngleTangent a * dotV d x a ≤ crossV d x a ∧ crossV d x a ≤ d.maxAngleTangent a * dotV d x a ∧
    0 ≤ dotV d x a)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ i, if d.generator i then
    d.quadratic i * (x.generateP i)^2 + d.linear i * x.generateP i + d.fixed i else 0
  sense := .min

end
end WholeReference
