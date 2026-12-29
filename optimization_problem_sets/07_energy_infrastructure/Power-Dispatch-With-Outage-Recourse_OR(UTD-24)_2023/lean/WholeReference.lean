import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  generators : Nat
  outages : Nat
abbrev G (p : Parameter) := Fin p.generators
abbrev K (p : Parameter) := Fin p.outages
structure Input (p : Parameter) where
  demand : ℝ
  upper : G p → ℝ
  quadratic : G p → ℝ
  linear : G p → ℝ
  responder : G p
  failed : K p → G p
  shortageQuadratic : ℝ
  shortageLinear : ℝ
structure Plan (p : Parameter) where
  base : G p → ℝ
  adjustment : K p → ℝ
  shortage : K p → ℝ
abbrev Value (_ : Parameter) := ℝ

def accepts {p : Parameter} (d : Input p) : Prop :=
  0 < (p.outages : ℝ) ∧ 0 ≤ d.demand ∧
  (∀ i, 0 ≤ d.upper i ∧ 0 < d.quadratic i ∧ 0 ≤ d.linear i) ∧
  0 < d.shortageQuadratic ∧ 0 ≤ d.shortageLinear ∧
  (∀ j, d.failed j ≠ d.responder) ∧
  (∀ j k, d.failed j = d.failed k → j = k)

/-- Removing the failed unit and adjusting the responder changes the base
sum by adjustment minus failed output. Other units retain their base bounds. -/
def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i, 0 ≤ x.base i ∧ x.base i ≤ d.upper i) ∧
  (∑ i, x.base i) = d.demand ∧
  (∀ j, 0 ≤ x.base d.responder + x.adjustment j ∧
    x.base d.responder + x.adjustment j ≤ d.upper d.responder ∧
    0 ≤ x.shortage j ∧ x.adjustment j + x.shortage j = x.base (d.failed j))

def cost {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  (∑ i, (d.quadratic i * (x.base i)^2 + d.linear i * x.base i)) +
  (∑ j, (d.shortageQuadratic * (x.shortage j)^2 + d.shortageLinear * x.shortage j)) / p.outages

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  sense := .min
  accepts := accepts
  feasible := feasible
  observe := fun _ x => x
  value := cost
end
end WholeReference
