import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

/-! Fixed 12-stage, 3-region ridesharing MDP. Action rows are in the instance's
own order. Distinct price/wage labels form the specified 216-entry catalogue. -/
abbrev Parameter := Unit
abbrev Hour := Fin 12
abbrev Regime := Fin 9  -- pair of three demand and three vehicle regimes
abbrev Action := Fin 216
abbrev Terms := Fin 3 → Fin 3 × Fin 2

structure Input (_p : Parameter) where
  label : Action ≃ Terms
  reward : Hour → Regime → Action → ℝ
  next : Hour → Regime → Action → Hour → Regime → ℝ
  terminal : Hour → Regime → Action → ℝ
  initial : Regime → ℝ

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ s, 0 ≤ d.initial s) ∧ (∑ s, d.initial s) = 1 ∧
  ∀ t s a, 0 ≤ d.terminal t s a ∧
    (t.val + 1 < 12 → d.terminal t s a = 0) ∧
    (∀ u k, 0 ≤ d.next t s a u k ∧ (u.val ≠ t.val+1 → d.next t s a u k = 0)) ∧
    (∑ u, ∑ k, d.next t s a u k) + d.terminal t s a = 1

abbrev Plan (_ : Parameter) := Hour → Regime → Action → ℝ
abbrev Value (_ : Parameter) := ℝ
structure Decision (p : Parameter) where
  policy : Plan p
  continuation : Hour → Regime → ℝ

def feasible {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  ∀ t s, (∀ a, 0 ≤ x.policy t s a) ∧ (∑ a, x.policy t s a) = 1 ∧
    x.continuation t s = ∑ a, x.policy t s a * (d.reward t s a +
      (97 / 100 : ℝ) * ∑ u, ∑ k, d.next t s a u k * x.continuation u k)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x.policy
  value := fun d x => ∑ s, d.initial s * x.continuation 0 s
  sense := .max

end
end WholeReference
