import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  horizon : Nat
  resources : Nat
  actionDim : Nat
  typeDim : Nat
abbrev Action (p : Parameter) := Fin p.actionDim → ℝ
abbrev Kind (p : Parameter) := Fin p.typeDim → ℝ
abbrev Resource (p : Parameter) := Fin p.resources
structure Input (p : Parameter) where
  actionSet : Set (Action p)
  kinds : Set (Kind p)
  observed : Fin p.horizon → Kind p
  capacity : Resource p → ℝ
  reward : Action p → Kind p → ℝ
  consume : Resource p → Action p → Kind p → ℝ
abbrev Plan (p : Parameter) := Fin p.horizon → Action p
abbrev Value (_ : Parameter) := ℝ

def near {p : Parameter} (x y : Action p) (e : ℝ) := ∀ i, |x i-y i| < e
def mix {p : Parameter} (x y : Action p) (a : ℝ) : Action p := fun i => a*x i+(1-a)*y i
-- In finite-dimensional Euclidean space closed and bounded is compact.
def compactConvex {p : Parameter} (s : Set (Action p)) : Prop :=
  (∃ b : ℝ, ∀ x ∈ s, ∀ i, |x i| ≤ b) ∧
  (∀ x, (∀ e : ℝ, 0 < e → ∃ y ∈ s, near x y e) → x ∈ s) ∧
  ∀ x ∈ s, ∀ y ∈ s, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → mix x y a ∈ s
def continuousOnSet {p : Parameter} (s : Set (Action p)) (f : Action p → ℝ) :=
  ∀ x ∈ s, ∀ e : ℝ, 0 < e → ∃ delta : ℝ, 0 < delta ∧ ∀ y ∈ s, near x y delta → |f x-f y| < e
def concave {p : Parameter} (s : Set (Action p)) (f : Action p → ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a*f x+(1-a)*f y ≤ f (mix x y a)
def inputs {p : Parameter} (d : Input p) : Prop :=
  0 < p.horizon ∧ 0 < p.resources ∧
  compactConvex d.actionSet ∧ (fun _ => 0) ∈ d.actionSet ∧ (∀ t, d.observed t ∈ d.kinds) ∧
  (∀ θ ∈ d.kinds, continuousOnSet d.actionSet (fun x => d.reward x θ) ∧ concave d.actionSet (fun x => d.reward x θ) ∧
    (∀ x ∈ d.actionSet, |d.reward x θ| ≤ 1) ∧ ∀ i,
      d.consume i (fun _ => 0) θ=0 ∧ (∀ x ∈ d.actionSet, 0 ≤ d.consume i x θ ∧ d.consume i x θ ≤ 1) ∧
      continuousOnSet d.actionSet (fun x => d.consume i x θ) ∧ concave d.actionSet (fun x => -d.consume i x θ)) ∧
  (∃ q : ℝ, 0 < q ∧ ∀ θ ∈ d.kinds, ∀ i x, x ∈ d.actionSet → 0 < d.consume i x θ → d.reward x θ ≤ q*d.consume i x θ) ∧
  ∀ θ ∈ d.kinds, ∀ φ ∈ d.kinds, θ ≠ φ → ∃ x ∈ d.actionSet,
    d.reward x θ ≠ d.reward x φ ∨ ∃ i, d.consume i x θ ≠ d.consume i x φ

-- PCP conditions on the already realized parameters. No online policy is optimized here.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := inputs
  feasible := fun d x => (∀ t, x t ∈ d.actionSet) ∧ ∀ i, (∑ t, d.consume i (x t) (d.observed t)) ≤ d.capacity i
  observe := fun _ x => x
  value := fun d x => ∑ t, d.reward (x t) (d.observed t)
  sense := .max

end
end WholeReference
