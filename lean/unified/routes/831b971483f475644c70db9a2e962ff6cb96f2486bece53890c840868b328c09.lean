import HLayer
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace H19
attribute [local instance] msT brT
def block (v : T) (k n : ℕ) : ℝ := ∑ i ∈ Finset.range n, delay v (k+i)
def joint (k : ℕ) (b : ℝ) : List (ℝ × ℕ) → T → Prop
  | [],v => b < delay v k
  | (t,n)::L,v => b < delay v k ∧ block v k n ≤ b+t ∧
      joint (k+n) (b+t-block v k n) L v
def mass (L : List (ℝ × ℕ)) : ℝ :=
  (L.map fun z => Real.exp (-z.1) * z.1^z.2 / (Nat.factorial z.2 : ℝ)).prod
def JointLaw : Prop := ∀ (L : List (ℝ × ℕ)), (∀ z ∈ L, (0:ℝ) ≤ z.1) →
    ∀ (k : ℕ) (b : ℝ), 0 ≤ b →
    (base {v : T | joint k b L v}).toReal = Real.exp (-b) * mass L
end H19
end
