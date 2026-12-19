import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
namespace Expansion
open BigOperators
variable {N F : Type} [Fintype N] (J : N → Type) [∀ n,Fintype (J n)]
-- Lengths of admissible plans and facility sets may vary. Inputs defining the
-- precomputed columns (including attained operating minima) are shared.
def selected (request : ∀ n, J n → N → F → ℝ) (w : ∀ n, J n → ℝ) (n h : N) (f : F) :=
  ∑ j, request n j h f * w n j
def binary (v : ℝ) := v=0 ∨ v=1
def grantDomain (g : N → F → ℝ) := ∀ h f, binary (g h f)
def selectors (w : ∀ n, J n → ℝ) :=
  (∀ n j, binary (w n j)) ∧ ∀ n, ∑ j, w n j = 1
theorem expectedCost (phi gCost : N → ℝ) (oper : ∀ n, J n → ℝ) (w : ∀ n, J n → ℝ) :
    (∑ n, phi n * gCost n) + (∑ n, ∑ j, phi n * oper n j * w n j) =
    ∑ n, phi n * (gCost n + ∑ j, oper n j * w n j) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem whole (ancestor : N → N → Prop) (request : ∀ n, J n → N → F → ℝ)
    (g : N → F → ℝ) (w : ∀ n, J n → ℝ) (phi gCost : N → ℝ) (oper : ∀ n, J n → ℝ) (z : ℝ) :
    (grantDomain g ∧ selectors J w ∧
       (∀ n h f, ancestor h n → (∑ j, request n j h f * w n j) ≤ g h f) ∧
       z = (∑ n, phi n * gCost n) + (∑ n, ∑ j, phi n * oper n j * w n j)) ↔
    ∃ use : N → N → F → ℝ, use = selected J request w ∧ grantDomain g ∧ selectors J w ∧
       (∀ n h f, ancestor h n → use n h f ≤ g h f) ∧
       z = ∑ n, phi n * (gCost n + ∑ j, oper n j * w n j) := by
  constructor
  · rintro ⟨hg,hw,hu,hz⟩
    exact ⟨_,rfl,hg,hw,hu,hz.trans (expectedCost J phi gCost oper w)⟩
  · rintro ⟨_,rfl,hg,hw,hu,hz⟩
    exact ⟨hg,hw,hu,hz.trans (expectedCost J phi gCost oper w).symm⟩

theorem optimalColumn {Y : Type} (feasible : Y → Prop) (cost : Y → ℝ) (y : Y) :
    (feasible y ∧ ∀ v, feasible v → cost y ≤ cost v) ↔
    (feasible y ∧ IsLeast (cost '' {v | feasible v}) (cost y)) := by
  constructor
  · rintro ⟨hy,hm⟩
    exact ⟨hy,⟨y,hy,rfl⟩,fun _ ⟨v,hv,he⟩ => he ▸ hm v hv⟩
  · rintro ⟨hy,hm⟩
    exact ⟨hy,fun v hv => hm.2 ⟨v,hv,rfl⟩⟩
#print axioms whole
#print axioms optimalColumn
end Expansion
