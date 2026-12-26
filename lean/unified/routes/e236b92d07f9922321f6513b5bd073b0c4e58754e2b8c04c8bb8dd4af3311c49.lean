import Repair
set_option autoImplicit false
noncomputable section
namespace Audit452
open CompleteCareAction
open scoped BigOperators
-- This is the factor of a.reject * d.rejectWeight * d.service in immediate.
def visitMean {p : Parameter} (d : Input p) (k : K p) : ℝ :=
    ∑ j, ((j.val+1:Nat):ℝ) * d.visitMass k j
theorem minMean {p : Parameter} (d : Input p) (k : K p) (live : Bool)
    (h : (R15.reference p live).accepts d) : 1 ≤ visitMean d k := by
  have a := h.2.2.2.2.2.2.2.2 k
  have one : (∑ j, d.visitMass k j) = 1 := a.2.2.2.2.2.1
  calc
    (1:ℝ) = ∑ j, d.visitMass k j := one.symm
    _ ≤ visitMean d k := by
      apply Finset.sum_le_sum
      intro j _
      have nn : 0 ≤ d.visitMass k j := (a.2.2.2.2.2.2.1 j).1
      have ge : (1:ℝ) ≤ ((j.val+1:Nat):ℝ) := by simp
      exact le_mul_of_one_le_left nn ge
-- The original laws and expectations equations admit 0 and 1 with mass 1/2.
theorem missing_law :
    (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2+1/2 = 1 ∧
    ∀ (p : Parameter) (d : Input p) (k : K p) (live : Bool),
       (R15.reference p live).accepts d →
       0*(1/2:ℝ)+1*(1/2:ℝ) < visitMean d k := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro p d k live h
  exact lt_of_lt_of_le (by norm_num) (minMean d k live h)
#print axioms Audit452.missing_law
#check Audit452.missing_law
end Audit452
end
