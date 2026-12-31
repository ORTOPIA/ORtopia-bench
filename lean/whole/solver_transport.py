"""Normalize shifted single-index sums in finite-horizon recurrences.

Only collapse a shifted sum when the index is in range. The history branch
remains part of the equality, including the Boolean state at the first period.
"""
from whole.solver_transfer import helpers


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (".val" in reference and "Nat.sub_le" in reference and
            "Fin.val" in rows and "if " in rows and "∑" in rows)


def source(reference, compiled):
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    return _SOURCE.replace("@defs@", defs)


_SOURCE = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem singleLag {n : ℕ} (x : Fin n → ℝ) (t : Fin n) (k : ℕ) (h : k ≤ t.val) :
    (∑ i : Fin n, if i.val + k = t.val then x i else 0) =
      x ⟨t.val - k, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
  let j : Fin n := ⟨t.val - k, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  rw [Finset.sum_eq_single j]
  · rw [if_pos (show j.val + k = t.val by dsimp [j]; omega)]
  · intro i _ hij
    exact if_neg (fun e => hij (Fin.ext (by dsimp [j]; omega)))
  · simp

private theorem indexLag {n : ℕ} (x : Fin n → ℝ) (z : ℝ) (t : Fin n) (k : ℕ) :
    (if k ≤ t.val then (∑ i : Fin n, if i.val + k = t.val then x i else 0) else z) =
    (if k ≤ t.val then x ⟨t.val - k, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else z) := by
  by_cases h : k ≤ t.val
  · rw [if_pos h, if_pos h, singleLag x t k h]
  · rw [if_neg h, if_neg h]

private theorem lagOne {n : ℕ} (x : Fin n → ℝ) (z : ℝ) (t : Fin n) :
    (if t.val = 0 then z else ∑ i : Fin n, if i.val.succ = t.val then x i else 0) =
    (if 1 ≤ t.val then x ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else z) := by
  by_cases ht : t.val = 0
  · rw [if_pos ht, if_neg (show ¬ 1 ≤ t.val by omega)]
  · rw [if_neg ht, if_pos (show 1 ≤ t.val by omega)]
    exact singleLag x t 1 (by omega)

private theorem lagBool {n : ℕ} (x : Fin n → Bool) (b : Bool) (t : Fin n) :
    (if t.val = 0 then (if b then (1 : ℝ) else 0)
     else ∑ i : Fin n, if i.val.succ = t.val ∧ x i = true then (1 : ℝ) else 0) =
    (if (if 1 ≤ t.val then x ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else b)
     then (1 : ℝ) else 0) := by
  simp only [ite_and]
  rw [lagOne (fun i => if x i then (1 : ℝ) else 0) (if b then 1 else 0) t]
  by_cases h : 1 ≤ t.val <;> simp only [h, if_true, if_false]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1700000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [@defs@, indexLag, lagBool, lagOne, Nat.sub_sub,
            forall_and, ge_iff_le, zero_sub, mul_comm] at hx ⊢
        ortopia_from hx
      · first | rfl | simp only [@defs@, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
