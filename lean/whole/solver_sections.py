"""Prove the two constraint implications and the value identity separately."""
from whole.solver_transfer import helpers

IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.Ring")
PARTS = ("rowsForward", "rowsBackward", "sameValue")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return ("Raw := fun _ => Plan p" in reference
            and "observe := fun _ x => x" in reference
            and ("∧" in rows or "∀" in rows))


def source(reference, compiled):
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    body = _HEAD
    for name, left, right in (("rowsForward", "gold", "submitted"),
                              ("rowsBackward", "submitted", "gold")):
        body += _ROWS.replace("@name@", name).replace("@a@", left).replace("@b@", right)
    return (body + _VALUE + _FINAL).replace("@defs@", defs)


_HEAD = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
"""

_ROWS = """
def @name@ : Option (PLift (∀ p (d : GInput p), (gold p).accepts d → ∀ x : GPlan p,
    (@a@ p).feasible d x → (@b@ p).feasible d x)) := by
  first
  | ortopia_try 90000 =>
    refine some ⟨?_⟩
    intro p d hd x hx
    first
    | exact hx
    | simpa only [@defs@, ge_iff_le, gt_iff_lt, min_comm, max_comm,
        and_assoc, and_left_comm, and_comm, and_true, true_and] using hx
    | simp only [@defs@, forall_and, and_assoc, ge_iff_le, gt_iff_lt, true_and, and_true,
        add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one, pow_two] at hx ⊢
      repeat' apply And.intro
      all_goals ortopia_from hx
  | exact none
"""

_VALUE = """
def sameValue : Option (PLift (∀ p (d : GInput p), (gold p).accepts d → ∀ x : GPlan p,
    (gold p).value d x = (submitted p).value d x)) := by
  first
  | ortopia_try 170000 =>
    refine some ⟨?_⟩
    intro p d hd x
    first
    | rfl
    | simp only [@defs@, ge_iff_le, gt_iff_lt, add_zero, zero_add, zero_mul, mul_zero,
        one_mul, mul_one, div_one, zero_sub, pow_two, add_assoc, add_left_comm, add_comm,
        mul_assoc, mul_left_comm, mul_comm, Finset.sum_add_distrib, Finset.mul_sum]
      all_goals ring
  | exact none
"""

_FINAL = """
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 130000 =>
    have forward := (rowsForward.get (by rfl)).down
    have backward := (rowsBackward.get (by rfl)).down
    have value := (sameValue.get (by rfl)).down
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x hx => ⟨x, forward p d hd x hx, rfl, (value p d hd x).symm⟩
    · exact fun d hd x hx => ⟨x, backward p d hd x hx, rfl, value p d hd x⟩
  | exact .unknown
end
#print axioms rowsForward
#print axioms rowsBackward
#print axioms sameValue
#print axioms finding
#reduce rowsForward.isSome
#reduce rowsBackward.isSome
#reduce sameValue.isSome
#reduce finding.status
"""
