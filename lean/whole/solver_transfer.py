"""Presolve identity transfers using the same public plan in both directions.

Only Lean proves a transfer.  A derived bound or a normalization that fails
on either model leaves the pair undecided.
"""
import re


IMPORTS = (
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Mathlib.Algebra.BigOperators.Fin",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.Ring",
    "Mathlib.Data.Real.Basic",
)
_NAME = re.compile(r"WholeReference\.[A-Za-z][A-Za-z0-9_]*")


def helpers(source):
    """Unfold the public definitions in the pinned WholeReference file."""
    source = source.partition("\nend WholeReference")[0]
    names = re.findall(r"^(?:noncomputable\s+)?def\s+([A-Za-z][A-Za-z0-9_]*)\s", source, re.M)
    return tuple(dict.fromkeys("WholeReference." + name for name in names if name != "model"))


def source(defs, helpers, compiled):
    """Generate a checked proof attempt with no candidate text in the tactics."""
    names = ["gold", "submitted"]
    for name in (*defs, *helpers):
        if not _NAME.fullmatch(name):
            raise ValueError("unexpected reference declaration")
        if name not in names:
            names.append(name)
    unfold = ", ".join(names)
    feasible = f"{unfold}, le_min_iff, max_le_iff, indicatorSumBound, and_true, true_and, and_self"
    value = (f"{unfold}, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_ite, ite_mul, "
             "mul_zero, mul_one, zero_mul, one_mul, mul_assoc, mul_left_comm, mul_comm")
    return f"""
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem indicatorSumBound {{n : ℕ}} (f : Fin n → Bool) :
    (∑ i, if f i then (1 : ℕ) else 0) ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by split <;> simp)
    _ = _ := by simp

private theorem moveGuard {{P : Prop}} {{α : Type}} {{f : α → Prop}} :
    (P → ∀ a, f a) ↔ (∀ a, P → f a) :=
  ⟨fun h a hp => h hp a, fun h hp a => h a hp⟩

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 450000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · first
        | simpa only [{feasible}] using hx
        | simpa only [{feasible}, moveGuard, ge_iff_le, Finset.mul_sum, mul_assoc,
            Finset.sum_sub_distrib, sub_add_sub_comm, le_sub_iff_add_le] using hx
        | simp only [{feasible}, forall_and, moveGuard] at hd hx ⊢
          all_goals
            have facts := And.intro hx hd
            first
            | ortopia_from facts
            | repeat' apply And.intro
              all_goals first | ortopia_from facts | linarith | omega
      · simp only [{value}]
        all_goals ring
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
