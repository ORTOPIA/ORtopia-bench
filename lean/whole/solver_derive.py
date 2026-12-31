"""Normalize equivalent discrete and real-valued formulations in Lean.

Casts preserve order and equality. A sum over non-diagonal entries loses
exactly its diagonal term, which can vanish by a local constraint or by
evaluation. Choice of a nonnegative square root requires an existence proof.
"""
import re

from whole.open_helpers import TACTIC
from whole.solver_transfer import helpers


IMPORTS = ("Mathlib.Data.Real.Sqrt", "Mathlib.Algebra.BigOperators.Fin")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    value = compiled.get("value", "")
    return (("Classical.epsilon" in reference and "Real.sqrt" in rows + value)
            or ("∑" in reference and "Bool" in reference and "if " in rows
                and any(token in rows for token in ("Int", "Nat", "≠"))))


def source(reference, compiled):
    """Use declaration names from the pinned source and no submitted syntax."""
    private = re.findall(r"^private (?:noncomputable )?def ([A-Za-z][A-Za-z0-9_]*)\s", reference, re.M)
    names = ", ".join(dict.fromkeys(private))
    public = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    opening = f"ortopia_open hx [{names}]" if names else "skip"
    return (TACTIC if names else "") + _SOURCE.replace("@defs@", public).replace("@open@", opening)


_SOURCE = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem ortopiaSqrt (u v : ℝ) :
    Classical.epsilon (fun y : ℝ => 0 ≤ y ∧ y*y = u^2 + v^2) = Real.sqrt (u^2 + v^2) := by
  have ha := add_nonneg (sq_nonneg u) (sq_nonneg v)
  have h : ∃ y : ℝ, 0 ≤ y ∧ y*y = u^2 + v^2 :=
    ⟨_, Real.sqrt_nonneg _, Real.mul_self_sqrt ha⟩
  have h' := Classical.epsilon_spec h
  exact ((Real.sqrt_eq_iff_mul_self_eq ha h'.1).mpr h'.2).symm

private theorem ortopiaOffDiag {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (f : ι → ℝ) :
    (∑ j, if j ≠ i then f j else 0) = (∑ j, f j) - f i := by
  rw [← Fintype.sum_ite_eq' i f, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [hj]

private theorem ortopiaDiag {ι : Type} (f : ι → ι → Bool) (i : ι) (h : ∀ j, f j j = false) :
    (if f i i then (1 : ℝ) else 0) = 0 := by simp [h]

private theorem ortopiaStrict (a b : ℕ) :
    ((a : ℤ) ≤ (b : ℤ) - 1) ↔ a < b := by omega

private theorem ortopiaIntIf (p : Prop) [Decidable p] (m n : ℤ) :
    ((if p then m else n : ℤ) : ℝ) = if p then (m : ℝ) else (n : ℝ) := by split <;> rfl

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1000000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · first
        | exact hx
        | dsimp only [@defs@] at hx ⊢
          @open@
          try simp only [forall_and, Nat.zero_le, true_and, and_true, ortopiaStrict] at hx ⊢
          try simp only [← Int.cast_le (R := ℝ), ← Nat.cast_le (α := ℝ), ← Nat.cast_inj (R := ℝ),
            Nat.cast_sum, Nat.cast_one, Nat.cast_zero, Nat.cast_add, Nat.cast_ite,
            Int.cast_add, Int.cast_sub, Int.cast_mul, ortopiaIntIf, Int.cast_one, Int.cast_zero,
            Int.cast_ofNat, Int.cast_natCast, ortopiaSqrt, ortopiaOffDiag] at hx ⊢
          all_goals
            have orig := hx
            try simp (disch := ortopia_from orig) only [ortopiaDiag, sub_zero] at hx ⊢
            all_goals ortopia_from hx
      · first
        | rfl
        | dsimp only [@defs@]
          @open@
          simp only [ortopiaSqrt, ortopiaOffDiag, sub_self, abs_zero, zero_add, zero_mul, sub_zero]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
