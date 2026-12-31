"""Prove Boolean guard splits and linked finite assignment equalities.

A reference one-hot row can be redundant if it follows from another one
through a partition. Lean checks the partition identity for every index,
including empty types, before using it in the reverse inclusion.
"""
import re

from whole.open_helpers import TACTIC
from whole.solver_transfer import helpers


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin")
_SUM = re.compile(
    r"\(∑\s+\w+,\s+\w+\s+\(x\.([A-Za-z][A-Za-z0-9_]*)\s+\w+\s+\w+\s+\w+\)\)\s*=\s*1\b"
)
_BIT = re.compile(
    r"^private def ([A-Za-z][A-Za-z0-9_]*)\s+\((\w+)\s*:\s*Bool\)\s*:\s*ℝ\s*"
    r":=\s*if\s+\2\s+then\s+1\s+else\s+0\b", re.M
)


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return ("Bool" in reference and
            (("if " in reference and "false" in rows and "true" in rows and "→" in rows)
             or ("∑" in rows and len(_SUM.findall(reference)) >= 2)))


def source(reference, compiled):
    """Select projections only from the pinned reference's indicator sums."""
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    names = ", ".join(name for name, _ in _BIT.findall(reference))
    opening = f"        ortopia_open hx [{names}]\n" if names else ""
    fields = tuple(dict.fromkeys(_SUM.findall(reference)))
    alternatives = []
    for z in fields:
        for y in fields:
            if y == z:
                continue
            for side in (1, 2):
                alternatives.append(
                    f"\n            | apply linkTotal (y := WholeReference.Plan.{y} x)"
                    f" (z := WholeReference.Plan.{z} x)\n"
                    f"                (pr := fun e => e.val.{side}) (src := fun _ a => a.val.{side})"
                    " <;> ortopia_from hx"
                )
    code = _SOURCE.replace("@defs@", defs).replace("@opening@", opening)
    return (TACTIC if names else "") + code.replace("@tactics@", "".join(alternatives))


_SOURCE = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
private theorem branchRows (b : Bool) (p q : Prop) :
    (if b then p else q) ↔ (b = true → p) ∧ (b = false → q) := by
  cases b <;> simp

-- Normalize equality against any index with value zero.
private theorem constantOrigin {n : ℕ} {I : Type} (f : Fin (n+1) → I → ℝ) :
    (∀ t s i, (t.val > 0 ∧ s.val = 0) → f t i = f s i) ↔ (∀ t i, f t i = f 0 i) := by
  constructor
  · intro h t i
    by_cases ht : t.val = 0
    · have he : t = 0 := Fin.ext ht
      rw [he]
    · exact h t 0 i ⟨Nat.pos_of_ne_zero ht, rfl⟩
  · intro h t s i _
    exact (h t i).trans (h s i).symm

-- Summing a partition by pr counts each selected entry exactly once.
private theorem linkTotal {T Q V E : Type} {A : T → Type} [Fintype V] [Fintype E] [DecidableEq V]
    (y : (t : T) → A t → E → Bool) (z : T → Q → V → Bool)
    (pr : E → V) (src : (t : T) → A t → Q)
    (h : ∀ t q, (∑ i, if z t q i then (1 : ℝ) else 0) = 1)
    (row : ∀ t a i, (∑ e, if pr e = i then (if y t a e then (1 : ℝ) else 0) else 0)
       = (if z t (src t a) i then 1 else 0)) :
    ∀ t a, (∑ e, if y t a e then (1 : ℝ) else 0) = 1 := by
  intro t a
  refine Eq.trans ?_ (h t (src t a))
  conv => rhs; arg 2; ext i; rw [← row t a i]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  exact (Fintype.sum_ite_eq (pr e) (fun _ => if y t a e then (1 : ℝ) else 0)).symm

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 950000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · dsimp only [@defs@] at hx ⊢
@opening@        try simp only [branchRows, forall_and, ge_iff_le, zero_sub, neg_mul, mul_neg, constantOrigin] at hx ⊢
        repeat' apply And.intro
        all_goals
          first
            | ortopia_from hx@tactics@
      · first | rfl | simp only [@defs@, zero_sub, neg_mul, mul_neg, add_assoc]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
