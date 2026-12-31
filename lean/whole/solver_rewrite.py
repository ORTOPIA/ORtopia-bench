"""Prove equivalent linear rows and grouped finite sums in both directions.

Preconditions of each rewrite, including all nonnegativity assumptions, are
proved from the reference input contract and the source model's feasibility.
"""
from whole.solver_transfer import helpers


IMPORTS = (
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Mathlib.Data.Real.Basic",
    "Mathlib.Algebra.BigOperators.Fin",
    "Mathlib.Tactic.Linarith",
)


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    value = compiled.get("value", "")
    return ("abs " in rows or ("∑" in reference and "∑" in value and
            (" - (∑" in value or ("if " in value and "∑" in rows))))


def source(reference, compiled):
    """Build a proof using only sanitized public reference declarations."""
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    return _SOURCE.replace("@defs@", defs)


_SOURCE = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem ortopiaBit (a b : Bool) :
    ((if a then (1 : ℝ) else 0) ≤ (if b then (1 : ℝ) else 0)) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

private theorem ortopiaAbs (x b : ℝ) :
    |x| ≤ b ↔ 0 ≤ x + b ∧ x - b ≤ 0 := by
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith

private theorem ortopiaShiftBound (x a b : ℝ) :
    -(a + b) ≤ x ↔ -a ≤ x + b := by
  constructor <;> intro h <;> linarith

-- An item cannot receive any assignment if its group's nonnegative
-- capacities add up to zero, including when another group is empty.
private theorem ortopiaNoDemand {M I K G : Type} [Fintype M] [Fintype I] [Fintype K] [DecidableEq G]
    (group : I → G) (d : I → K → ℝ) (x : M → I → K → ℝ)
    (hd : ∀ i k, 0 ≤ d i k) (hx : ∀ m i k, 0 ≤ x m i k)
    (cap : ∀ i k, (∑ m, x m i k) ≤ d i k) :
    ∀ g, (∑ i, ∑ k, if group i = g then d i k else 0) = 0 →
      ∀ m k i, group i = g → x m i k = 0 := by
  intro g z m k i h
  have hpos : ∀ i k, 0 ≤ (if group i = g then d i k else 0) := by
    intro j l
    split
    · exact hd j l
    · exact le_rfl
  apply le_antisymm _ (hx m i k)
  calc
    _ ≤ ∑ u, x u i k :=
      Finset.single_le_sum (fun u _ => hx u i k) (Finset.mem_univ m)
    _ ≤ d i k := cap i k
    _ = (if group i = g then d i k else 0) := (if_pos h).symm
    _ ≤ ∑ l, if group i = g then d i l else 0 :=
      Finset.single_le_sum (fun l _ => hpos i l) (Finset.mem_univ k)
    _ ≤ ∑ j, ∑ l, if group j = g then d j l else 0 :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun l _ => hpos j l)) (Finset.mem_univ i)
    _ = 0 := z

private theorem ortopiaGate {I : Type} [Fintype I] (p : Prop) [Decidable p] (f : I → ℝ) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases h : p <;> simp [h]

private theorem ortopiaMove {M I : Type} [Fintype M] [Fintype I]
    (p : I → Prop) [DecidablePred p] (f : M → I → ℝ) :
    (∑ m, ∑ i, if p i then f m i else 0) = ∑ i, if p i then ∑ m, f m i else 0 := by
  rw [Finset.sum_comm]
  simp only [ortopiaGate]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 700000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · dsimp only [@defs@] at hd hx ⊢
        try simp only [forall_and, ge_iff_le, ortopiaBit, ortopiaAbs, zero_sub, ortopiaShiftBound,
          sub_le_iff_le_add, add_assoc, add_left_comm, add_comm] at hx ⊢
        all_goals
          first
          | ortopia_from hx
          | repeat' apply And.intro
            all_goals
              first
              | ortopia_from hx
              | apply ortopiaNoDemand <;> first | ortopia_from hd | ortopia_from hx
      · first
        | rfl
        | solve | simp only [@defs@, ortopiaGate, ortopiaMove, gt_iff_lt, mul_div_assoc]
        | solve | simp only [@defs@, zero_sub, neg_mul, mul_neg, Finset.sum_neg_distrib]
        | simp only [@defs@, Finset.mul_sum, mul_comm]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
