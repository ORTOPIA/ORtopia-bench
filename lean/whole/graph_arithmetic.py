"""Extra proof routes. All rewrites and transfers are checked by Lean.

Use only trusted reference definitions. In particular no text from a submitted
field label, expression or claimed substitution is inserted as tactic syntax.
"""
import re

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.Real.Sqrt",
           "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.NormNum")

STEPS = """
open scoped BigOperators
namespace GraphSteps

theorem accumulate {α : Type} [AddCommMonoid α] (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, x (t+1) = x t + inc t) ↔
    ∀ t, x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t
    induction t with
    | zero => simpa using start
    | succ t ih => rw [step, ih, Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0
    · intro t
      rw [h (t+1), h t, Finset.sum_range_succ, add_assoc]

theorem upto {α : Type} [AddCommMonoid α] (n : ℕ) (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, t < n → x (t+1) = x t + inc t) ↔
    ∀ t, t ≤ n → x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t ht
    induction t with
    | zero => simpa using start
    | succ t ih =>
      rw [step t ht, ih (Nat.le_of_succ_le ht), Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0 (Nat.zero_le _)
    · intro t ht
      rw [h (t+1) ht, h t (Nat.le_of_lt ht), Finset.sum_range_succ, add_assoc]

theorem leftSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldl (· + ·) z = z + l.sum := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem rightSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldr (· + ·) z = l.sum + z := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

end GraphSteps
"""
RECURSION = "GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum"

# Keep finite sums symbolic. Never enumerate an arbitrary input domain and
# never drop the non-negativity condition in the square-root equivalence.
SUMS = ("Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', "
        "Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, "
        "Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, "
        "Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, "
        "mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, "
        "one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, "
        "abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, "
        "sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, "
        "add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm")
LOGIC = ("and_true, true_and, and_self, forall_and, Prod.mk.injEq, "
         "exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right")
PROJECTION = "Prod.exists, and_assoc, " + LOGIC

# Public, nonrecursive helpers only. Opening a big recursive definition
# indiscriminately can consume the entire proof budget on a single branch.
_HELPERS = ("legal", "feasible", "rows", "accepts", "objective", "bit", "flag",
            "finish", "cost", "flow", "flightFlow", "incoming", "outgoing",
            "outFlow", "inFlow", "timesOk", "depotOk", "stationOk", "readyGap",
            "consecutive", "tripOk", "routeOk", "socOk", "stationTime", "served",
            "beginTime", "responseOk", "holding", "priorHolding", "balance", "duration")


def helpers(source):
    public = set(re.findall(r"^(?:noncomputable\s+)?def\s+(\w+)\s", source, re.M))
    return tuple("WholeReference." + n for n in _HELPERS if n in public)


def _maps(pid):
    # Explicitly exhibit the missing private coordinates. Neither direction
    # assumes that feasible plans have a unique private representation.
    if pid == "P0075":
        return ("(x.toPlan, x.used, x.order, (fun i => x.start i + x.length i), x.makespan)",
                "(⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2⟩ : WholeReference.Raw p)")
    if pid == "P0081":
        return ("(x, Classical.epsilon (fun v : ℝ => (∃ i, v = d.deadline i) ∧ ∀ i, d.deadline i ≤ v))",
                "x.1")
    if pid == "P0010":
        return ("(x, if p.jobs = 0 then (0 : ℝ) else Classical.epsilon "
                "(fun v : ℝ => (∃ i, v = d.latest i) ∧ ∀ i, d.latest i ≤ v))", "x.1")
    return "x", "x"


def alternatives(pid, defs, extra=()):
    opened = ", ".join([defs, *extra])
    norm = f"{opened}, {RECURSION}, {LOGIC}, {SUMS}"
    def transfer(lift):
        return f"""    · intro d hd x hx
      refine ⟨{lift}, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [{norm}] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [{opened}, {LOGIC}, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
"""
    forward, backward = _maps(pid)
    return f"""  | ortopia_try 660000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
{transfer(forward)}{transfer(backward)}  | ortopia_try 180000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d hd plan value
    simp only [PlanGraph.Reachable, {opened}, {RECURSION}, {PROJECTION}]
    all_goals
      first
      | rfl
      | (constructor <;> intro h <;> ortopia_from h)
      | (simp only [Classical.skolem, {PROJECTION}, {SUMS}] <;>
          first | rfl | (constructor <;> intro h <;> ortopia_from h))
"""

