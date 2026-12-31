"""Transfer a public plan and all auxiliary columns between records and tuples.

The proof re-packs the same fields in both directions. The observed plan,
objective and each constraint must still agree in Lean.
"""
import re

from whole import solver_inputs, solver_transfer


IMPORTS = ("Mathlib.Data.Real.Basic",)


def _arity(reference):
    raw = re.search(r"Raw\s*:=\s*fun \w+ => ([A-Za-z][A-Za-z0-9_]*) p\b", reference)
    if not raw or raw[1] == "Plan":
        return 0
    fields = solver_inputs._fields(reference, raw[1], "x")
    if not fields:
        return 0
    inherited = re.search(r"^structure " + raw[1] + r"\b[^\n]* extends Plan p where", reference, re.M)
    return len(fields) + int(bool(inherited))


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)"
            and "×" in compiled.get("raw_type", "")
            and 2 <= _arity(reference) <= 8)


def source(reference, compiled):
    count = _arity(reference)
    if not 2 <= count <= 8:
        raise ValueError("unsupported projected record")
    columns = ", ".join(f"v{i}" for i in range(count))
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *solver_transfer.helpers(reference)))
    return f"""set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 200000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      rcases x with ⟨{columns}⟩
      refine ⟨⟨{columns}⟩, ?_, rfl, ?_⟩
      · first
        | exact hx
        | simpa only [{defs}, forall_and, mul_zero, add_zero, zero_add, zero_mul,
                       one_mul, mul_one, ge_iff_le, and_assoc, and_self, and_true, true_and] using hx
      · first
        | rfl
        | simp only [{defs}, mul_zero, add_zero, zero_add, zero_mul, one_mul, mul_one]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
