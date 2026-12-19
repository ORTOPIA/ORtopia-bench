"""Prove exclusion of an accepted reference network or time horizon by a necessary native input clause."""

from fractions import Fraction
from .native_domain import numeric


def necessary(tree):
    if isinstance(tree, list) and tree and tree[0] == "and":
        for child in tree[1:]:
            yield from necessary(child)
    else:
        yield tree


def render(doc, spec):
    # Import lazily: native_domain also dispatches to this renderer.
    names = {meaning: name for name, meaning in doc["axes"].items()}
    if len(names) != len(doc["axes"]):
        raise ValueError("Ambiguous axis meanings")
    roles = {names[meaning]: role for meaning, role in spec["widths"].items()}
    scope = {key: value for key, value in roles.items()}
    auxiliary = [name for name, value in roles.items() if value == "aux"]
    for i, name in enumerate(auxiliary):
        scope[name] = f"n{i}"
    primary = {key for key in roles if key not in auxiliary}

    def scalar(expr, used):
        if type(expr) is int:
            return numeric(Fraction(expr))
        op, *args = expr
        if op == "size" and args[0] in scope:
            used.add(args[0])
            return f"(({scope[args[0]]} : Nat) : ℚ)"
        if op == "rat":
            return numeric(Fraction(*args))
        if op == "add" and len(args) == 2:
            return "(" + " + ".join(scalar(a, used) for a in args) + ")"
        raise ValueError("Not an axis-cardinality expression")

    candidates = []
    for row in doc["formulas"]:
        if row["kind"] != "input":
            continue
        for expr in necessary(row["expr"]):
            if not isinstance(expr, list) or len(expr) != 3 or expr[0] != "eq":
                continue
            used = set()
            try:
                left, right = (scalar(a, used) for a in expr[1:])
            except (ValueError, TypeError):
                continue
            if used & primary:
                candidates.append((row["id"], left + " = " + right))
    if len(candidates) != 1:
        raise ValueError("Expected one necessary equation on the reviewed axis")
    row, condition = candidates[0]
    prefix = (
        ("∀ " + " ".join(f"(n{i} : Nat)" for i in range(len(auxiliary))) + ", ")
        if auxiliary
        else ""
    )
    intros = (
        "intro " + " ".join("n" + str(i) for i in range(len(auxiliary))) + "\n    "
        if auxiliary
        else ""
    )
    source = (
        """import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
"""
        + spec["source_witness"]
        + "\n"
        + f"""theorem nativeInputCounterexample :
    (model param).accepts input ∧ ({prefix}¬ ({condition})) := by
  constructor
  · exact sourceAccepts
  · {intros}norm_num [param] <;> positivity
#print axioms nativeInputCounterexample
"""
    )
    return source, [row], spec["observed"]
