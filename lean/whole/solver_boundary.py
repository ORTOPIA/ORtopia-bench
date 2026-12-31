"""Probe empty index sets hidden by positivity guards around finite sums.

Keep the outer quantifiers inhabited. The guard is a search hint only; Lean
must still prove admission, feasibility, and absence of every opposing lift.
"""
import re

from whole import solver_inputs, solver_witness


_AXIS = r"WholeReference\.Parameter\.(\w+) p\b"
_SIZE = _AXIS + r"(?: v\d+)*"
_GUARDS = (re.compile(_SIZE + r" > 0 → ∑ "), re.compile(r"0 < " + _SIZE + r" → ∑ "))
_BINDER = re.compile(r"∀ v\d+ : Fin " + _AXIS)


def proposals(reference, compiled, pairs):
    """Use the same data and a zero plan while varying only the dimensions."""
    if not pairs or "∑" not in reference:
        return
    fields = solver_inputs._fields(reference, "Parameter", "p")
    if not fields or any(f.result not in solver_inputs._NAT for f in fields):
        return
    names = {f.name[2:] for f in fields}
    seen = set()
    expr = " ".join(re.sub(r"[()]", " ", compiled.get("feasible", "")).split())
    for clause in expr.split("∧"):
        for pattern in _GUARDS:
            guard = pattern.search(clause)
            if not guard or guard[1] not in names:
                continue
            outer = set(_BINDER.findall(clause[:guard.start()]))
            if not outer <= names or guard[1] in outer:
                continue
            # Nonparticipating dimensions can be empty. The candidate text
            # never contributes identifiers or other fragments to Lean.
            terms = []
            for field in fields:
                value = "1" if field.name[2:] in outer else "0"
                if field.args:
                    value = "(fun " + "_ " * len(field.args) + "=> " + value + ")"
                terms.append(value)
            param = "⟨" + ", ".join(terms) + "⟩"
            if param not in seen:
                seen.add(param)
                yield (param, pairs[0][1]), solver_witness._decision(reference, 0), "boundary"
