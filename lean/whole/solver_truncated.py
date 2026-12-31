"""Probe no-good cuts whose natural upper bound is a dimension minus one.

With no decision indices, the match count and the truncated bound are both
zero. Excluding the unique empty assignment can therefore distinguish an
explicit forbidden set from a counting inequality. Only Lean decides this.
"""
import re

from whole import solver_inputs, solver_witness


IMPORTS = solver_witness.IMPORTS
_CUT = re.compile(r"\bNat ≤ WholeReference\.Parameter\.(\w+) p - 1\b")
_UNIT_SUM = re.compile(r"∑\s+(\w+)\s*,\s*d\.(\w+)\s+\1\s*\)\s*=\s*1\b")


def _proposal(reference, compiled):
    expr = compiled.get("feasible", "")
    if "∑" not in expr or "∉" not in reference or solver_witness._private_domain(reference):
        return None
    cut = _CUT.search(" ".join(re.sub(r"[()]", " ", expr).split()))
    if not cut:
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    data = solver_inputs._fields(reference, "Input", "d")
    plan = solver_inputs._fields(reference, "Plan", "x")
    sizes = {f.name[2:]: "0" for f in params if not f.args and f.result in solver_inputs._NAT}
    if not plan or cut[1] not in sizes or len(params) != len(sizes):
        return None

    # A normalized weight needs one element. Resolve finite unary aliases
    # before assigning that axis; all other dimensions stay empty.
    weights = {m[2] for m in _UNIT_SUM.finditer(solver_inputs._admission(reference))}
    aliases = dict(re.findall(r"(?m)^abbrev (\w+) \(p : Parameter\) := (.+)$", reference))
    excluded = set(re.findall(r"∉\s*d\.(\w+)", reference))
    functions = {solver_inputs._unparen(f.result[7:]) for f in data
                 if f.name[2:] in excluded and not f.args and f.result.startswith("Finset ")}
    if not any(f.result in functions for f in plan):
        return None

    def term(field):
        name = field.name[2:]
        if field.name.startswith("d.") and name in excluded:
            return "{fun i => Fin.elim0 i}"
        if field.result in functions:
            value = "(fun i => Fin.elim0 i)"
        elif field.result == "Bool":
            value = "false"
        elif field.result in solver_inputs._REAL + solver_inputs._NAT + solver_inputs._INT:
            value = "0"
            if field.name.startswith("d.") and name in weights and len(field.args) == 1:
                axis = field.args[0]
                axis = aliases.get(axis.removesuffix(" p"), axis)
                dim = re.fullmatch(r"Fin p\.(\w+)", axis)
                if dim and dim[1] in sizes:
                    sizes[dim[1]] = value = "1"
        else:
            return None
        if field.args:
            return "(fun " + "_ " * len(field.args) + "=> " + value + ")"
        return value

    inputs, decisions = list(map(term, data)), list(map(term, plan))
    if None in inputs or None in decisions or sizes[cut[1]] != "0":
        return None

    def record(values):
        return "⟨" + ", ".join(values) + "⟩"

    return (record(sizes.values()), record(inputs)), "exact " + record(decisions)


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid truncated-count trial")
    pair, plan = proposal
    return solver_witness.trial(reference, pair, index, plan=plan)
