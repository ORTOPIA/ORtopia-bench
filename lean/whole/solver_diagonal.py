"""Distinguish all-pairs threshold constraints from strict ordered pairs."""
import re

from whole import solver_inputs as inputs


_GUARD = re.compile(r"\b(d\.\w+)\s+(\w+)\s+(\w+)\s*>\s*(d\.\w+)\s*→")


def proposals(reference, compiled, accepted):
    """Test a single active index, including an unconstrained diagonal."""
    if (compiled.get("observe") != "x"
            or not re.search(r"\bv\d+\s+<\s+v\d+\b", compiled.get("feasible", "").translate(
                str.maketrans({"(": " ", ")": " "})))):
        return
    source = re.sub(r"--[^\n]*", "", reference)
    fields = inputs._fields(source, "Input", "d")
    plans = inputs._fields(source, "Plan", "x")
    if not fields or not plans or any(f.result not in inputs._NAT + ("Bool",) for f in plans):
        return
    tables = {f.name: i for i, f in enumerate(fields) if f.result in inputs._REAL
              and len(f.args) == 2 and f.args[0] == f.args[1]}
    bounds = {f.name: i for i, f in enumerate(fields) if not f.args and f.result in inputs._REAL}
    for table, i, j, limit in _GUARD.findall(source):
        if table not in tables or limit not in bounds or i == j:
            continue
        for param, values in accepted:
            if (len(values) != len(fields) or values[tables[table]] != "(fun _ _ => 1)"
                    or values[bounds[limit]] != "1"):
                continue
            edited = values.copy()
            edited[bounds[limit]] = "0"
            pair = param, "⟨" + ", ".join(edited) + "⟩"
            for off, field in enumerate(plans):
                if field.result != "Bool":
                    continue
                columns = []
                for k, f in enumerate(plans):
                    v = ("false" if off == k else "true") if f.result == "Bool" else "1"
                    columns.append("(fun " + "_ " * len(f.args) + "=> " + v + ")" if f.args else v)
                yield pair, "exact ⟨" + ", ".join(columns) + "⟩", "diagonal-pair"
