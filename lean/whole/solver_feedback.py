"""Choose the next small-domain probe from earlier Lean admission results.

Only trusted constructors and numeric atoms are ever emitted. The candidate
can affect *priority* via occurrence counts but never contributes Lean text.
"""
import re

from whole import (solver_boundary, solver_diagonal, solver_inputs as inputs, solver_observe,
                   solver_sparse, solver_witness)


def _record(data):
    if not data.startswith("⟨") or not data.endswith("⟩"):
        return []
    depth, start, fields = 0, 1, []
    for j, char in enumerate(data[1:-1], 1):
        if char in "(⟨[":
            depth += 1
        if char in ")⟩]":
            depth -= 1
        if not depth and char == ",":
            fields.append(data[start:j].strip())
            start = j + 1
    return fields + [data[start:-1].strip()] if depth == 0 else []


def _change(values, i, term):
    fields = values.copy()
    fields[i] = term
    return "⟨" + ", ".join(fields) + "⟩"


def _differences(fields, reference, compiled):
    left = reference.partition("feasible :=")[2].partition("observe :=")[0]
    cost = reference.partition("value :=")[2].partition("sense :=")[0]
    for i, f in enumerate(fields):
        ref = re.escape(f.name) + r"\b"
        sub = r"WholeReference\.Input\." + re.escape(f.name.split(".")[-1]) + r"\b"
        a, b = len(re.findall(ref, left)), len(re.findall(sub, compiled.get("feasible", "")))
        x, y = len(re.findall(ref, cost)), len(re.findall(sub, compiled.get("value", "")))
        if f.result == "Prop" and (a or b):
            yield (0 if not a or not b else 2 if a != b else 4), i, "predicate"
        if f.result in inputs._REAL + inputs._NAT + inputs._INT and (x or y or a or b):
            yield (1 if bool(x) != bool(y) else 3 if a != b or x != y else 5), i, "scalar"


def proposals(reference, compiled, trace):
    pairs = inputs.candidates(reference)
    if not pairs:
        return
    yield from solver_boundary.proposals(reference, compiled, pairs)
    fields = inputs._fields(reference, "Input", "d")
    ranked = sorted(_differences(fields, reference, compiled))
    prior = trace.get("separation", {})
    # Use certificate flags from the same set of proposals, never a result
    # on a different submission. When admission failed, vary the domain first.
    accepted = prior.get("admitted_indices")
    if accepted is None:
        accepted = list(range(len(pairs))) if prior.get("admitted_inputs") == len(pairs) else []
    if not accepted:
        for i, (p, data) in enumerate(pairs):
            values = _record(data)
            if len(values) != len(fields):
                continue
            for j, f in enumerate(fields):
                if f.result in inputs._REAL and values[j].endswith("=> 0)"):
                    edited = values[j][:-2] + "1)"
                    yield (p, _change(values, j, edited)), solver_witness._decision(reference, i), "repair-domain"
        return
    param, data = pairs[accepted[0]]
    yield from solver_diagonal.proposals(reference, compiled,
        [(pairs[i][0], _record(pairs[i][1])) for i in accepted])
    yield from solver_observe.proposals(reference, fields, _record(param), _record(data))
    yield from solver_sparse.proposals(reference, compiled, param, data)
    for _, j, kind in ranked:
        f = fields[j]
        for a in accepted[:1]:
            p, data = pairs[a]
            values = _record(data)
            if len(values) != len(fields):
                continue
            orig = values[j]
            if kind == "predicate":
                edited = orig.replace("True", "False") if "True" in orig else orig.replace("False", "True")
                if edited != orig:
                    yield (p, _change(values, j, edited)), solver_witness._decision(reference, 0), "predicate-flip"
            else:
                edited = {"0": "1", "1": "0"}.get(orig)
                if edited is None and orig.endswith(("=> 0)", "=> 1)")):
                    edited = orig[:-2] + ("1)" if orig.endswith("0)") else "0)")
                if edited:
                    yield (p, _change(values, j, edited)), solver_witness._decision(reference, 1), "cost-unit"
                    yield (p, _change(values, j, edited)), solver_witness._decision(reference, 0), "cost-zero"
