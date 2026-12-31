"""Vary raw decisions and interpretations independently on abstract domains.

All proposals use only trusted declarations and our own small-domain terms.
They test exactly what the published accepts predicate permits. In particular
no probability laws may be inferred from the name of a parameter.
"""
from whole import solver_inputs as inputs, solver_witness


def _two_points(reference, pair):
    """Distinguish constant policies from decisions that depend on a hidden state."""
    params = inputs._fields(reference, "Parameter", "p")
    data = inputs._fields(reference, "Input", "d")
    x = inputs._fields(reference, "Plan", "x")
    if not params or not data:
        return
    param, values = pair
    if not param.startswith("⟨"):
        return
    # Only operate on generated flat records. A nested tuple or a dependent
    # Fin proof may contain a comma. In that case decline this refinement.
    args = param[1:-1].split(", ")
    terms = values[1:-1].split(", ")
    if len(args) != len(params) or len(terms) != len(data):
        return
    for i, typ in enumerate(params):
        if typ.result != "Type" or args[i] != "Unit":
            continue
        double = args.copy()
        double[i] = "Bool"
        par = "⟨" + ", ".join(double) + "⟩"
        if (len(x) == 1 and x[0].result == "Prop" and len(x[0].args) == 2
                and x[0].args[0] == typ.name and x[0].args[1].startswith("Fin ")):
            # At the initial index only, select one of the two states.
            yield (par, values), "exact ⟨fun w i => w = true ∧ i.val = 0⟩", "state-event"
        if not any(f.result == typ.name and not f.args for f in data):
            continue
        if not any(f.result == typ.name and f.args for f in data):
            continue
        # Use distinct values for a distinguished state and the image of
        # a transition. Evaluate predicates on a singleton argument.
        modified = terms.copy()
        units = {f.name for f in params if f.result == "Type" and f.name != typ.name}
        for j, f in enumerate(data):
            if f.result == typ.name:
                modified[j] = ("(fun " + "_ " * len(f.args) + "=> false)") if f.args else "true"
            if f.result == "Prop" and f.args:
                pred = inputs._field("pred", f.args[-1])
                if pred.result == "Prop" and len(pred.args) == 1 and pred.args[0] in units:
                    modified[j] = "(fun " + "_ " * (len(f.args)-1) + "g => g ())"
        yield (par, "⟨" + ", ".join(modified) + "⟩"), solver_witness._decision(reference, 0), "transition"


def proposals(reference, pairs):
    if not pairs or " : Type" not in reference:
        return
    yield from _two_points(reference, pairs[0])
    p, data = pairs[0]
    if "=> True" in data:
        yield (p, data.replace("=> True", "=> False")), solver_witness._decision(reference, 0), "false-predicates"
    if len(pairs) > 1:
        yield pairs[1], solver_witness._decision(reference, 0), "zero-decision"
    negative = solver_witness._decision(reference, 0).replace("exact 0 ", "exact (-1) ")
    yield pairs[0], negative, "negative-decision"
    yield pairs[0], solver_witness._decision(reference, 1), "positive-decision"
