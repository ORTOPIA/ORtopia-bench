"""Use evaluation functionals to observe differences hidden by constant maps."""
from whole import solver_inputs as inputs


def _vector(t, axis):
    v = inputs._field("", t)
    return v.args == (axis,) and v.result == "ℝ"


def _probe(f, axis):
    """Apply a functional argument to a zero vector and project a coordinate."""
    if f.result != "ℝ" or f.args[-1:] != (axis,):
        return None
    for j, arg in enumerate(f.args[:-1]):
        a = inputs._field("", arg)
        if (a.result == "ℝ" and len(a.args) == 2 and a.args[1] == axis
                and _vector(a.args[0], axis)):
            names = ["_"] * len(f.args)
            names[j], names[-1] = "g", "i"
            return "(fun " + " ".join(names) + " => g (fun _ => 0) i)"
    return None


def _functional(f, cost, units):
    # Change an abstract result sort from a singleton to the reals. Interpret
    # an integral by evaluation at zero and an average on Unit by evaluation
    # at the unique point. Lean checks *all* hypotheses on these operators.
    if len(f.args) != 1 or f.result != cost:
        return None
    a = inputs._field("", f.args[0])
    if a.result not in ("ℝ", cost) or len(a.args) != 1:
        return None
    if a.args[0] == "ℝ":
        return "(fun g => g 0)"
    if a.args[0] in units:
        return "(fun g => g ())"
    return None


def proposals(reference, fields, params, data):
    """Only emit closed templates. Never assume a law from a field name."""
    variables = inputs._fields(reference, "Parameter", "p")
    plans = inputs._fields(reference, "Plan", "x")
    if len(plans) != 1 or len(variables) != len(params) or len(fields) != len(data):
        return
    plan = plans[0]
    if len(plan.args) != 2 or plan.result != "ℝ":
        return
    vector, axis = plan.args
    if not axis.startswith("Fin ") or not _vector(vector, axis):
        return
    probes = {j: t for j, f in enumerate(fields) if (t := _probe(f, axis))}
    if not probes:
        return
    domain = inputs._admission(reference)
    free = [j for j, f in enumerate(fields) if not f.args and f.result == "ℝ" and f.name not in domain]
    feasible = reference.partition("feasible :=")[2].partition("observe :=")[0]
    expr = ("min (u i) 0" if "min " in feasible else
            "max (u i) 0" if "max " in feasible else "u i")
    decision = "exact ⟨fun u i => " + expr + "⟩"
    units = {f.name for f, v in zip(variables, params) if f.result == "Type" and v == "Unit"}
    for j, sort in enumerate(variables):
        cost = sort.name
        if cost not in units:
            continue
        values = data.copy()
        for k, f in enumerate(fields):
            if f.result == cost:
                values[k] = _functional(f, cost, units - {cost})
        if None in values or values == data:
            continue
        par = params.copy()
        par[j] = "ℝ"
        for k, probe in probes.items():
            values[k] = probe
            for change in [*free[:2], None]:
                edited = values.copy()
                if change is not None:
                    edited[change] = "(-1)"
                pair = ("⟨" + ", ".join(par) + "⟩", "⟨" + ", ".join(edited) + "⟩")
                yield pair, decision, "evaluate-function"
            values[k] = data[k]
