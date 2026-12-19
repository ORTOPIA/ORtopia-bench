"""Evaluate P0274's original bus flow, depot, service coverage, and battery equations."""
import math

import numpy as np


def check_canonical(data, candidate):
    model = data.get("model_data", data)
    buses, arcs = model["K"], model["A"]
    ids = [arc["id"] for arc in arcs]
    vectors = [candidate[k] for k in ("variables","decision_values") if k in candidate]
    if len(vectors) != 1 or not isinstance(vectors[0], dict):
        return None
    values = vectors[0]
    if len(values) != len(buses)*len(ids):
        return None
    nodes = model["V"]
    node = {v:i for i,v in enumerate(nodes)}
    cols = {arc:i for i,arc in enumerate(ids)}
    if len(cols)!=len(arcs) or len(node)!=len(nodes) or len(set(buses))!=len(buses):
        raise ValueError("Duplicate bus, node or arc identifiers")
    source, sink = node[model["source"]], node[model["sink"]]
    internal = [node[v] for v in nodes if node[v] not in (source,sink)]
    tails = np.array([node[a["from"]] for a in arcs])
    heads = np.array([node[a["to"]] for a in arcs])
    energy = np.array([a["e"] for a in arcs])
    cost = np.array([a["c"] for a in arcs])
    depots = [([cols[key] for key in model["A_plus"][depot]],
               [cols[key] for key in model["A_minus"][depot]]) for depot in model["D"]]
    total = np.zeros(len(arcs))
    violation = 0.
    for k in buses:
        try:
            x = np.fromiter((values[f"x[{k},{j}]"] for j in ids), dtype=float, count=len(arcs))
        except KeyError:
            return None
        if not np.all(np.isfinite(x)):
            return dict(passed=False,complete_for_selected_tex=True,reason="Nonfinite bus decision")
        inbound = np.bincount(heads,weights=x,minlength=len(nodes))
        outbound = np.bincount(tails,weights=x,minlength=len(nodes))
        violation = max(violation, float(np.max(abs(x-x.round()),initial=0)), float(np.max(-x,initial=0)),
                        float(np.max(x-1,initial=0)), abs(float(outbound[source])-1),
                        abs(float(inbound[sink])-1), float(x@energy)-model["E_max"],
                        float(np.max(abs((inbound-outbound)[internal]),initial=0)))
        for starts, ends in depots:
            violation = max(violation, abs(float(x[starts].sum())-float(x[ends].sum())))
        total += x
    for cover in model["C1"]:
        violation = max(violation, float(total[[cols[key] for key in cover]].sum())-1)
    for cover in model["C2"]:
        violation = max(violation, 1-float(total[[cols[key] for key in cover]].sum()))
    objective = -float(total@cost)
    claimed = candidate.get("objective_value",candidate.get("objective"))
    objective_ok = claimed is None or (math.isfinite(float(claimed)) and
                                       math.isclose(float(claimed),objective,abs_tol=1e-6,rel_tol=1e-8))
    rows = len(buses)*(3+len(internal)+len(depots))+len(model["C1"])+len(model["C2"])
    return dict(passed=violation<=1e-5 and objective_ok, complete_for_selected_tex=True,
                variables_checked=len(values),linear_rows_checked=rows,max_violation=float(violation),
                objective_recomputed=objective,objective_consistent=objective_ok)
