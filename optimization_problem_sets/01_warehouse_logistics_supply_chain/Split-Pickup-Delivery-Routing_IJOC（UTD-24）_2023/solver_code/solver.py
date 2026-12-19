import itertools
import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def _read_json_object(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)


def _load_input_data():
    if len(sys.argv) > 1:
        return _read_json_object(sys.argv[1])
    return json.load(sys.stdin)


def _lookup(mapping, key, field_name):
    if key in mapping:
        return mapping[key]
    string_key = str(key)
    if string_key in mapping:
        return mapping[string_key]
    raise KeyError(f"Missing key {key!r} in {field_name}.")


def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value_obj


def _require_dict(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value_obj


def _normalise_arc(arc):
    if not isinstance(arc, (list, tuple)) or len(arc) != 2:
        raise ValueError("Each element of A must be a length-2 arc.")
    return (arc[0], arc[1])


def _arc_value(matrix, i, j, field_name):
    row = _lookup(matrix, i, field_name)
    if not isinstance(row, dict):
        raise ValueError(f"{field_name}[{i!r}] must be a dictionary.")
    return float(_lookup(row, j, field_name))


def _subsets(nodes):
    for size in range(2, len(nodes) + 1):
        for subset in itertools.combinations(nodes, size):
            yield subset


def _status_name(status_code):
    statuses = {
        GRB.OPTIMAL: "optimal",
        GRB.INFEASIBLE: "infeasible",
        GRB.UNBOUNDED: "unbounded",
        GRB.INF_OR_UNBD: "inf_or_unbd",
        GRB.TIME_LIMIT: "time_limit",
        GRB.SUBOPTIMAL: "suboptimal",
    }
    return statuses.get(status_code, str(status_code))


def _new_model(name):
    try:
        model = gp.Model(name)
    except gp.GurobiError as exc:
        raise RuntimeError(
            "Failed to initialize Gurobi. Check the local license or WLS credentials in this environment."
        ) from exc
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    model.Params.Threads = 2
    model.Params.OutputFlag = 0
    return model


def solve(data):
    if data.get("shared_split_fleet")=="four-road-leg-regional-service-v1":
        from split_fleet import solve_split_input
        return solve_split_input(data)
    start_time = time_module.time()

    K = _require_list(data, "K")
    V = _require_list(data, "V")
    A = [_normalise_arc(arc) for arc in _require_list(data, "A")]
    N_plus = _require_list(data, "N^+")
    N_minus = _require_list(data, "N^-")
    q_i = _require_dict(data, "q_i")
    d_ij = _require_dict(data, "d_ij")
    t_ij = _require_dict(data, "t_ij")
    Q = float(data["Q"])
    T = float(data["T"])
    n_prime = data["n'"]

    if 0 not in V:
        raise ValueError("V must contain depot 0.")
    if n_prime not in V:
        raise ValueError("V must contain n'.")

    N = []
    for node in N_plus + N_minus:
        if node not in N:
            N.append(node)

    outgoing = {i: [arc for arc in A if arc[0] == i] for i in V}
    incoming = {i: [arc for arc in A if arc[1] == i] for i in V}

    model = _new_model("SPDVRP_TI")
    model.ModelSense = GRB.MINIMIZE

    x = {(i, j, k): model.addVar(vtype=GRB.BINARY, name=f"x_{i}_{j}_{k}") for (i, j) in A for k in K}

    y = {}
    for i in V:
        demand = float(_lookup(q_i, i, "q_i"))
        for k in K:
            if i == 0 or i == n_prime:
                y[(i, k)] = model.addVar(lb=0.0, ub=0.0, vtype=GRB.CONTINUOUS, name=f"y_{i}_{k}")
            elif i in N_plus:
                y[(i, k)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"y_{i}_{k}")
            elif i in N_minus:
                y[(i, k)] = model.addVar(lb=-GRB.INFINITY, ub=0.0, vtype=GRB.CONTINUOUS, name=f"y_{i}_{k}")
            else:
                raise ValueError(f"Node {i!r} must belong to N^+, N^-, 0, or n'.")
            if i not in N and i not in (0, n_prime) and demand != 0.0:
                raise ValueError(f"q_i[{i!r}] is non-zero but node is not in N^+ or N^-." )

    z = {(i, k): model.addVar(lb=0.0, ub=Q, vtype=GRB.CONTINUOUS, name=f"z_{i}_{k}") for i in V for k in K}

    model.setObjective(gp.quicksum(_arc_value(d_ij, i, j, "d_ij") * x[(i, j, k)] for (i, j) in A for k in K))

    for k in K:
        model.addConstr(
            gp.quicksum(x[(0, i, k)] for (_, i) in outgoing[0])
            == gp.quicksum(x[(i, n_prime, k)] for (i, _) in incoming[n_prime])
        )

    for i in V:
        for k in K:
            model.addConstr(
                gp.quicksum(x[(i, j, k)] for (_, j) in outgoing[i])
                == gp.quicksum(x[(j, i, k)] for (j, _) in incoming[i])
            )

    for i in V:
        model.addConstr(gp.quicksum(y[(i, k)] for k in K) == float(_lookup(q_i, i, "q_i")))

    for i in N_plus:
        bound = min(float(_lookup(q_i, i, "q_i")), Q)
        for k in K:
            model.addConstr(y[(i, k)] <= bound * gp.quicksum(x[(i, j, k)] for (_, j) in outgoing[i]))
            model.addConstr(y[(i, k)] >= 0.0)

    for i in N_minus:
        bound = max(float(_lookup(q_i, i, "q_i")), -Q)
        for k in K:
            model.addConstr(y[(i, k)] >= bound * gp.quicksum(x[(i, j, k)] for (_, j) in outgoing[i]))
            model.addConstr(y[(i, k)] <= 0.0)

    for (i, j) in A:
        if j in N_plus:
            for k in K:
                model.addConstr(z[(j, k)] >= z[(i, k)] + y[(j, k)] + (x[(i, j, k)] - 1.0) * (Q + 1.0))
        if j in N_minus:
            for k in K:
                model.addConstr(z[(j, k)] <= z[(i, k)] + y[(j, k)] + (1.0 - x[(i, j, k)]) * (Q + 1.0))

    for i in V:
        for k in K:
            model.addConstr(z[(i, k)] <= Q)
            model.addConstr(z[(i, k)] >= 0.0)

    for k in K:
        model.addConstr(gp.quicksum(_arc_value(t_ij, i, j, "t_ij") * x[(i, j, k)] for (i, j) in A) <= T)
        model.addConstr(y[(0, k)] == 0.0)
        model.addConstr(y[(n_prime, k)] == 0.0)

    arcs_inside_subset = {}
    for subset in _subsets(N):
        subset_key = frozenset(subset)
        arcs_inside_subset[subset_key] = [(i, j) for (i, j) in A if i in subset_key and j in subset_key]

    for subset_key, subset_arcs in arcs_inside_subset.items():
        if not subset_arcs:
            continue
        subset_size = len(subset_key)
        for k in K:
            model.addConstr(gp.quicksum(x[(i, j, k)] for (i, j) in subset_arcs) <= subset_size - 1)

    checked_optimize(model)

    has_solution = model.SolCount > 0
    selected_arcs = {
        str(k): [[i, j] for (i, j) in A if has_solution and x[(i, j, k)].X > 0.5]
        for k in K
    }

    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_ij^k": {f"{i},{j},{k}": (x[(i, j, k)].X if has_solution else None) for (i, j) in A for k in K},
        "y_i^k": {f"{i},{k}": (y[(i, k)].X if has_solution else None) for i in V for k in K},
        "z_i^k": {f"{i},{k}": (z[(i, k)].X if has_solution else None) for i in V for k in K},
        "selected_arcs_by_k": selected_arcs,
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
