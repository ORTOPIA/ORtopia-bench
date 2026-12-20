import json
import math
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB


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


def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current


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
    model.Params.OutputFlag = 0
    model.Params.TimeLimit = 3600
    model.Params.Threads = 2
    return model


def check_solution(data, solution, tolerance=1e-5):
    """Re-evaluate every HDR constraint (9a-f, 10a-g) from exported values."""
    groups = {tag: {"count": 0, "maximum_violation": 0.0} for tag in
              ("9a", "9b", "9c", "9d", "9e", "9f", "10a", "10b", "10c", "10d", "10e", "10f", "10g")}
    failures = []

    def add(tag, name, violation):
        violation = float(violation)
        if not math.isfinite(violation):
            raise ValueError("Nonfinite residual: " + name)
        violation = max(0.0, violation)
        groups[tag]["count"] += 1
        groups[tag]["maximum_violation"] = max(groups[tag]["maximum_violation"], violation)
        if violation > tolerance and len(failures) < 50:
            failures.append({"group": tag, "constraint": name, "violation": violation})

    def value(field, *keys):
        number = float(solution[field][",".join(map(str, keys))])
        if not math.isfinite(number):
            raise ValueError("Nonfinite decision value: " + field)
        return number

    try:
        root, shelters, centers, modalities = data["r"], data["I"], data["J"], data["L"]
        nodes, parent, stack = [], {}, [root]
        while stack:
            node = stack.pop()
            if node in nodes:
                raise ValueError("Scenario graph is not a rooted tree")
            nodes.append(node)
            for child in _lookup(data["C"], node, "C"):
                if child in parent or child == root:
                    raise ValueError("Scenario graph has a cycle or multiple parents")
                parent[child] = node
                stack.append(child)
        for node in nodes:
            is_root = node == root
            prefix, domain = ("9", "9f") if is_root else ("10", "10g")
            for i in shelters:
                unmet = value("w_i", node, i)
                demand = float(_lookup(data["d_ri"], i, "d_ri") if is_root else _dig(data["d_ni"], [node, i], "d_ni"))
                add(prefix+"a", f"demand[{node},{i}]", demand-sum(value("y_ij", node, i, j) for j in centers)-unmet)
                add(domain, f"w_nonnegative[{node},{i}]", -unmet)
                for j in centers:
                    add(domain, f"y_nonnegative[{node},{i},{j}]", -value("y_ij", node, i, j))
            for j in centers:
                inventory, capacity, production = (value(key, node, j) for key in ("x_nj^I", "x_nj^C", "v_j"))
                previous_inventory = float(_lookup(data["I_j"], j, "I_j")) if is_root else value("x_nj^I", parent[node], j)
                previous_capacity = float(_lookup(data["C_j"], j, "C_j")) if is_root else value("x_nj^C", parent[node], j)+sum(float(_dig(data["K_jℓ"], [j, ell], "K_jℓ"))*value("z_nℓ", parent[node], ell) for ell in modalities)
                add(prefix+"b", f"inventory[{node},{j}]", abs(inventory-previous_inventory+sum(value("y_ij", node, i, j) for i in shelters)-production))
                add(prefix+"c", f"production_capacity[{node},{j}]", production-capacity)
                add(prefix+"d", f"capacity_transition[{node},{j}]", abs(capacity-previous_capacity))
                for field, number in (("inventory", inventory), ("capacity", capacity), ("production", production)):
                    add(domain, f"{field}_nonnegative[{node},{j}]", -number)
            add(prefix+"e", f"one_modality[{node}]", sum(value("z_nℓ", node, ell) for ell in modalities)-1)
            for ell in modalities:
                activation = value("z_nℓ", node, ell)
                add(domain, f"z_binary[{node},{ell}]", max(-activation, activation-1, abs(activation-round(activation))))
                if not is_root:
                    add("10f", f"persistent_activation[{node},{ell}]", value("z_nℓ", parent[node], ell)-activation)
        # Accumulate the expected cost over every node, including the root.
        probability = {root: 1.0}
        costs = []
        for node in nodes:
            if node != root:
                prev = parent[node]
                probability[node] = probability[prev] * float(_dig(data["bar_p"], [prev, node], "bar_p"))
            q = data["q_rj"] if node == root else _lookup(data["q_nj"], node, "q_nj")
            f = data["f_rij"] if node == root else _lookup(data["f_nij"], node, "f_nij")
            terms = [float(_lookup(data["g_j"], j, "g_j")) * value("x_nj^I", node, j) for j in centers]
            terms.extend(float(_lookup(q, j, "q")) * value("v_j", node, j) for j in centers)
            terms.extend(float(_dig(f, [i, j], "f")) * value("y_ij", node, i, j)
                         for i in shelters for j in centers)
            terms.extend(float(_lookup(data["b_i"], i, "b_i")) * value("w_i", node, i) for i in shelters)
            terms.extend(float(_lookup(data["c_ℓ"], ell, "c_ℓ")) * value("z_nℓ", node, ell)
                         for ell in modalities)
            costs.append(probability[node] * math.fsum(terms))
        objective = math.fsum(costs)
        if not math.isfinite(objective):
            raise ValueError("Nonfinite expected cost")
    except (KeyError, TypeError, ValueError, OverflowError) as exc:
        return {"passed": False, "scope": "all_HDR_constraints", "error": str(exc), "groups": groups, "failures": failures}
    return {"passed": not failures, "scope": "all_HDR_constraints", "tolerance": tolerance,
            "objective_recomputed": objective, "groups": groups, "checked_constraint_groups": len(groups), "failures": failures,
            "maximum_violation": max(g["maximum_violation"] for g in groups.values())}


def solve(data):
    if "relief_leaf_samples" in data:
        from hurricane_tree import solve_relief
        return solve_relief(data)[0]
    start_time = time_module.time()

    r = data["r"]
    I = _require_list(data, "I")
    J = _require_list(data, "J")
    L = _require_list(data, "L")
    C = _require_dict(data, "C")
    bar_p = _require_dict(data, "bar_p")
    d_ri = _require_dict(data, "d_ri")
    d_ni = _require_dict(data, "d_ni")
    I_j = _require_dict(data, "I_j")
    C_j = _require_dict(data, "C_j")
    g_j = _require_dict(data, "g_j")
    q_rj = _require_dict(data, "q_rj")
    q_nj = _require_dict(data, "q_nj")
    f_rij = _require_dict(data, "f_rij")
    f_nij = _require_dict(data, "f_nij")
    b_i = _require_dict(data, "b_i")
    c_l = _require_dict(data, "c_ℓ")
    K_jl = _require_dict(data, "K_jℓ")

    nodes = []
    stack = [r]
    while stack:
        node = stack.pop()
        if node in nodes:
            continue
        nodes.append(node)
        for child in _lookup(C, node, "C"):
            stack.append(child)

    parent = {}
    for node in nodes:
        for child in _lookup(C, node, "C"):
            parent[child] = node

    if r in parent:
        raise ValueError("Root r cannot have a parent.")

    probability = {r: 1.0}
    queue = [r]
    while queue:
        node = queue.pop(0)
        for child in _lookup(C, node, "C"):
            probability[child] = probability[node] * float(_dig(bar_p, [node, child], "bar_p"))
            queue.append(child)

    model = _new_model("HDR_MSILP")
    model.ModelSense = GRB.MINIMIZE

    x_I = {}
    x_C = {}
    v = {}
    w = {}
    y = {}
    z = {}

    for node in nodes:
        for j in J:
            x_I[(node, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_I_{node}_{j}")
            x_C[(node, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_C_{node}_{j}")
            v[(node, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"v_{node}_{j}")
        for i in I:
            w[(node, i)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"w_{node}_{i}")
            for j in J:
                y[(node, i, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"y_{node}_{i}_{j}")
        for ell in L:
            z[(node, ell)] = model.addVar(vtype=GRB.BINARY, name=f"z_{node}_{ell}")

    model.setObjective(
        gp.quicksum(
            probability[node]
            * (
                gp.quicksum(float(_lookup(g_j, j, "g_j")) * x_I[(node, j)] for j in J)
                + gp.quicksum(
                    (float(_lookup(q_rj, j, "q_rj")) if node == r else float(_dig(q_nj, [node, j], "q_nj")))
                    * v[(node, j)]
                    for j in J
                )
                + gp.quicksum(
                    (float(_dig(f_rij, [i, j], "f_rij")) if node == r else float(_dig(f_nij, [node, i, j], "f_nij")))
                    * y[(node, i, j)]
                    for i in I
                    for j in J
                )
                + gp.quicksum(float(_lookup(b_i, i, "b_i")) * w[(node, i)] for i in I)
                + gp.quicksum(float(_lookup(c_l, ell, "c_ℓ")) * z[(node, ell)] for ell in L)
            )
            for node in nodes
        )
    )

    for node in nodes:
        for i in I:
            demand_value = float(_lookup(d_ri, i, "d_ri")) if node == r else float(_dig(d_ni, [node, i], "d_ni"))
            model.addConstr(gp.quicksum(y[(node, i, j)] for j in J) + w[(node, i)] >= demand_value)

        if node == r:
            for j in J:
                model.addConstr(
                    x_I[(node, j)] == float(_lookup(I_j, j, "I_j")) - gp.quicksum(y[(node, i, j)] for i in I) + v[(node, j)]
                )
                model.addConstr(v[(node, j)] <= x_C[(node, j)])
                model.addConstr(x_C[(node, j)] == float(_lookup(C_j, j, "C_j")))
        else:
            parent_node = parent[node]
            for j in J:
                model.addConstr(
                    x_I[(node, j)] == x_I[(parent_node, j)] - gp.quicksum(y[(node, i, j)] for i in I) + v[(node, j)]
                )
                model.addConstr(v[(node, j)] <= x_C[(node, j)])
                model.addConstr(
                    x_C[(node, j)] == x_C[(parent_node, j)] + gp.quicksum(float(_dig(K_jl, [j, ell], "K_jℓ")) * z[(parent_node, ell)] for ell in L)
                )

        model.addConstr(gp.quicksum(z[(node, ell)] for ell in L) <= 1.0)

        if node != r:
            parent_node = parent[node]
            for ell in L:
                model.addConstr(z[(parent_node, ell)] <= z[(node, ell)])

    model.optimize()

    has_solution = model.SolCount > 0
    result = {
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_nj^I": {f"{node},{j}": (x_I[(node, j)].X if has_solution else None) for node in nodes for j in J},
        "x_nj^C": {f"{node},{j}": (x_C[(node, j)].X if has_solution else None) for node in nodes for j in J},
        "v_j": {f"{node},{j}": (v[(node, j)].X if has_solution else None) for node in nodes for j in J},
        "w_i": {f"{node},{i}": (w[(node, i)].X if has_solution else None) for node in nodes for i in I},
        "y_ij": {f"{node},{i},{j}": (y[(node, i, j)].X if has_solution else None) for node in nodes for i in I for j in J},
        "z_nℓ": {f"{node},{ell}": (z[(node, ell)].X if has_solution else None) for node in nodes for ell in L},
    }
    result["validation"] = check_solution(data, result) if has_solution else {"passed": False, "reason": "no_incumbent"}
    return result


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
