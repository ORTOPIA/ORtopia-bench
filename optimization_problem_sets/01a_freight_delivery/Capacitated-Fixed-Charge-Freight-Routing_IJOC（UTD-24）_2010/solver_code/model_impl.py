from constraint_validation import checked_optimize
import json
import os
import time as time_module

import gurobipy as gp
from gurobipy import GRB


def require(data, key):
    if key not in data:
        raise KeyError(f"Missing required field: {key}")
    return data[key]


def as_str_list(values, key):
    if not isinstance(values, list):
        raise TypeError(f"Field {key} must be a list.")
    return [str(item) for item in values]


def as_float(value, key):
    try:
        return float(value)
    except Exception as exc:
        raise TypeError(f"Field {key} must be a number.") from exc


def arc_list(values, key):
    if not isinstance(values, list):
        raise TypeError(f"Field {key} must be a list of [i, j] pairs.")
    arcs = []
    for item in values:
        if not isinstance(item, list) or len(item) != 2:
            raise TypeError(f"Field {key} must contain [i, j] pairs.")
        arcs.append((str(item[0]), str(item[1])))
    return arcs


def path_list(values, key):
    if not isinstance(values, list):
        raise TypeError(f"Field {key} must be a list of paths.")
    paths = []
    for index, path in enumerate(values):
        if not isinstance(path, list) or not path:
            raise TypeError(f"Path {index} in {key} must be a non-empty arc list.")
        normalized_path = []
        for arc in path:
            if not isinstance(arc, list) or len(arc) != 2:
                raise TypeError(f"Each path arc in {key} must be [i, j].")
            normalized_path.append((str(arc[0]), str(arc[1])))
        paths.append(normalized_path)
    return paths


def nested_value(table, *indices):
    current = table
    for index in indices:
        if not isinstance(current, dict):
            raise KeyError(f"Missing indexed value for {indices}")
        current = current[str(index)]
    return current


STATUS_NAMES = {
    GRB.LOADED: "LOADED",
    GRB.OPTIMAL: "OPTIMAL",
    GRB.INFEASIBLE: "INFEASIBLE",
    GRB.INF_OR_UNBD: "INF_OR_UNBD",
    GRB.UNBOUNDED: "UNBOUNDED",
    GRB.CUTOFF: "CUTOFF",
    GRB.ITERATION_LIMIT: "ITERATION_LIMIT",
    GRB.NODE_LIMIT: "NODE_LIMIT",
    GRB.TIME_LIMIT: "TIME_LIMIT",
    GRB.SOLUTION_LIMIT: "SOLUTION_LIMIT",
    GRB.INTERRUPTED: "INTERRUPTED",
    GRB.NUMERIC: "NUMERIC",
    GRB.SUBOPTIMAL: "SUBOPTIMAL",
    GRB.INPROGRESS: "INPROGRESS",
    GRB.USER_OBJ_LIMIT: "USER_OBJ_LIMIT",
}


def solve(data):
    start_time = time_module.time()

    A = arc_list(require(data, "A"), "A")
    K = as_str_list(require(data, "K"), "K")
    P_k = require(data, "P_k")

    d_k = require(data, "d_k")
    c_ij = require(data, "c_ij")
    f_ij = require(data, "f_ij")
    u_ij = require(data, "u_ij")

    normalized_P_k = {}
    for k in K:
        normalized_P_k[k] = path_list(nested_value(P_k, k), f"P_k[{k}]")

    model = gp.Model("fixed_charge_network_flow_path_formulation")
    model.Params.OutputFlag = 0

    y_ij = {(i, j): model.addVar(vtype=GRB.BINARY, name=f"y_{i}_{j}") for i, j in A}
    x_p_k = {
        (k, path_index): model.addVar(vtype=GRB.BINARY, name=f"x_{k}_{path_index}")
        for k in K
        for path_index in range(len(normalized_P_k[k]))
    }

    model.setObjective(
        gp.quicksum(
            as_float(nested_value(d_k, k), f"d_k[{k}]")
            * gp.quicksum(
                as_float(nested_value(c_ij, i, j), f"c_ij[{i}][{j}]")
                for i, j in normalized_P_k[k][path_index]
            )
            * x_p_k[(k, path_index)]
            for k in K
            for path_index in range(len(normalized_P_k[k]))
        )
        + gp.quicksum(
            as_float(nested_value(f_ij, i, j), f"f_ij[{i}][{j}]") * y_ij[(i, j)]
            for i, j in A
        ),
        GRB.MINIMIZE,
    )

    for k in K:
        model.addConstr(
            gp.quicksum(x_p_k[(k, path_index)] for path_index in range(len(normalized_P_k[k]))) == 1,
            name=f"constraint_7_{k}",
        )

    for i, j in A:
        model.addConstr(
            gp.quicksum(
                as_float(nested_value(d_k, k), f"d_k[{k}]") * x_p_k[(k, path_index)]
                for k in K
                for path_index, path in enumerate(normalized_P_k[k])
                if (i, j) in path
            )
            <= as_float(nested_value(u_ij, i, j), f"u_ij[{i}][{j}]") * y_ij[(i, j)],
            name=f"constraint_8_{i}_{j}",
        )

        for k in K:
            model.addConstr(
                gp.quicksum(
                    x_p_k[(k, path_index)]
                    for path_index, path in enumerate(normalized_P_k[k])
                    if (i, j) in path
                )
                <= y_ij[(i, j)],
                name=f"constraint_10_{k}_{i}_{j}",
            )

    model.Params.TimeLimit=3600
    model.Params.Threads=2
    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "full_constraint_validation": model._full_constraint_validation,
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else None,
        "status": STATUS_NAMES.get(model.Status, str(model.Status)),
        "objective_value": None if not has_solution else float(model.ObjVal),
        "solve_time_seconds": time_module.time() - start_time,
        "model_variant": "path_formulation",
        "y_ij": {
            f"{i},{j}": float(var.X)
            for (i, j), var in y_ij.items()
            if has_solution
        },
        "x_p_k": {
            f"{k},{path_index}": float(var.X)
            for (k, path_index), var in x_p_k.items()
            if has_solution
        },
    }


def main():
    input_json_path = os.environ.get("INPUT_JSON_PATH", "").strip()
    output_json_path = os.environ.get("OUTPUT_JSON_PATH", "").strip()
    data = {}

    if input_json_path:
        with open(input_json_path, "r", encoding="utf-8") as file:
            data = json.load(file)

    result = solve(data)

    if output_json_path:
        with open(output_json_path, "w", encoding="utf-8") as file:
            json.dump(result, file, ensure_ascii=False, indent=2)
    else:
        print(json.dumps(result, ensure_ascii=False, indent=2))


