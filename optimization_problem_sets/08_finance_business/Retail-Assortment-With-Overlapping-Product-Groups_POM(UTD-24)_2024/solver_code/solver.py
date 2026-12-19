import json
import math
import os
import sys
import time
from typing import Dict, List, Set, Tuple

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)



def _as_dict(value):
    return value if isinstance(value, dict) else {}


def _as_list(value):
    return value if isinstance(value, list) else []


def _to_float(value, default=None):
    if value is None:
        raise KeyError("Missing numerical model coefficient; no zero fallback is allowed.")
    if isinstance(value, bool):
        raise ValueError("Boolean value is not a numerical coefficient.")
    result = float(value)
    if not math.isfinite(result):
        raise ValueError("Every model coefficient must be finite.")
    return result


def _to_int(value, default=None):
    result = _to_float(value)
    if not result.is_integer():
        raise ValueError("Integer dimension/index required; fractional values are not truncated.")
    return int(result)


def _load_input() -> dict:
    if len(sys.argv) > 1:
        with open(sys.argv[1], "r", encoding="utf-8") as handle:
            return json.load(handle)

    env_path = os.environ.get("INPUT_JSON_PATH", "").strip()
    if env_path:
        with open(env_path, "r", encoding="utf-8") as handle:
            return json.load(handle)

    payload = sys.stdin.read().strip()
    if not payload:
        raise ValueError("No input JSON was provided.")
    return json.loads(payload)


def _status_name(status_code: int) -> str:
    status_map = {
        GRB.OPTIMAL: "OPTIMAL",
        GRB.INFEASIBLE: "INFEASIBLE",
        GRB.UNBOUNDED: "UNBOUNDED",
        GRB.TIME_LIMIT: "TIME_LIMIT",
        GRB.INTERRUPTED: "INTERRUPTED",
    }
    return status_map.get(status_code, str(status_code))


def _raise_missing(message: str):
    raise ValueError(message)


def _extract_vector(raw, size: int, name: str) -> List[float]:
    if isinstance(raw, list):
        if len(raw) != size:
            raise ValueError(f"{name} must contain exactly {size} entries.")
        return [_to_float(item, 0.0) for item in raw]

    if isinstance(raw, dict):
        values = []
        for index in range(size):
            one_based = index + 1
            if one_based not in raw and str(one_based) not in raw:
                raise ValueError(f"Missing value for {name}[{one_based}].")
            values.append(_to_float(raw.get(one_based, raw.get(str(one_based))), 0.0))
        return values

    raise ValueError(f"{name} must be provided as a list or dict.")


def _extract_matrix(raw, rows: int, cols: int, name: str) -> List[List[float]]:
    if isinstance(raw, list):
        if len(raw) != rows:
            raise ValueError(f"{name} must contain exactly {rows} rows.")
        matrix = []
        for row_index in range(rows):
            row = _as_list(raw[row_index])
            if len(row) != cols:
                raise ValueError(f"Row {row_index + 1} of {name} must contain exactly {cols} entries.")
            matrix.append([_to_float(item, 0.0) for item in row])
        return matrix

    if isinstance(raw, dict):
        matrix = []
        for row_index in range(rows):
            row_key = row_index + 1
            row = _as_dict(raw.get(row_key, raw.get(str(row_key))))
            if not row:
                raise ValueError(f"Missing row {row_key} in {name}.")
            matrix.append(
                [
                    _to_float(row.get(col_index + 1, row.get(str(col_index + 1))), 0.0)
                    if (col_index + 1) in row or str(col_index + 1) in row
                    else _raise_missing(f"Missing value for {name}[{row_key},{col_index + 1}].")
                    for col_index in range(cols)
                ]
            )
        return matrix

    raise ValueError(f"{name} must be provided as a list or dict.")


def _extract_3d(raw, first: int, second_sizes: List[int], name: str) -> Dict[Tuple[int, int, int], float]:
    result = {}
    if isinstance(raw, dict):
        for i in range(first):
            first_key = i + 1
            by_n = _as_dict(raw.get(first_key, raw.get(str(first_key))))
            if not by_n:
                raise ValueError(f"Missing first-dimension entry {first_key} in {name}.")
            for n, k_size in enumerate(second_sizes):
                second_key = n + 1
                by_k = _as_dict(by_n.get(second_key, by_n.get(str(second_key))))
                if not by_k:
                    raise ValueError(f"Missing second-dimension entry {second_key} in {name}[{first_key},*].")
                for k in range(k_size):
                    third_key = k + 1
                    if third_key not in by_k and str(third_key) not in by_k:
                        raise ValueError(f"Missing value for {name}[{first_key},{second_key},{third_key}].")
                    result[(i, n, k)] = _to_float(by_k.get(third_key, by_k.get(str(third_key))), 0.0)
        return result

    if isinstance(raw, list):
        if len(raw) != first:
            raise ValueError(f"{name} must contain exactly {first} first-dimension slices.")
        for i in range(first):
            by_n = _as_list(raw[i])
            if len(by_n) != len(second_sizes):
                raise ValueError(f"Slice {i + 1} of {name} must contain exactly {len(second_sizes)} nest entries.")
            for n, k_size in enumerate(second_sizes):
                by_k = _as_list(by_n[n])
                if len(by_k) != k_size:
                    raise ValueError(f"Slice {name}[{i + 1},{n + 1},*] must contain exactly {k_size} entries.")
                for k in range(k_size):
                    result[(i, n, k)] = _to_float(by_k[k], 0.0)
        return result

    raise ValueError(f"{name} must be provided as a list or dict.")


def _extract_breakpoint_matrix(raw, second_sizes: List[int], name: str) -> Dict[Tuple[int, int], float]:
    result = {}
    if isinstance(raw, dict):
        for n, k_size in enumerate(second_sizes):
            row_key = n + 1
            row = _as_dict(raw.get(row_key, raw.get(str(row_key))))
            if not row:
                raise ValueError(f"Missing row {row_key} in {name}.")
            for k in range(k_size):
                col_key = k + 1
                if col_key not in row and str(col_key) not in row:
                    raise ValueError(f"Missing value for {name}[{row_key},{col_key}].")
                result[(n, k)] = _to_float(row.get(col_key, row.get(str(col_key))), 0.0)
        return result

    if isinstance(raw, list):
        if len(raw) != len(second_sizes):
            raise ValueError(f"{name} must contain exactly {len(second_sizes)} rows.")
        for n, k_size in enumerate(second_sizes):
            row = _as_list(raw[n])
            if len(row) != k_size:
                raise ValueError(f"Row {n + 1} of {name} must contain exactly {k_size} entries.")
            for k in range(k_size):
                result[(n, k)] = _to_float(row[k], 0.0)
        return result

    raise ValueError(f"{name} must be provided as a list or dict.")


def _extract_nest_members(raw, m: int, n_count: int) -> Dict[int, Set[int]]:
    if not isinstance(raw, (dict, list)):
        raise ValueError("S_n must be provided explicitly for every nest.")

    members: Dict[int, Set[int]] = {}
    for n in range(n_count):
        row_key = n + 1
        row = _as_list(raw.get(row_key, raw.get(str(row_key)))) if isinstance(raw, dict) else (_as_list(raw[n]) if n < len(raw) else [])
        if isinstance(raw, dict) and row_key not in raw and str(row_key) not in raw:
            raise KeyError(f"Missing S_n[{row_key}].")
        if isinstance(raw, list) and n >= len(raw):
            raise KeyError(f"Missing S_n[{row_key}].")

        members[n] = set()
        for item in row:
            index = _to_int(item, 0)
            if index < 1 or index > m:
                raise ValueError(f"Item index {item} in S_n[{row_key}] is outside 1..{m}.")
            members[n].add(index - 1)
    return members


def _add_linear_constraints(model: gp.Model, x_vars, constraints: List[dict]) -> None:
    for index, constraint in enumerate(constraints):
        constraint = _as_dict(constraint)
        coeffs = _as_list(constraint.get("coefficients", constraint.get("a")))
        if len(coeffs) != len(x_vars):
            raise ValueError(f"Constraint {index} has the wrong coefficient length.")
        lhs = gp.quicksum(_to_float(coeffs[i], 0.0) * x_vars[i] for i in range(len(x_vars)))
        rhs = _to_float(constraint.get("rhs", constraint.get("b")), 0.0)
        sense = str(constraint.get("sense", "<=")).strip()
        if sense == "<=":
            model.addConstr(lhs <= rhs, name=f"X_{index}")
        elif sense == ">=":
            model.addConstr(lhs >= rhs, name=f"X_{index}")
        elif sense == "=":
            model.addConstr(lhs == rhs, name=f"X_{index}")
        else:
            raise ValueError(f"Unsupported sense '{sense}' in assortment constraints.")


def solve(data: dict) -> dict:
    if data.get("assortment_direct_layout") == "heterogeneous-overlap-v2":
        from ranked_assortment import improve, check_overlap
        result = improve(data)
        result["validation"] = check_overlap(data, result)
        if not result["validation"]["passed"]:
            raise ValueError(result["validation"])
        return result
    if data.get("assortment_direct_layout")=="ranked-shared-attraction-bitset-v1":
        from ranked_assortment import merchandise_solve
        return merchandise_solve(data)
    if 'assortment_population' in data:
        from assort_model import solve_assortment
        return solve_assortment(data)
    started_at = time.time()
    dimensions = _as_dict(data.get("dimensions"))
    m = _to_int(dimensions.get("m"), 0)
    n_count = _to_int(dimensions.get("N"), 0)
    if m <= 0 or n_count <= 0:
        raise ValueError("Positive dimensions m and N are required.")

    parameters = _as_dict(data.get("parameters"))
    k_sizes = [_to_int(value) for value in _as_list(parameters.get("K_n"))]
    if any(k < 1 for k in k_sizes):
        raise ValueError("Each K_n must be a positive integer.")
    if len(k_sizes) != n_count:
        raise ValueError("K_n must define the breakpoint count for every nest n.")

    nest_members = _extract_nest_members(parameters.get("S_n"), m, n_count)
    a = _extract_matrix(parameters.get("a_in"), m, n_count, "a_in")
    alpha = _extract_matrix(parameters.get("alpha_in"), m, n_count, "alpha_in")
    b = _extract_3d(parameters.get("b_ink"), m, k_sizes, "b_ink")
    d = _extract_breakpoint_matrix(parameters.get("d_nk"), k_sizes, "d_nk")
    c_value = _to_float(parameters.get("c"), 0.0)
    v0 = _extract_vector(parameters.get("v0_n"), n_count, "v0_n")
    l_values = _extract_vector(parameters.get("L_n"), n_count, "L_n")
    utilities = _extract_vector(parameters.get("v_i"), m, "v_i")
    delta = _extract_breakpoint_matrix(parameters.get("Delta_nk"), k_sizes, "Delta_nk")
    if c_value <= 0.0:
        raise ValueError("The denominator constant c must be positive for Assort-MILP.")

    if "constraints" not in data:
        raise KeyError("Missing explicit F/g constraint list; use [] only for a declared unconstrained assortment.")
    linear_constraints = data["constraints"]
    if not isinstance(linear_constraints, list):
        raise ValueError("constraints must be an explicit list.")

    total_d = sum(d.values())
    if any(value < 0.0 for value in d.values()):
        raise ValueError("All d_nk values must be non-negative to define valid Charnes-Cooper bounds.")
    l_w = 1.0 / (c_value + total_d)
    u_w = 1.0 / c_value

    model = gp.Model("constrained_assortment_cnl_assort_milp")
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600

    x = model.addVars(m, vtype=GRB.BINARY, name="x")
    y = {(n, k): model.addVar(vtype=GRB.BINARY, name=f"y[{n + 1},{k + 1}]") for n in range(n_count) for k in range(k_sizes[n])}
    w = model.addVar(lb=l_w, ub=u_w, name="w")
    wx = model.addVars(m, lb=0.0, ub=u_w, name="wx")
    wy = {(n, k): model.addVar(lb=0.0, ub=u_w, name=f"wy[{n + 1},{k + 1}]") for n in range(n_count) for k in range(k_sizes[n])}
    wz = {(n, k): model.addVar(lb=0.0, ub=u_w, name=f"wz[{n + 1},{k + 1}]") for n in range(n_count) for k in range(k_sizes[n])}
    ws = {(i, n, k): model.addVar(lb=0.0, ub=u_w, name=f"ws[{i + 1},{n + 1},{k + 1}]") for i in range(m) for n in range(n_count) for k in range(k_sizes[n])}

    _add_linear_constraints(model, [x[i] for i in range(m)], linear_constraints)

    model.setObjective(
        gp.quicksum(a[i][n] * wx[i] for i in range(m) for n in range(n_count))
        + gp.quicksum(b[(i, n, k)] * ws[(i, n, k)] for i in range(m) for n in range(n_count) for k in range(k_sizes[n])),
        GRB.MAXIMIZE,
    )

    model.addConstr(
        c_value * w + gp.quicksum(d[(n, k)] * wz[(n, k)] for n in range(n_count) for k in range(k_sizes[n])) == 1.0,
        name="6a",
    )

    for n in range(n_count):
        model.addConstr(
            gp.quicksum(alpha[i][n] * utilities[i] * wx[i] for i in nest_members[n])
            == (l_values[n] - v0[n]) * w + gp.quicksum(delta[(n, k)] * wz[(n, k)] for k in range(k_sizes[n])),
            name=f"6b_{n + 1}",
        )
        for k in range(k_sizes[n] - 1):
            model.addConstr(wy[(n, k + 1)] <= wy[(n, k)], name=f"7a_{n + 1}_{k + 1}")
            model.addConstr(wy[(n, k)] <= wz[(n, k)], name=f"7b_{n + 1}_{k + 1}")
        for k in range(k_sizes[n] - 2):
            model.addConstr(wz[(n, k + 1)] <= wy[(n, k)], name=f"8_{n + 1}_{k + 1}")

    for i in range(m):
        model.addConstr(w - u_w * (1.0 - x[i]) <= wx[i], name=f"12a_{i + 1}")
        model.addConstr(wx[i] <= w, name=f"12b_{i + 1}")
        model.addConstr(wx[i] <= u_w * x[i], name=f"12c_{i + 1}")

    for n in range(n_count):
        for k in range(k_sizes[n]):
            model.addConstr(w - u_w * (1.0 - y[(n, k)]) <= wy[(n, k)], name=f"13a_{n + 1}_{k + 1}")
            model.addConstr(wy[(n, k)] <= w, name=f"13b_{n + 1}_{k + 1}")
            model.addConstr(wy[(n, k)] <= u_w * y[(n, k)], name=f"13c_{n + 1}_{k + 1}")
            model.addConstr(wz[(n, k)] <= w, name=f"15a_{n + 1}_{k + 1}")

    for i in range(m):
        for n in range(n_count):
            for k in range(k_sizes[n]):
                model.addConstr(ws[(i, n, k)] <= wx[i], name=f"9a_{i + 1}_{n + 1}_{k + 1}")
                model.addConstr(ws[(i, n, k)] <= wz[(n, k)], name=f"9b_{i + 1}_{n + 1}_{k + 1}")
                model.addConstr(ws[(i, n, k)] >= wx[i] + wz[(n, k)] - w, name=f"10_{i + 1}_{n + 1}_{k + 1}")
                model.addConstr(ws[(i, n, k)] <= w, name=f"15b_{i + 1}_{n + 1}_{k + 1}")

    model.optimize()
    validation=_validation.audit_gurobi_model(model) if model.SolCount else None
    decision_values={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}


    selected_items = [index + 1 for index in range(m) if model.SolCount > 0 and x[index].X > 0.5]
    selected_breakpoints = {
        str(n + 1): [k + 1 for k in range(k_sizes[n]) if model.SolCount > 0 and y[(n, k)].X > 0.5]
        for n in range(n_count)
    }

    return {
        "status": "validation_failed" if validation is not None and not validation['passed'] else _status_name(model.Status),
        "validation":validation,"decision_values":decision_values,
        "objective_value": model.ObjVal if model.SolCount > 0 else None,
        "solve_time_seconds": time.time() - started_at,
        "model_variant": "Assort-MILP",
        "w": w.X if model.SolCount > 0 else None,
        "selected_items": selected_items,
        "selected_breakpoints": selected_breakpoints,
    }


def main() -> None:
    try:
        data = _load_input()
        result = solve(data)
    except Exception as exc:
        result = {
            "status": "ERROR",
            "objective_value": None,
            "solve_time_seconds": 0.0,
            "error_message": str(exc),
        }
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
