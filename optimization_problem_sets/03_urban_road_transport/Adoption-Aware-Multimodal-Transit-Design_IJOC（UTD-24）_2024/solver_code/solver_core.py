"""P-Path solver for folder 15.

Required JSON fields:
- H, N, T, T_{core}, T_{latent}, varphi
- beta_hl, tau_hl_r, gamma_ij_r, p_r
- origin_r, destination_r
- A_r, RP_r, x_pi, g_pi, M_pi_r

Optional JSON fields:
- Z_fixed
"""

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


def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current


def _require_list(data, field_name):
    value = data.get(field_name)
    if not isinstance(value, list) or not value:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value


def _require_dict(data, field_name):
    value = data.get(field_name)
    if not isinstance(value, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value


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
    return model


def _arc_tuple(arc, field_name):
    if not isinstance(arc, (list, tuple)) or len(arc) != 2:
        raise ValueError(f"Each element of {field_name} must be a pair (h,l).")
    return arc[0], arc[1]


def solve(data):
    start_time = time_module.time()

    H = _require_list(data, "H")
    N = _require_list(data, "N")
    T = _require_list(data, "T")
    T_core = _require_list(data, "T_{core}")
    T_latent = _require_list(data, "T_{latent}")
    beta_hl = _require_dict(data, "beta_hl")
    tau_hl_r = _require_dict(data, "tau_hl_r")
    gamma_ij_r = _require_dict(data, "gamma_ij_r")
    p_r = _require_dict(data, "p_r")
    origin_r = _require_dict(data, "origin_r")
    destination_r = _require_dict(data, "destination_r")
    A_r = _require_dict(data, "A_r")
    RP_r = _require_dict(data, "RP_r")
    x_pi = _require_dict(data, "x_pi")
    g_pi = _require_dict(data, "g_pi")
    M_pi_r = _require_dict(data, "M_pi_r")

    phi = float(data["varphi"])
    fixed_arcs_raw = data.get("Z_fixed", [])
    if not isinstance(fixed_arcs_raw, list):
        raise ValueError("Z_fixed must be a list when provided.")
    if set(T_core).intersection(T_latent):
        raise ValueError("T_{core} and T_{latent} must be disjoint.")

    fixed_arcs = [_arc_tuple(arc, "Z_fixed") for arc in fixed_arcs_raw]
    hub_arcs = [(h, l) for h in H for l in H]
    node_arcs = [(i, j) for i in N for j in N]
    hub_set = set(H)

    model = _new_model("P_Path")
    model.ModelSense = GRB.MINIMIZE

    z = {(h, l): model.addVar(vtype=GRB.BINARY, name=f"z_{h}_{l}") for h, l in hub_arcs}
    x = {(r, h, l): model.addVar(vtype=GRB.BINARY, name=f"x_{r}_{h}_{l}") for r in T for h, l in hub_arcs}
    y = {(r, i, j): model.addVar(vtype=GRB.BINARY, name=f"y_{r}_{i}_{j}") for r in T for i, j in node_arcs}
    g = {r: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"g_{r}") for r in T}

    f = {}
    lambda_var = {}
    union_paths = {}
    alt_paths = {}
    for r in T_latent:
        alt = _lookup(A_r, r, "A_r")
        robust = _lookup(RP_r, r, "RP_r")
        if not isinstance(alt, list) or not isinstance(robust, list):
            raise ValueError(f"A_r[{r!r}] and RP_r[{r!r}] must be lists.")
        alt_paths[r] = alt
        union_paths[r] = []
        seen = set()
        for path_key in alt + robust:
            if path_key not in seen:
                seen.add(path_key)
                union_paths[r].append(path_key)
                f[(r, path_key)] = model.addVar(vtype=GRB.BINARY, name=f"f_{r}_{path_key}")
        for path_key in alt:
            lambda_var[(r, path_key)] = model.addVar(vtype=GRB.BINARY, name=f"lambda_{r}_{path_key}")

    model.setObjective(
        gp.quicksum(float(_dig(beta_hl, [h, l], "beta_hl")) * z[(h, l)] for h, l in hub_arcs)
        + gp.quicksum(float(_lookup(p_r, r, "p_r")) * g[r] for r in T_core)
        + gp.quicksum(
            float(_lookup(p_r, r, "p_r"))
            * gp.quicksum(
                (float(_dig(g_pi, [r, path_key], "g_pi")) - phi) * lambda_var[(r, path_key)]
                for path_key in alt_paths[r]
            )
            for r in T_latent
        )
    )

    for h in H:
        model.addConstr(
            gp.quicksum(z[(h, l)] for l in H) == gp.quicksum(z[(l, h)] for l in H),
            name=f"balance_{h}",
        )

    for h, l in fixed_arcs:
        model.addConstr(z[(h, l)] == 1.0, name=f"fixed_{h}_{l}")

    for r in T:
        origin = _lookup(origin_r, r, "origin_r")
        destination = _lookup(destination_r, r, "destination_r")
        model.addConstr(
            g[r]
            == gp.quicksum(float(_dig(tau_hl_r, [r, h, l], "tau_hl_r")) * x[(r, h, l)] for h, l in hub_arcs)
            + gp.quicksum(float(_dig(gamma_ij_r, [r, i, j], "gamma_ij_r")) * y[(r, i, j)] for i, j in node_arcs),
            name=f"gdef_{r}",
        )

        for node in N:
            hub_flow = gp.LinExpr()
            if node in hub_set:
                hub_flow = gp.quicksum(x[(r, node, h)] - x[(r, h, node)] for h in H)
            shuttle_flow = gp.quicksum(y[(r, node, j)] - y[(r, j, node)] for j in N)
            rhs = 1.0 if node == origin else -1.0 if node == destination else 0.0
            model.addConstr(hub_flow + shuttle_flow == rhs, name=f"flow_{r}_{node}")

        for h, l in hub_arcs:
            model.addConstr(x[(r, h, l)] <= z[(h, l)], name=f"link_{r}_{h}_{l}")

    for r in T_latent:
        for path_key in union_paths[r]:
            arc_list = _dig(x_pi, [r, path_key], "x_pi")
            if not isinstance(arc_list, list):
                raise ValueError(f"x_pi[{r!r}][{path_key!r}] must be a list of arcs.")
            path_arcs = [_arc_tuple(arc, f"x_pi[{r!r}][{path_key!r}]") for arc in arc_list]
            path_arc_set = set(path_arcs)
            big_m = float(_dig(M_pi_r, [r, path_key], "M_pi_r"))
            path_cost = float(_dig(g_pi, [r, path_key], "g_pi"))

            for h, l in path_arcs:
                model.addConstr(f[(r, path_key)] <= z[(h, l)], name=f"cover_{r}_{path_key}_{h}_{l}")

            model.addConstr(
                gp.quicksum(z[(h, l)] for h, l in path_arcs) - len(path_arcs) + 1.0 <= f[(r, path_key)],
                name=f"path_active_{r}_{path_key}",
            )
            model.addConstr(
                g[r] <= path_cost + big_m * (1.0 - f[(r, path_key)]),
                name=f"ub_{r}_{path_key}",
            )

            if (r, path_key) in lambda_var:
                outside_arcs = [(h, l) for h, l in hub_arcs if (h, l) not in path_arc_set]
                model.addConstr(lambda_var[(r, path_key)] <= f[(r, path_key)], name=f"lam_f_{r}_{path_key}")
                for h, l in outside_arcs:
                    model.addConstr(
                        lambda_var[(r, path_key)] <= 1.0 - x[(r, h, l)],
                        name=f"lam_out_{r}_{path_key}_{h}_{l}",
                    )
                model.addConstr(
                    lambda_var[(r, path_key)]
                    >= gp.quicksum(x[(r, h, l)] for h, l in path_arcs)
                    - len(path_arcs)
                    - gp.quicksum(x[(r, h, l)] for h, l in outside_arcs)
                    + 1.0,
                    name=f"lam_lb_{r}_{path_key}",
                )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName: v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "z_hl": {f"{h},{l}": (z[(h, l)].X if has_solution else None) for h, l in hub_arcs},
        "x_hl_r": {f"{r},{h},{l}": (x[(r, h, l)].X if has_solution else None) for r in T for h, l in hub_arcs},
        "y_ij_r": {f"{r},{i},{j}": (y[(r, i, j)].X if has_solution else None) for r in T for i, j in node_arcs},
        "g_r": {str(r): (g[r].X if has_solution else None) for r in T},
        "f_pi_r": {f"{r},{path_key}": (f[(r, path_key)].X if has_solution else None) for (r, path_key) in f},
        "lambda_pi_r": {
            f"{r},{path_key}": (lambda_var[(r, path_key)].X if has_solution else None)
            for (r, path_key) in lambda_var
        },
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
