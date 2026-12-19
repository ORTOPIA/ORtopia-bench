from solver_support import checked_optimize
import json
import os
import sys
import time
from typing import Dict, List, Tuple

import gurobipy as gp
from gurobipy import GRB


def _as_dict(value):
    return value if isinstance(value, dict) else {}


def _as_list(value):
    return value if isinstance(value, list) else []


def _to_float(value, default=0.0):
    try:
        return float(value)
    except (TypeError, ValueError):
        return float(default)


def _to_int(value, default=0):
    try:
        return int(value)
    except (TypeError, ValueError):
        return int(default)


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


def _demand_map(raw, bodies: List[int], colors: List[int], configs: List[int]) -> Dict[Tuple[int, int, int], int]:
    result = {(b, m, j): 0 for b in bodies for m in colors for j in configs}
    if isinstance(raw, dict):
        for key, value in raw.items():
            key_text = str(key).strip().strip("()")
            parts = [item.strip() for item in key_text.split(",")]
            if len(parts) != 3:
                continue
            b, m, j = (_to_int(parts[0], -1), _to_int(parts[1], -1), _to_int(parts[2], -1))
            if (b, m, j) in result:
                result[(b, m, j)] = _to_int(value, 0)
    return result


def _option_map(raw, configs: List[int], options: List[int]) -> Dict[Tuple[int, int], float]:
    result = {(j, w): 0.0 for j in configs for w in options}
    if isinstance(raw, dict):
        for j in configs:
            row = _as_dict(raw.get(str(j), raw.get(j)))
            for w in options:
                if w in row or str(w) in row:
                    result[(j, w)] = _to_float(row.get(w, row.get(str(w))), 0.0)
    elif isinstance(raw, list) and len(raw) == len(configs):
        for j_index, j in enumerate(configs):
            row = _as_list(raw[j_index])
            for w_index, w in enumerate(options):
                if w_index < len(row):
                    result[(j, w)] = _to_float(row[w_index], 0.0)
    return result


def solve(data: dict) -> dict:
    started_at = time.time()
    sets = _as_dict(data.get("sets"))
    bodies = sorted({_to_int(item, 0) for item in _as_list(sets.get("B")) if _to_int(item, 0) > 0})
    colors = sorted({_to_int(item, 0) for item in _as_list(sets.get("M")) if _to_int(item, 0) > 0})
    configs = sorted({_to_int(item, 0) for item in _as_list(sets.get("J")) if _to_int(item, 0) > 0})
    lanes = sorted({_to_int(item, 0) for item in _as_list(sets.get("L")) if _to_int(item, 0) > 0})
    options = sorted({_to_int(item, 0) for item in _as_list(sets.get("W")) if _to_int(item, 0) > 0})

    demand = _demand_map(data.get("d_bmj", data.get("demand_per_model")), bodies, colors, configs)
    total_cars = sum(demand.values())
    upstream_positions = list(range(1, total_cars + 1))
    downstream_positions = list(range(1, total_cars + 1))

    if not bodies or not colors or not configs or not lanes or not options or total_cars <= 0:
        raise ValueError("The CRSP model requires non-empty sets B, M, J, L, W and positive total demand.")

    alpha = _to_float(data.get("alpha", 1.0), 1.0)
    beta = _to_float(data.get("beta", 1.0), 1.0)
    gamma = _to_float(data.get("gamma", 1.0), 1.0)
    color_batch_limit = _to_int(data.get("c_bar", data.get("color_batch_limit", 0)), 0)
    lane_capacity = _to_int(data.get("q_bar", data.get("lane_capacity", 0)), 0)
    sigma = {w: _to_float(_as_dict(data.get("sigma_w")).get(str(w), _as_dict(data.get("sigma_w")).get(w, 0.0)), 0.0) for w in options}
    option_use = _option_map(data.get("r_j_w", data.get("option_requirements")), configs, options)

    model = gp.Model("car_resequencing_with_pbs")
    model.Params.OutputFlag = 0
    if "time_limit_seconds" in data:
        model.Params.TimeLimit = _to_float(data["time_limit_seconds"], 0.0)

    x = model.addVars(upstream_positions, bodies, colors, configs, vtype=GRB.BINARY, name="x")
    f = model.addVars(upstream_positions[:-1], lb=0.0, name="f")
    g = model.addVars(upstream_positions[:-1], lb=0.0, name="g")
    h = model.addVars(upstream_positions, lanes, vtype=GRB.BINARY, name="h")
    y = model.addVars(upstream_positions, downstream_positions, vtype=GRB.BINARY, name="y")
    z = model.addVars(
        [(v, l, i) for v in upstream_positions for l in lanes for i in range(v, total_cars + 1)],
        vtype=GRB.BINARY,
        name="z",
    )
    u = model.addVars(downstream_positions, options, lb=0.0, name="u")
    s = model.addVars(upstream_positions, downstream_positions, configs, vtype=GRB.BINARY, name="s")

    model.setObjective(
        alpha * gp.quicksum(f[i] for i in upstream_positions[:-1])
        + beta * gp.quicksum(g[i] for i in upstream_positions[:-1])
        + gamma * gp.quicksum(u[p, w] for p in downstream_positions for w in options),
        GRB.MINIMIZE,
    )

    model.addConstrs(
        (
            gp.quicksum(x[i, b, m, j] for b in bodies for m in colors for j in configs) == 1
            for i in upstream_positions
        ),
        name="2",
    )
    model.addConstrs(
        (
            gp.quicksum(x[i, b, m, j] for i in upstream_positions) == demand[(b, m, j)]
            for b in bodies for m in colors for j in configs
        ),
        name="3",
    )
    if color_batch_limit > 0 and total_cars > color_batch_limit:
        model.addConstrs(
            (
                gp.quicksum(
                    x[i, b, m, j]
                    for i in range(p, p + color_batch_limit + 1)
                    for b in bodies for j in configs
                ) <= color_batch_limit
                for p in range(1, total_cars - color_batch_limit + 1)
                for m in colors
            ),
            name="4",
        )

    for i in upstream_positions[:-1]:
        for b in bodies:
            model.addConstr(
                f[i] >= gp.quicksum(x[i, b, m, j] for m in colors for j in configs)
                - gp.quicksum(x[i + 1, b, m, j] for m in colors for j in configs),
                name=f"5_{i}_{b}",
            )
        for m in colors:
            model.addConstr(
                g[i] >= gp.quicksum(x[i, b, m, j] for b in bodies for j in configs)
                - gp.quicksum(x[i + 1, b, m, j] for b in bodies for j in configs),
                name=f"6_{i}_{m}",
            )

    model.addConstrs((gp.quicksum(h[i, l] for l in lanes) == 1 for i in upstream_positions), name="7")
    model.addConstrs((gp.quicksum(y[i, p] for p in downstream_positions) == 1 for i in upstream_positions), name="8")
    model.addConstrs((gp.quicksum(y[i, p] for i in upstream_positions) == 1 for p in downstream_positions), name="9")

    for i1 in upstream_positions[:-1]:
        for p1 in downstream_positions:
            for i2 in range(i1 + 1, total_cars + 1):
                for l in lanes:
                    model.addConstr(
                        gp.quicksum(y[i1, p] for p in range(p1, total_cars + 1))
                        + gp.quicksum(y[i2, p] for p in range(1, p1 + 1))
                        + h[i1, l]
                        + h[i2, l]
                        <= 3,
                        name=f"10_{i1}_{p1}_{i2}_{l}",
                    )

    for v in range(2, total_cars + 1):
        for l in lanes:
            for k in range(1, v):
                for i in range(v, total_cars + 1):
                    model.addConstr(
                        h[k, l] + h[v, l] + gp.quicksum(z[v, lane, i] for lane in lanes) - 2
                        <= gp.quicksum(z[k, lane, i_prime] for i_prime in range(k, i) for lane in lanes),
                        name=f"11_{v}_{l}_{k}_{i}",
                    )

    for i in upstream_positions:
        model.addConstr(
            gp.quicksum(z[v, l, i] for v in range(1, i + 1) for l in lanes if (v, l, i) in z) <= 1,
            name=f"12_{i}",
        )
    for v in upstream_positions:
        model.addConstr(
            gp.quicksum(z[v, l, i] for i in range(v, total_cars + 1) for l in lanes if (v, l, i) in z) <= 1,
            name=f"13_{v}",
        )
    for i in upstream_positions:
        model.addConstr(
            gp.quicksum(p * y[i, p] for p in downstream_positions) >= (1 - gp.quicksum(z[i, l, i] for l in lanes if (i, l, i) in z)) * i + 1,
            name=f"14_{i}",
        )
    for i in range(2, total_cars + 1):
        model.addConstr(
            gp.quicksum(p * y[i, p] for p in downstream_positions)
            >= 1 + gp.quicksum(z[v, l, i_prime] for i_prime in range(1, i) for v in range(1, i_prime + 1) for l in lanes if (v, l, i_prime) in z)
            - total_cars * (1 - gp.quicksum(z[i, l, i] for l in lanes if (i, l, i) in z)),
            name=f"15_{i}",
        )
        model.addConstr(
            gp.quicksum(p * y[i, p] for p in downstream_positions)
            <= 1 + gp.quicksum(z[v, l, i_prime] for i_prime in range(1, i) for v in range(1, i_prime + 1) for l in lanes if (v, l, i_prime) in z)
            + total_cars * (1 - gp.quicksum(z[i, l, i] for l in lanes if (i, l, i) in z)),
            name=f"16_{i}",
        )
        for v_pos in range(1, i):
            model.addConstr(
                gp.quicksum(p * y[i, p] for p in downstream_positions) - gp.quicksum(p * y[v_pos, p] for p in downstream_positions)
                >= 1 - total_cars * (1 - gp.quicksum(z[v_pos, l, i] for l in lanes if (v_pos, l, i) in z)),
                name=f"17_{i}_{v_pos}",
            )

    if lane_capacity > 0:
        for i in upstream_positions:
            for l in lanes:
                model.addConstr(
                    gp.quicksum(h[i_prime, l] for i_prime in range(1, i + 1))
                    - gp.quicksum(z[v, l, i_prime] for i_prime in range(1, i + 1) for v in range(1, i_prime + 1) if (v, l, i_prime) in z)
                    <= lane_capacity,
                    name=f"18_{i}_{l}",
                )
    for v in upstream_positions:
        for l in lanes:
            model.addConstr(
                gp.quicksum(z[v, l, i] for i in range(v, total_cars + 1) if (v, l, i) in z) <= h[v, l],
                name=f"19_{v}_{l}",
            )

    config_indicator = {}
    for i in upstream_positions:
        for j in configs:
            config_indicator[(i, j)] = gp.quicksum(x[i, b, m, j] for b in bodies for m in colors)

    for i in upstream_positions:
        for p in downstream_positions:
            for j in configs:
                model.addConstr(s[i, p, j] <= y[i, p], name=f"s_up_{i}_{p}_{j}")
                model.addConstr(s[i, p, j] <= config_indicator[(i, j)], name=f"s_cfg_{i}_{p}_{j}")
                model.addConstr(s[i, p, j] >= y[i, p] + config_indicator[(i, j)] - 1, name=f"s_low_{i}_{p}_{j}")

    for p in downstream_positions:
        for w in options:
            cumulative_option_use = gp.quicksum(
                option_use[(j, w)] * s[i, p_prime, j]
                for p_prime in range(1, p + 1)
                for i in upstream_positions
                for j in configs
            )
            model.addConstr(u[p, w] >= cumulative_option_use - p * sigma[w], name=f"20_{p}_{w}")
            model.addConstr(u[p, w] >= p * sigma[w] - cumulative_option_use, name=f"21_{p}_{w}")

    checked_optimize(model, data)

    downstream_sequence = []
    for p in downstream_positions:
        assigned_i = None
        for i in upstream_positions:
            if model.SolCount > 0 and y[i, p].X > 0.5:
                assigned_i = i
                break
        downstream_sequence.append({"position": p, "upstream_car": assigned_i})

    return {
        "status": _status_name(model.Status),
        "objective_value": model.ObjVal if model.SolCount > 0 else None,
        "solve_time_seconds": time.time() - started_at,
        "downstream_sequence": downstream_sequence,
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


