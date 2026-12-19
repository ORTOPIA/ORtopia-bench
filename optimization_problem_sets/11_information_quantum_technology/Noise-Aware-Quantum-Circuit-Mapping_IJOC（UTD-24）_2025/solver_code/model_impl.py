from solver_support import checked_optimize
import json
import os
import sys
import time
from collections import deque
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


def _normalize_pairs(raw_pairs) -> List[Tuple[str, str]]:
    pairs = []
    for item in _as_list(raw_pairs):
        if isinstance(item, (list, tuple)) and len(item) >= 2:
            pairs.append((str(item[0]), str(item[1])))
    return pairs


def _all_pairs_shortest_paths(vertices: List[str], edges: List[Tuple[str, str]]) -> Dict[Tuple[str, str], float]:
    adjacency = {vertex: set() for vertex in vertices}
    for u, v in edges:
        adjacency.setdefault(u, set()).add(v)
        adjacency.setdefault(v, set()).add(u)

    distances = {}
    for source in vertices:
        queue = deque([(source, 0)])
        seen = {source}
        while queue:
            node, dist = queue.popleft()
            distances[(source, node)] = float(dist)
            for neighbor in adjacency.get(node, set()):
                if neighbor not in seen:
                    seen.add(neighbor)
                    queue.append((neighbor, dist + 1))
        for target in vertices:
            distances.setdefault((source, target), 0.0 if source == target else float(len(vertices)))
    return distances


def _cost_by_vertex(raw_costs, vertices: List[str]) -> Dict[str, float]:
    costs_raw = _as_dict(raw_costs)
    return {vertex: _to_float(costs_raw.get(vertex, costs_raw.get(str(vertex), 0.0)), 0.0) for vertex in vertices}


def _cost_by_arc(raw_costs, arcs: List[Tuple[str, str]]) -> Dict[Tuple[str, str], float]:
    costs_raw = _as_dict(raw_costs)
    costs = {}
    for i, j in arcs:
        row = _as_dict(costs_raw.get(i, costs_raw.get(str(i), {})))
        costs[(i, j)] = _to_float(row.get(j, row.get(str(j), 0.0)), 0.0)
    return costs


def _crosstalk_costs(
    data: dict,
    arcs: List[Tuple[str, str]],
    arc_neighbors: Dict[Tuple[str, str], List[str]],
    single_qubit_costs: Dict[str, float],
) -> Dict[Tuple[str, str, str], float]:
    direct_costs_raw = _as_dict(data.get("crosstalk_costs", data.get("E_ijk")))
    if direct_costs_raw:
        costs = {}
        for i, j in arcs:
            row = _as_dict(direct_costs_raw.get(i, direct_costs_raw.get(str(i), {})))
            row2 = _as_dict(row.get(j, row.get(str(j), {})))
            for k in arc_neighbors[(i, j)]:
                costs[(i, j, k)] = _to_float(row2.get(k, row2.get(str(k), 0.0)), 0.0)
        return costs

    ratios_raw = _as_dict(data.get("error_rate_ratios", data.get("r_ijk")))
    costs = {}
    for i, j in arcs:
        row = _as_dict(ratios_raw.get(i, ratios_raw.get(str(i), {})))
        row2 = _as_dict(row.get(j, row.get(str(j), {})))
        for k in arc_neighbors[(i, j)]:
            ratio = _to_float(row2.get(k, row2.get(str(k), 1.0)), 1.0)
            costs[(i, j, k)] = max(0.0, (ratio - 1.0) * single_qubit_costs.get(k, 0.0))
    return costs


def solve(data: dict) -> dict:
    started_at = time.time()
    sets = _as_dict(data.get("sets"))
    logical_qubits = [str(item) for item in _as_list(sets.get("Q", data.get("logical_qubits")))]
    physical_vertices = [str(item) for item in _as_list(sets.get("V", data.get("physical_vertices")))]
    if not logical_qubits or not physical_vertices:
        raise ValueError("The routing model requires non-empty sets Q and V.")

    layers_raw = _as_list(data.get("layers", data.get("L_t")))
    layers = [_normalize_pairs(layer) for layer in layers_raw]
    if not layers:
        raise ValueError("The routing model requires at least one logical layer.")
    time_points = list(range(1, len(layers) + 1))
    transition_points = list(range(1, len(layers)))

    hardware_edges = _normalize_pairs(data.get("A_H", data.get("hardware_edges")))
    if not hardware_edges:
        raise ValueError("The routing model requires at least one hardware edge.")

    directed_arcs = sorted(set(hardware_edges + [(v, u) for u, v in hardware_edges]))
    adjacency = {vertex: set() for vertex in physical_vertices}
    for u, v in hardware_edges:
        adjacency.setdefault(u, set()).add(v)
        adjacency.setdefault(v, set()).add(u)

    raw_distances = _as_dict(data.get("d_H"))
    if raw_distances:
        distances = {}
        for i in physical_vertices:
            row = _as_dict(raw_distances.get(i, raw_distances.get(str(i), {})))
            for j in physical_vertices:
                distances[(i, j)] = _to_float(row.get(j, row.get(str(j), 0.0)), 0.0)
    else:
        distances = _all_pairs_shortest_paths(physical_vertices, hardware_edges)

    initial_mapping = _as_dict(data.get("initial_mapping"))
    lambda_weight = max(0.0, min(1.0, _to_float(data.get("lambda_weight", data.get("lambda", 0.5)), 0.5)))
    single_qubit_costs = _cost_by_vertex(data.get("single_qubit_costs", data.get("E_i")), physical_vertices)
    two_qubit_costs = _cost_by_arc(data.get("two_qubit_costs", data.get("E_ij")), directed_arcs)

    arc_neighbors = {}
    for i, j in directed_arcs:
        arc_neighbors[(i, j)] = sorted((adjacency.get(i, set()) - {j}) | (adjacency.get(j, set()) - {i}))
    crosstalk_costs = _crosstalk_costs(data, directed_arcs, arc_neighbors, single_qubit_costs)

    model = gp.Model("noise_aware_token_allocation_problem")
    model.Params.OutputFlag = 0
    if "time_limit_seconds" in data:
        model.Params.TimeLimit = _to_float(data["time_limit_seconds"], 0.0)

    w = model.addVars(logical_qubits, physical_vertices, time_points, vtype=GRB.BINARY, name="w")
    x = model.addVars(logical_qubits, physical_vertices, physical_vertices, transition_points, vtype=GRB.BINARY, name="x")
    z = {}
    for t_index, t in enumerate(time_points):
        for logical_edge in layers[t_index]:
            for arc in directed_arcs:
                z[(logical_edge[0], logical_edge[1], arc[0], arc[1], t)] = model.addVar(
                    vtype=GRB.BINARY,
                    name=f"z[{logical_edge[0]},{logical_edge[1]},{arc[0]},{arc[1]},{t}]",
                )

    u = {}
    for t_index, t in enumerate(time_points):
        for logical_edge in layers[t_index]:
            for arc in directed_arcs:
                for spectator in arc_neighbors[arc]:
                    for q in logical_qubits:
                        u[(q, logical_edge[0], logical_edge[1], arc[0], arc[1], spectator, t)] = model.addVar(
                            vtype=GRB.BINARY,
                            name=f"u[{q},{logical_edge[0]},{logical_edge[1]},{arc[0]},{arc[1]},{spectator},{t}]",
                        )

    swap_cost = gp.quicksum(
        distances[(i, j)] * x[q, i, j, t]
        for q in logical_qubits
        for i in physical_vertices
        for j in physical_vertices
        for t in transition_points
    )
    single_cost = gp.quicksum(
        single_qubit_costs[i] * w[q, i, t]
        for i in physical_vertices
        for q in logical_qubits
        for t in time_points
    )
    two_cost = gp.quicksum(
        two_qubit_costs[(arc[0], arc[1])] * z[(logical_edge[0], logical_edge[1], arc[0], arc[1], t)]
        for t_index, t in enumerate(time_points)
        for logical_edge in layers[t_index]
        for arc in directed_arcs
    )
    crosstalk_cost = gp.quicksum(
        crosstalk_costs[(arc_i, arc_j, spectator)] * variable
        for (q, p, r, arc_i, arc_j, spectator, t), variable in u.items()
    )
    noise_cost = single_cost + two_cost + crosstalk_cost
    model.setObjective((1.0 - lambda_weight) * swap_cost + lambda_weight * noise_cost, GRB.MINIMIZE)

    if initial_mapping:
        for q in logical_qubits:
            mapped_vertex = str(initial_mapping.get(q, initial_mapping.get(str(q), ""))).strip()
            if not mapped_vertex:
                continue
            for i in physical_vertices:
                model.addConstr(w[q, i, 1] == (1 if i == mapped_vertex else 0), name=f"init_{q}_{i}")

    for t in transition_points:
        model.addConstrs(
            (
                w[q, i, t] == gp.quicksum(x[q, i, j, t] for j in physical_vertices)
                for q in logical_qubits
                for i in physical_vertices
            ),
            name=f"1d_{t}",
        )
        model.addConstrs(
            (
                w[q, i, t + 1] == gp.quicksum(x[q, j, i, t] for j in physical_vertices)
                for q in logical_qubits
                for i in physical_vertices
            ),
            name=f"1e_{t+1}",
        )

    model.addConstrs(
        (gp.quicksum(w[q, i, t] for i in physical_vertices) == 1 for q in logical_qubits for t in time_points),
        name="1f",
    )
    model.addConstrs(
        (gp.quicksum(w[q, i, t] for q in logical_qubits) <= 1 for i in physical_vertices for t in time_points),
        name="1g",
    )

    for t_index, t in enumerate(time_points):
        for logical_edge in layers[t_index]:
            model.addConstr(
                gp.quicksum(z[(logical_edge[0], logical_edge[1], arc[0], arc[1], t)] for arc in directed_arcs) == 1,
                name=f"1h_{logical_edge[0]}_{logical_edge[1]}_{t}",
            )
            for i in physical_vertices:
                outgoing_arcs = [arc for arc in directed_arcs if arc[0] == i]
                model.addConstr(
                    gp.quicksum(z[(logical_edge[0], logical_edge[1], arc[0], arc[1], t)] for arc in outgoing_arcs)
                    == w[logical_edge[0], i, t],
                    name=f"2a_{logical_edge[0]}_{logical_edge[1]}_{i}_{t}",
                )
            for j in physical_vertices:
                incoming_arcs = [arc for arc in directed_arcs if arc[1] == j]
                model.addConstr(
                    gp.quicksum(z[(logical_edge[0], logical_edge[1], arc[0], arc[1], t)] for arc in incoming_arcs)
                    == w[logical_edge[1], j, t],
                    name=f"2b_{logical_edge[0]}_{logical_edge[1]}_{j}_{t}",
                )

    for key, variable in u.items():
        q, p, r, i, j, spectator, t = key
        z_key = (p, r, i, j, t)
        model.addConstr(variable <= w[q, spectator, t], name=f"u_w_{q}_{p}_{r}_{i}_{j}_{spectator}_{t}")
        model.addConstr(variable <= z[z_key], name=f"u_z_{q}_{p}_{r}_{i}_{j}_{spectator}_{t}")
        model.addConstr(variable >= w[q, spectator, t] + z[z_key] - 1, name=f"u_lb_{q}_{p}_{r}_{i}_{j}_{spectator}_{t}")

    if time_points:
        model.addConstrs(
            (
                gp.quicksum(w[q, i, t] for q in logical_qubits) == gp.quicksum(w[q, i, 1] for q in logical_qubits)
                for i in physical_vertices
                for t in time_points[1:]
            ),
            name="1j",
        )

    checked_optimize(model, data)

    placement = {}
    for t in time_points:
        placement[t] = {}
        for q in logical_qubits:
            assigned = None
            for i in physical_vertices:
                if model.SolCount > 0 and w[q, i, t].X > 0.5:
                    assigned = i
                    break
            placement[t][q] = assigned

    return {
        "status": _status_name(model.Status),
        "model_variant": "noise_aware_token_allocation_problem",
        "objective_value": model.ObjVal if model.SolCount > 0 else None,
        "lambda_weight": lambda_weight,
        "cost_breakdown": {
            "swap_cost": swap_cost.getValue() if model.SolCount > 0 else None,
            "single_qubit_cost": single_cost.getValue() if model.SolCount > 0 else None,
            "two_qubit_cost": two_cost.getValue() if model.SolCount > 0 else None,
            "crosstalk_cost": crosstalk_cost.getValue() if model.SolCount > 0 else None,
            "noise_cost": noise_cost.getValue() if model.SolCount > 0 else None,
        },
        "solve_time_seconds": time.time() - started_at,
        "placement": placement,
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


