import json
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def _to_int_list(values):
    result = []
    for item in values or []:
        try:
            result.append(int(item))
        except (TypeError, ValueError):
            continue
    return result


def _to_int_dict(data_dict):
    result = {}
    for key, val in (data_dict or {}).items():
        try:
            result[int(key)] = int(val)
        except (TypeError, ValueError):
            continue
    return result


def _nested_number(data_dict, key, default=0.0):
    try:
        value_raw = (data_dict or {}).get(key, default)
        if value_raw is None:
            return float(default)
        return float(value_raw)
    except (TypeError, ValueError):
        return float(default)


def _map_to_float(data_dict, default=0.0):
    result = {}
    for key, val in (data_dict or {}).items():
        try:
            result[int(key)] = float(val)
        except (TypeError, ValueError):
            try:
                result[int(key)] = float(default)
            except (TypeError, ValueError):
                continue
    return result


def _status_name(status_code):
    status_map = {
        GRB.OPTIMAL: "Optimal",
        GRB.INFEASIBLE: "Infeasible",
        GRB.UNBOUNDED: "Unbounded",
        GRB.TIME_LIMIT: "TimeLimit",
        GRB.INTERRUPTED: "Interrupted",
    }
    return status_map.get(status_code, str(status_code))


def _var_value(var_obj, default=0.0):
    try:
        value = var_obj.X
    except AttributeError:
        value = None
    if value is None:
        return float(default)
    return float(value)


def _node_stage(node, node_to_time, stage_of_node):
    if node in node_to_time:
        return int(node_to_time[node])
    return int(stage_of_node.get(node, 1))


def _extract_optional_set(mapping, key_candidates):
    for key in key_candidates:
        value = mapping.get(key)
        if isinstance(value, dict):
            return value
    return {}


def _extract_ancestor_sets(data, nodes, parent_of_node, node_stage):
    """Historical name; the returned H sets are descendants including self (source p9)."""
    thermal = data.get("thermal_unit", {})
    lengths = [int(thermal.get("minimum_up_time_L", thermal.get("minimum_up_time", 1))),
               int(thermal.get("minimum_down_time_ell", thermal.get("minimum_down_time", 1)))]
    if min(lengths) < 1:
        raise ValueError("Minimum up/down lengths must be positive numbers of periods")
    def descendant(node, candidate):
        seen = set()
        while candidate is not None:
            if candidate == node:
                return True
            if candidate in seen:
                raise ValueError("Scenario tree contains a cycle")
            seen.add(candidate)
            candidate = parent_of_node.get(candidate)
        return False
    sets = [{node: [k for k in nodes if descendant(node, k)
                    and 0 <= node_stage[k] - node_stage[node] < length]
             for node in nodes} for length in lengths]
    tree = data.get("scenario_tree", {})
    for key, expected in zip(["H_L", "H_ell"], sets):
        if key in tree:
            supplied = tree[key]
            for node in nodes:
                actual = set(map(int, supplied.get(str(node), supplied.get(node, []))))
                if actual != set(expected[node]):
                    raise ValueError(key + " must equal the forward descendant set")
    return tuple(sets)


def _build_generation_cost_expressions(model, nodes, x, thermal, period_length):
    production_cost = thermal.get("production_cost", {}) or {}
    if isinstance(production_cost, dict) and production_cost:
        cost_type = str(production_cost.get("type", "")).strip().lower()
        if cost_type == "linear":
            slope = _nested_number(production_cost, "slope", production_cost.get("c1", 0.0))
            intercept = _nested_number(production_cost, "intercept", production_cost.get("c0", 0.0))
            return {node: period_length * (slope * x[node] + intercept) for node in nodes}

        if cost_type == "quadratic":
            c2 = _nested_number(production_cost, "c2", 0.0)
            c1 = _nested_number(production_cost, "c1", 0.0)
            c0 = _nested_number(production_cost, "c0", 0.0)
            return {node: period_length * (c2 * x[node] * x[node] + c1 * x[node] + c0) for node in nodes}

        if cost_type == "piecewise_linear":
            breakpoints = production_cost.get("breakpoints_MW", [])
            values = production_cost.get("values_per_hour", [])
            if not isinstance(breakpoints, list) or not isinstance(values, list) or len(breakpoints) != len(values) or len(breakpoints) < 2:
                raise ValueError("Piecewise-linear production_cost requires matching breakpoints_MW and values_per_hour lists.")
            x_points = [_nested_number({"value": point}, "value", 0.0) for point in breakpoints]
            y_points = [period_length * _nested_number({"value": point}, "value", 0.0) for point in values]
            cost_vars = {node: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"thermal_cost_{node}") for node in nodes}
            for node in nodes:
                model.addGenConstrPWL(x[node], cost_vars[node], x_points, y_points, name=f"production_cost_{node}")
            return cost_vars

        raise ValueError(f"Unsupported production_cost type '{cost_type}'.")

    if "fuel_cost_dollar_per_MWh" in thermal:
        slope = _nested_number(thermal, "fuel_cost_dollar_per_MWh", 0.0)
        return {node: period_length * slope * x[node] for node in nodes}

    raise ValueError("A thermal production cost specification for f(x_i) is required.")


def _load_input():
    if len(sys.argv) > 1:
        with open(sys.argv[1], "r", encoding="utf-8") as handle:
            return json.load(handle)

    env_path = os.environ.get("SOLVER_INPUT_JSON", "").strip()
    if env_path:
        with open(env_path, "r", encoding="utf-8") as handle:
            return json.load(handle)

    payload = sys.stdin.read().strip()
    if not payload:
        raise ValueError("No input JSON provided.")
    return json.loads(payload)


def solve(data, time_limit=3600):
    if data.get("sparse_binary_market_tree"):
        from power_storage_tree import solve_power_tree
        return solve_power_tree(data,time_limit)
    start = time_module.time()

    try:
        data = data or {}

        model_scope = data.get("model_scope", {}) or {}
        time_periods = _to_int_list(data.get("time_periods", []))
        if not time_periods:
            horizon = int(model_scope.get("horizon_periods", 0) or 0)
            time_periods = list(range(1, horizon + 1))
        time_periods = sorted(time_periods)
        if not time_periods:
            raise ValueError("No time periods were provided.")

        scenario_tree = data.get("scenario_tree", {}) or {}
        nodes = _to_int_list(scenario_tree.get("nodes", []))
        if not nodes:
            raise ValueError("No scenario tree nodes were provided.")

        root_node = int(scenario_tree.get("root_node", nodes[0]))
        stage_of_node = _to_int_dict(scenario_tree.get("stage_of_node", {}))
        parent_of_node = {}
        for key, val in (scenario_tree.get("parent_of_node", {}) or {}).items():
            try:
                parent_of_node[int(key)] = None if val is None else int(val)
            except (TypeError, ValueError):
                continue
        for node in nodes:
            parent_of_node.setdefault(node, None if node == root_node else parent_of_node.get(node))

        leaf_nodes = _to_int_list(scenario_tree.get("leaf_nodes", []))
        if not leaf_nodes:
            children_of_node = {n: [] for n in nodes}
            for child, parent in parent_of_node.items():
                if parent is not None:
                    children_of_node.setdefault(parent, []).append(child)
            leaf_nodes = [n for n in nodes if not children_of_node.get(n)]

        node_probability = _map_to_float(scenario_tree.get("node_probability", {}), default=0.0)
        node_probability.setdefault(root_node, 1.0)
        for node in nodes:
            node_probability.setdefault(node, 0.0 if node != root_node else 1.0)

        node_to_time = _to_int_dict(data.get("node_to_time_period", {}))
        for node in nodes:
            node_to_time.setdefault(node, int(stage_of_node.get(node, 1)))
        node_stage = {node: _node_stage(node, node_to_time, stage_of_node) for node in nodes}

        market_prices = data.get("market_prices", {}) or {}
        q_day = _map_to_float(market_prices.get("day_ahead_price_dollar_per_MWh", {}), default=0.0)
        q_rt = _map_to_float(market_prices.get("real_time_price_dollar_per_MWh", {}), default=0.0)

        thermal = data.get("thermal_unit", {}) or {}
        if thermal.get("production_cost", {}).get("type") != "piecewise_linear":
            raise ValueError("The retained model requires piecewise_linear production_cost ordinates (constraint 1j).")
        p_min = _nested_number(thermal, "generation_lower_bound_MW", 0.0)
        p_max = _nested_number(thermal, "generation_upper_bound_MW", 0.0)
        ramp_limit = _nested_number(thermal, "ramp_up_limit_MW_per_h", p_max)
        startup_shutdown_ramp = _nested_number(
            thermal,
            "startup_ramp_limit_MW_per_h",
            _nested_number(thermal, "shutdown_ramp_limit_MW_per_h", p_max),
        )
        startup_cost = _nested_number(thermal, "startup_cost_dollar", 0.0)
        shutdown_cost = _nested_number(thermal, "shutdown_cost_dollar", 0.0)
        initial_commitment = int(_nested_number(thermal, "initial_commitment_status", 0))
        initial_generation = _nested_number(thermal, "initial_generation_MW", 0.0)

        storage = data.get("storage", {}) or {}
        charge_max = max(_nested_number(storage, "charge_power_max_MW", 0.0), 0.0)
        discharge_max = max(_nested_number(storage, "discharge_power_max_MW", 0.0), 0.0)
        energy_min = _nested_number(storage, "energy_min_MWh", 0.0)
        energy_max = _nested_number(storage, "energy_max_MWh", 0.0)
        initial_energy = 0.0
        terminal_energy_min = None
        if "terminal_energy_min_MWh" in storage and storage.get("terminal_energy_min_MWh") is not None:
            terminal_energy_min = _nested_number(storage, "terminal_energy_min_MWh", energy_min)
        eta_c = max(_nested_number(storage, "charge_efficiency", 1.0), 1e-9)
        eta_d = max(_nested_number(storage, "discharge_efficiency", 1.0), 1e-9)
        charge_cost = _nested_number(storage, "charge_cost_dollar_per_MWh", 0.0)
        discharge_cost = _nested_number(storage, "discharge_cost_dollar_per_MWh", 0.0)

        renewable_output = {}
        for candidate_key in [
            "renewable_output_MW",
            "wind_power_MW",
            "W_i",
            "renewable_generation_by_node",
        ]:
            candidate = _map_to_float(data.get(candidate_key, {}), default=0.0)
            if candidate:
                renewable_output = candidate
                break

        period_length = max(_nested_number(model_scope, "period_length_hour", 1.0), 1e-9)
        time_limit = float(time_limit)
        if period_length <= 0 or time_limit <= 0: raise ValueError("Positive period length and time limit required")

        if p_max < p_min:
            raise ValueError("Thermal unit upper bound is smaller than lower bound.")
        if energy_max < energy_min:
            raise ValueError("Storage energy upper bound is smaller than lower bound.")

        h_up, h_down = _extract_ancestor_sets(data, nodes, parent_of_node, node_stage)

        model = gp.Model("integrated_stochastic_self_scheduling")
        model.Params.Threads = 2
        model.Params.OutputFlag = 0
        model.Params.TimeLimit = 3600
        model.Params.FeasibilityTol = 1e-8
        model.Params.IntFeasTol = 1e-9

        d = {t: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"d_{t}") for t in time_periods}
        y = {n: model.addVar(vtype=GRB.BINARY, name=f"y_{n}") for n in nodes}
        u = {n: model.addVar(vtype=GRB.BINARY, name=f"u_{n}") for n in nodes}
        x = {n: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_{n}") for n in nodes}
        r = {n: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"r_{n}") for n in nodes}
        s = {
            n: model.addVar(lb=energy_min, ub=energy_max, vtype=GRB.CONTINUOUS, name=f"s_{n}")
            for n in nodes
        }
        h_c = {
            n: model.addVar(lb=0.0, ub=charge_max, vtype=GRB.CONTINUOUS, name=f"h_c_{n}")
            for n in nodes
        }
        h_d = {
            n: model.addVar(lb=0.0, ub=discharge_max, vtype=GRB.CONTINUOUS, name=f"h_d_{n}")
            for n in nodes
        }
        thermal_cost = _build_generation_cost_expressions(model, nodes, x, thermal, period_length)

        objective_terms = []
        for t in time_periods:
            objective_terms.append(float(q_day.get(t, 0.0)) * d[t] * period_length)
        for n in nodes:
            parent = parent_of_node.get(n)
            prev_commitment = initial_commitment if parent is None else y[parent]
            objective_terms.append(node_probability[n] * q_rt.get(n, 0.0) * r[n] * period_length)
            objective_terms.append(-node_probability[n] * startup_cost * u[n])
            objective_terms.append(-node_probability[n] * shutdown_cost * (prev_commitment - y[n] + u[n]))
            objective_terms.append(-node_probability[n] * thermal_cost[n])
            objective_terms.append(-node_probability[n] * charge_cost * h_c[n] * period_length)
            objective_terms.append(-node_probability[n] * discharge_cost * h_d[n] * period_length)
        model.setObjective(gp.quicksum(objective_terms), GRB.MAXIMIZE)

        for n in nodes:
            parent = parent_of_node.get(n)
            prev_commitment = initial_commitment if parent is None else y[parent]
            prev_generation = initial_generation if parent is None else x[parent]
            prev_storage = initial_energy if parent is None else s[parent]
            t = node_stage[n]

            model.addConstr(x[n] >= p_min * y[n], name=f"generation_lower_{n}")
            model.addConstr(x[n] <= p_max * y[n], name=f"generation_upper_{n}")
            model.addConstr(
                x[n] - prev_generation <= period_length * (ramp_limit * prev_commitment + startup_shutdown_ramp * (1 - prev_commitment)),
                name=f"ramp_up_{n}",
            )
            model.addConstr(
                prev_generation - x[n] <= period_length * (ramp_limit * y[n] + startup_shutdown_ramp * (1 - y[n])),
                name=f"ramp_down_{n}",
            )
            model.addConstr(
                s[n] == prev_storage + eta_c * h_c[n] * period_length - h_d[n] * period_length / eta_d,
                name=f"storage_balance_{n}",
            )
            model.addConstr(
                d[t] + r[n] == x[n] + renewable_output.get(n, 0.0) - h_c[n] + h_d[n],
                name=f"power_balance_{n}",
            )

            for k in h_up.get(n, []):
                model.addConstr(y[n] - prev_commitment <= y[k], name=f"minimum_up_{n}_{k}")
            for k in h_down.get(n, []):
                model.addConstr(prev_commitment - y[n] <= 1 - y[k], name=f"minimum_down_{n}_{k}")
            model.addConstr(y[n] - prev_commitment <= u[n], name=f"startup_logic_{n}")
            model.addConstr(u[n] <= y[n], name=f"startup_upper_commitment_{n}")
            model.addConstr(u[n] <= 1 - prev_commitment, name=f"startup_upper_parent_{n}")

        if terminal_energy_min is not None:
            for n in leaf_nodes:
                model.addConstr(s[n] >= terminal_energy_min, name=f"terminal_energy_{n}")

        checked_optimize(model)

        status_str = _status_name(model.Status)
        objective_value = None if model.SolCount == 0 else float(model.ObjVal)
        if model.SolCount == 0:
            return {"status":status_str,"objective_value":None,"solver_status_code":int(model.Status),"message":"No feasible incumbent; decision values are not available."}

        result = {
            "status": status_str,
            "objective_value": objective_value,
            "solve_time_seconds": round(time_module.time() - start, 6),
            "solver_status_code": int(model.Status),
            "day_ahead_schedule_MW": {str(t): _var_value(d[t], 0.0) for t in time_periods},
            "real_time_adjustment_MW": {str(n): _var_value(r[n], 0.0) for n in nodes},
            "thermal_generation_MW": {str(n): _var_value(x[n], 0.0) for n in nodes},
            "storage_charge_MW": {str(n): _var_value(h_c[n], 0.0) for n in nodes},
            "storage_discharge_MW": {str(n): _var_value(h_d[n], 0.0) for n in nodes},
            "storage_energy_MWh": {str(n): _var_value(s[n], 0.0) for n in nodes},
            "commitment_status": {str(n): int(round(_var_value(y[n], 0.0))) for n in nodes},
            "startup_indicator": {str(n): int(round(_var_value(u[n], 0.0))) for n in nodes},
            "terminal_energy_requirement": {
                "enabled": terminal_energy_min is not None,
                "minimum_MWh": None if terminal_energy_min is None else float(terminal_energy_min),
            },
        }

        if status_str not in {"Optimal", "TimeLimit"}:
            result["error"] = f"Solver finished with status: {status_str}"
        result["validation"] = model._full_constraint_validation
        result["decision_values"] = {variable.VarName: variable.X for variable in model.getVars()}
        result["actual_time_limit"] = model.Params.TimeLimit
        return result

    except Exception as exc:
        return {
            "status": "Error",
            "objective_value": None,
            "error": str(exc),
            "solve_time_seconds": round(time_module.time() - start, 6),
        }


if __name__ == "__main__":
    payload = _load_input()
    result=solve(payload)
    result.pop("_model",None)
    print(json.dumps(result, ensure_ascii=False, indent=2))
