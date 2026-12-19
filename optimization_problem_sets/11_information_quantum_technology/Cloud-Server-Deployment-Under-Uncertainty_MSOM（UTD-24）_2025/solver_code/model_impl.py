from solver_support import checked_optimize
import json
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB


def _status_name(status_code):
    status_map = {
        GRB.OPTIMAL: "Optimal",
        GRB.INFEASIBLE: "Infeasible",
        GRB.UNBOUNDED: "Unbounded",
        GRB.TIME_LIMIT: "TimeLimit",
        GRB.INTERRUPTED: "Interrupted",
    }
    return status_map.get(status_code, str(status_code))


def _require_dict(mapping, key):
    value = mapping.get(key)
    if not isinstance(value, dict):
        raise ValueError(f"'{key}' must be a dictionary.")
    return value


def _require_string_list(mapping, key, allow_empty=False):
    value = mapping.get(key)
    if not isinstance(value, list):
        raise ValueError(f"'{key}' must be a list.")
    if not allow_empty and not value:
        raise ValueError(f"'{key}' must be non-empty.")
    return [str(item) for item in value]


def _as_float(value, name):
    try:
        return float(value)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"'{name}' must be numeric.") from exc


def _as_nonnegative_float(value, name):
    result = _as_float(value, name)
    if result < 0.0:
        raise ValueError(f"'{name}' must be nonnegative.")
    return result


def _extract_named_values(mapping, key, names):
    raw = _require_dict(mapping, key)
    values = {}
    for name in names:
        if name not in raw:
            raise ValueError(f"'{key}' is missing entry '{name}'.")
        values[name] = _as_nonnegative_float(raw[name], f"{key}.{name}")
    return values


def _extract_demand_compatibility(mapping, key, demand_names, allowed_names):
    raw = _require_dict(mapping, key)
    allowed = set(allowed_names)
    result = {}
    for demand in demand_names:
        values = raw.get(demand)
        if not isinstance(values, list) or not values:
            raise ValueError(f"'{key}.{demand}' must be a non-empty list.")
        normalized = [str(item) for item in values]
        invalid = [item for item in normalized if item not in allowed]
        if invalid:
            raise ValueError(f"'{key}.{demand}' contains unknown entries: {invalid}.")
        result[demand] = normalized
    return result


def _extract_cost_by_demand_time(mapping, key, demand_names, time_names):
    raw = _require_dict(mapping, key)
    result = {}
    for demand in demand_names:
        demand_costs = raw.get(demand)
        if not isinstance(demand_costs, dict):
            raise ValueError(f"'{key}.{demand}' must be a dictionary.")
        result[demand] = {}
        for time_name in time_names:
            if time_name not in demand_costs:
                raise ValueError(f"'{key}.{demand}' is missing entry '{time_name}'.")
            result[demand][time_name] = _as_float(demand_costs[time_name], f"{key}.{demand}.{time_name}")
    return result


def _extract_cost_by_demand_supplier(mapping, key, demand_names, supplier_names):
    raw = _require_dict(mapping, key)
    result = {}
    for demand in demand_names:
        supplier_costs = raw.get(demand)
        if not isinstance(supplier_costs, dict):
            raise ValueError(f"'{key}.{demand}' must be a dictionary.")
        result[demand] = {}
        for supplier in supplier_names:
            if supplier in supplier_costs:
                result[demand][supplier] = _as_float(supplier_costs[supplier], f"{key}.{demand}.{supplier}")
    return result


def _extract_throughput_pairs(data, throughput_sets, all_times):
    raw = data.get("throughput_constraints")
    if not isinstance(raw, list) or not raw:
        raise ValueError("'throughput_constraints' must be a non-empty list.")

    valid_throughput_sets = set(throughput_sets)
    valid_times = set(all_times)
    pairs = []
    for index, item in enumerate(raw):
        if not isinstance(item, dict):
            raise ValueError(f"'throughput_constraints[{index}]' must be a dictionary.")
        p_name = str(item.get("p"))
        t_name = str(item.get("t"))
        if p_name not in valid_throughput_sets:
            raise ValueError(f"Unknown throughput set '{p_name}' in 'throughput_constraints'.")
        if t_name not in valid_times:
            raise ValueError(f"Unknown time '{t_name}' in 'throughput_constraints'.")
        pairs.append((p_name, t_name))
    return pairs


def _extract_delta_1(parameters, throughput_pairs):
    raw = _require_dict(parameters, "delta_1_p_t")
    result = {}
    for p_name, t_name in throughput_pairs:
        p_data = raw.get(p_name)
        if not isinstance(p_data, dict):
            raise ValueError(f"'delta_1_p_t.{p_name}' must be a dictionary.")
        if t_name not in p_data:
            raise ValueError(f"'delta_1_p_t.{p_name}' is missing entry '{t_name}'.")
        result[(p_name, t_name)] = _as_nonnegative_float(p_data[t_name], f"delta_1_p_t.{p_name}.{t_name}")
    return result


def _extract_scenario_data(data, omega_names, location_names, supplier_names, t2_names):
    raw = _require_dict(data, "scenarios")
    scenario_data = {}
    for omega in omega_names:
        scenario = raw.get(omega)
        if not isinstance(scenario, dict):
            raise ValueError(f"'scenarios.{omega}' must be a dictionary.")
        demand_names = _require_string_list(scenario, "D2")
        l_of_d = _extract_demand_compatibility(scenario, "L_of_d", demand_names, location_names)
        s_of_d = _extract_demand_compatibility(scenario, "S_of_d", demand_names, supplier_names)
        c_d_t = _extract_cost_by_demand_time(scenario, "c_d_t", demand_names, t2_names)
        u_d = _extract_named_values(scenario, "u_d", demand_names)
        h_d_s = _extract_cost_by_demand_supplier(scenario, "h_d_s", demand_names, supplier_names)
        for demand in demand_names:
            for supplier in s_of_d[demand]:
                if supplier not in h_d_s[demand]:
                    raise ValueError(f"'h_d_s.{demand}' is missing entry '{supplier}'.")
        scenario_data[omega] = {
            "D2": demand_names,
            "L_of_d": l_of_d,
            "S_of_d": s_of_d,
            "c_d_t": c_d_t,
            "u_d": u_d,
            "h_d_s": h_d_s,
        }
    return scenario_data


def _build_risk_term(model, q_vars, risk_measure):
    scenario_names = list(q_vars.keys())
    scenario_count = len(scenario_names)
    if scenario_count == 0:
        raise ValueError("At least one scenario is required.")

    risk_type = str(risk_measure.get("type", "expectation")).lower()
    average_cost = (1.0 / float(scenario_count)) * gp.quicksum(q_vars[omega] for omega in scenario_names)

    if risk_type == "expectation":
        return average_cost, {"type": "expectation"}

    if risk_type == "cvar":
        alpha = _as_float(risk_measure.get("alpha", 0.5), "risk_measure.alpha")
        if not 0.0 <= alpha < 1.0:
            raise ValueError("'risk_measure.alpha' must satisfy 0 <= alpha < 1.")
        eta = model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name="cvar_eta")
        excess = {}
        for omega in scenario_names:
            excess[omega] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"cvar_excess_{omega}")
            model.addConstr(excess[omega] >= q_vars[omega] - eta, name=f"cvar_excess_lb_{omega}")
        cvar_term = eta + (1.0 / ((1.0 - alpha) * float(scenario_count))) * gp.quicksum(excess[omega] for omega in scenario_names)
        return cvar_term, {"type": "cvar", "alpha": alpha}

    if risk_type == "meandev":
        coefficient = _as_float(risk_measure.get("c", 0.5), "risk_measure.c")
        if not 0.0 <= coefficient <= 0.5:
            raise ValueError("'risk_measure.c' must satisfy 0 <= c <= 0.5.")
        mean_value = model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name="meandev_mean")
        model.addConstr(mean_value == average_cost, name="meandev_mean_definition")
        abs_dev = {}
        for omega in scenario_names:
            abs_dev[omega] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"meandev_abs_{omega}")
            model.addConstr(abs_dev[omega] >= q_vars[omega] - mean_value, name=f"meandev_pos_{omega}")
            model.addConstr(abs_dev[omega] >= mean_value - q_vars[omega], name=f"meandev_neg_{omega}")
        mean_deviation = mean_value + (coefficient / float(scenario_count)) * gp.quicksum(abs_dev[omega] for omega in scenario_names)
        return mean_deviation, {"type": "meandev", "c": coefficient}

    raise ValueError("Unsupported risk measure type. Use 'expectation', 'cvar', or 'meandev'.")


def solve_instance(data):
    start_time = time_module.time()

    try:
        if not isinstance(data, dict):
            raise ValueError("Input data must be a dictionary.")

        sets_data = _require_dict(data, "sets")
        mappings = _require_dict(data, "mappings")
        parameters = _require_dict(data, "parameters")

        d1_names = _require_string_list(sets_data, "D1", allow_empty=True)
        location_names = _require_string_list(sets_data, "L")
        supplier_names = _require_string_list(sets_data, "S")
        time_names = _require_string_list(sets_data, "T")
        t1_names = _require_string_list(sets_data, "T1", allow_empty=True)
        t2_names = _require_string_list(sets_data, "T2", allow_empty=True)
        throughput_set_names = _require_string_list(sets_data, "P")
        omega_names = _require_string_list(sets_data, "Omega")

        location_membership = _extract_demand_compatibility(mappings, "locations_in_p", throughput_set_names, location_names)
        l_of_d1 = _extract_demand_compatibility(mappings, "L_of_d", d1_names, location_names)
        s_of_d1 = _extract_demand_compatibility(mappings, "S_of_d", d1_names, supplier_names)

        throughput_pairs = _extract_throughput_pairs(data, throughput_set_names, time_names)
        throughput_pairs_t1 = [(p_name, t_name) for p_name, t_name in throughput_pairs if t_name in set(t1_names)]
        throughput_pairs_t2 = [(p_name, t_name) for p_name, t_name in throughput_pairs if t_name in set(t2_names)]

        c_d_t_1 = _extract_cost_by_demand_time(parameters, "c_d_t", d1_names, time_names)
        u_d_1 = _extract_named_values(parameters, "u_d", d1_names)
        h_d_s_1 = _extract_cost_by_demand_supplier(parameters, "h_d_s", d1_names, supplier_names)
        for demand in d1_names:
            for supplier in s_of_d1[demand]:
                if supplier not in h_d_s_1[demand]:
                    raise ValueError(f"'h_d_s.{demand}' is missing entry '{supplier}'.")

        b_l = _extract_named_values(parameters, "b_l", location_names)
        capacity_l = _extract_named_values(parameters, "capacity_l", location_names)
        rho_1_l = _extract_named_values(parameters, "rho_1_l", location_names)
        sigma_1_s = _extract_named_values(parameters, "sigma_1_s", supplier_names)
        delta_1 = _extract_delta_1(parameters, throughput_pairs)

        scenario_data = _extract_scenario_data(data, omega_names, location_names, supplier_names, t2_names)

        risk_measure = data.get("risk_measure", {})
        if risk_measure is None:
            risk_measure = {}
        if not isinstance(risk_measure, dict):
            raise ValueError("'risk_measure' must be a dictionary when provided.")

        time_limit_seconds = int(data.get("time_limit_seconds", 60))
        if time_limit_seconds <= 0:
            raise ValueError("'time_limit_seconds' must be positive.")

        model = gp.Model("cloud_server_deployment_under_demand_uncertainty")
        model.Params.OutputFlag = 0
        model.Params.TimeLimit = float(time_limit_seconds)

        z1 = {}
        w1 = {}
        x = {}
        rho2 = {}
        sigma2 = {}
        delta2 = {}
        q = {}

        for demand in d1_names:
            for location in l_of_d1[demand]:
                for time_name in time_names:
                    z1[(demand, location, time_name)] = model.addVar(vtype=GRB.BINARY, name=f"z1_{demand}_{location}_{time_name}")
            for supplier in s_of_d1[demand]:
                w1[(demand, supplier)] = model.addVar(vtype=GRB.BINARY, name=f"w1_{demand}_{supplier}")

        for location in location_names:
            x[location] = model.addVar(lb=0.0, vtype=GRB.INTEGER, name=f"x_{location}")
            rho2[location] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"rho2_{location}")

        for supplier in supplier_names:
            sigma2[supplier] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"sigma2_{supplier}")

        for p_name, t_name in throughput_pairs_t2:
            delta2[(p_name, t_name)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"delta2_{p_name}_{t_name}")

        z2 = {}
        w2 = {}
        for omega in omega_names:
            q[omega] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"q_{omega}")
            for demand in scenario_data[omega]["D2"]:
                for location in scenario_data[omega]["L_of_d"][demand]:
                    for time_name in t2_names:
                        z2[(omega, demand, location, time_name)] = model.addVar(vtype=GRB.BINARY, name=f"z2_{omega}_{demand}_{location}_{time_name}")
                for supplier in scenario_data[omega]["S_of_d"][demand]:
                    w2[(omega, demand, supplier)] = model.addVar(vtype=GRB.BINARY, name=f"w2_{omega}_{demand}_{supplier}")

        first_stage_cost = gp.quicksum(
            c_d_t_1[demand][time_name] * z1[(demand, location, time_name)]
            for (demand, location, time_name) in z1
        )
        first_stage_cost += gp.quicksum(
            u_d_1[demand]
            * (1.0 - gp.quicksum(z1[(demand, location, time_name)] for location in l_of_d1[demand] for time_name in time_names))
            for demand in d1_names
        )
        first_stage_cost += gp.quicksum(
            h_d_s_1[demand][supplier] * w1[(demand, supplier)]
            for (demand, supplier) in w1
        )
        first_stage_cost += gp.quicksum(b_l[location] * x[location] for location in location_names)

        for demand in d1_names:
            model.addConstr(
                gp.quicksum(z1[(demand, location, time_name)] for location in l_of_d1[demand] for time_name in time_names) <= 1.0,
                name=f"2_{demand}",
            )
            model.addConstr(
                gp.quicksum(z1[(demand, location, time_name)] for location in l_of_d1[demand] for time_name in time_names)
                == gp.quicksum(w1[(demand, supplier)] for supplier in s_of_d1[demand]),
                name=f"3_{demand}",
            )

        for p_name, t_name in throughput_pairs_t1:
            model.addConstr(
                gp.quicksum(
                    z1[(demand, location, t_name)]
                    for demand in d1_names
                    for location in l_of_d1[demand]
                    if location in location_membership[p_name]
                ) <= delta_1[(p_name, t_name)],
                name=f"4_{p_name}_{t_name}",
            )

        for p_name, t_name in throughput_pairs_t2:
            model.addConstr(
                delta2[(p_name, t_name)]
                == delta_1[(p_name, t_name)]
                - gp.quicksum(
                    z1[(demand, location, t_name)]
                    for demand in d1_names
                    for location in l_of_d1[demand]
                    if location in location_membership[p_name]
                ),
                name=f"5_{p_name}_{t_name}",
            )

        t1_set = set(t1_names)
        for location in location_names:
            model.addConstr(
                gp.quicksum(
                    z1[(demand, location, time_name)]
                    for demand in d1_names
                    if location in l_of_d1[demand]
                    for time_name in time_names
                    if time_name in t1_set
                ) <= rho_1_l[location],
                name=f"6_{location}",
            )
            model.addConstr(
                rho2[location]
                == rho_1_l[location]
                + x[location]
                - gp.quicksum(
                    z1[(demand, location, time_name)]
                    for demand in d1_names
                    if location in l_of_d1[demand]
                    for time_name in time_names
                ),
                name=f"7_{location}",
            )
            model.addConstr(rho_1_l[location] + x[location] <= capacity_l[location], name=f"8_{location}")

        for supplier in supplier_names:
            model.addConstr(
                sigma2[supplier]
                == sigma_1_s[supplier]
                - gp.quicksum(w1[(demand, supplier)] for demand in d1_names if (demand, supplier) in w1),
                name=f"9_{supplier}",
            )

        for omega in omega_names:
            omega_demands = scenario_data[omega]["D2"]
            omega_locations = scenario_data[omega]["L_of_d"]
            omega_suppliers = scenario_data[omega]["S_of_d"]
            omega_costs = scenario_data[omega]["c_d_t"]
            omega_penalties = scenario_data[omega]["u_d"]
            omega_shipping = scenario_data[omega]["h_d_s"]

            for demand in omega_demands:
                model.addConstr(
                    gp.quicksum(
                        z2[(omega, demand, location, time_name)]
                        for location in omega_locations[demand]
                        for time_name in t2_names
                    ) <= 1.0,
                    name=f"13_{omega}_{demand}",
                )
                model.addConstr(
                    gp.quicksum(
                        z2[(omega, demand, location, time_name)]
                        for location in omega_locations[demand]
                        for time_name in t2_names
                    ) == gp.quicksum(w2[(omega, demand, supplier)] for supplier in omega_suppliers[demand]),
                    name=f"14_{omega}_{demand}",
                )

            for p_name, t_name in throughput_pairs_t2:
                model.addConstr(
                    gp.quicksum(
                        z2[(omega, demand, location, t_name)]
                        for demand in omega_demands
                        for location in omega_locations[demand]
                        if location in location_membership[p_name]
                    ) <= delta2[(p_name, t_name)],
                    name=f"15_{omega}_{p_name}_{t_name}",
                )

            for location in location_names:
                model.addConstr(
                    gp.quicksum(
                        z2[(omega, demand, location, time_name)]
                        for demand in omega_demands
                        if location in omega_locations[demand]
                        for time_name in t2_names
                    ) <= rho2[location],
                    name=f"16_{omega}_{location}",
                )

            for supplier in supplier_names:
                model.addConstr(
                    gp.quicksum(
                        w2[(omega, demand, supplier)]
                        for demand in omega_demands
                        if supplier in omega_suppliers[demand]
                    ) <= sigma2[supplier],
                    name=f"17_{omega}_{supplier}",
                )

            second_stage_cost = gp.quicksum(
                omega_costs[demand][time_name] * z2[(omega, demand, location, time_name)]
                for demand in omega_demands
                for location in omega_locations[demand]
                for time_name in t2_names
            )
            second_stage_cost += gp.quicksum(
                omega_penalties[demand]
                * (
                    1.0
                    - gp.quicksum(
                        z2[(omega, demand, location, time_name)]
                        for location in omega_locations[demand]
                        for time_name in t2_names
                    )
                )
                for demand in omega_demands
            )
            second_stage_cost += gp.quicksum(
                omega_shipping[demand][supplier] * w2[(omega, demand, supplier)]
                for demand in omega_demands
                for supplier in omega_suppliers[demand]
            )
            model.addConstr(q[omega] == second_stage_cost, name=f"12_{omega}")

        risk_term, risk_description = _build_risk_term(model, q, risk_measure)
        model.setObjective(first_stage_cost + risk_term, GRB.MINIMIZE)
        checked_optimize(model, data)

        result = {
            "status": _status_name(model.Status),
            "objective": None if model.SolCount == 0 else float(model.ObjVal),
            "elapsed_seconds": round(time_module.time() - start_time, 6),
            "solve_time_seconds": round(time_module.time() - start_time, 6),
            "risk_measure": risk_description,
            "scenarios": omega_names,
        }

        if model.SolCount == 0:
            return result

        result["first_stage"] = {
            "row_building": {location: float(x[location].X) for location in location_names},
            "stage1_assignments": {
                f"{demand}|{location}|{time_name}": float(z1[(demand, location, time_name)].X)
                for (demand, location, time_name) in z1
                if z1[(demand, location, time_name)].X > 0.5
            },
            "stage1_suppliers": {
                f"{demand}|{supplier}": float(w1[(demand, supplier)].X)
                for (demand, supplier) in w1
                if w1[(demand, supplier)].X > 0.5
            },
            "rho_2": {location: float(rho2[location].X) for location in location_names},
            "sigma_2": {supplier: float(sigma2[supplier].X) for supplier in supplier_names},
            "delta_2": {f"{p_name}|{t_name}": float(delta2[(p_name, t_name)].X) for (p_name, t_name) in throughput_pairs_t2},
        }
        result["second_stage"] = {}
        result["scenario_costs"] = {omega: float(q[omega].X) for omega in omega_names}
        for omega in omega_names:
            omega_demands = scenario_data[omega]["D2"]
            omega_locations = scenario_data[omega]["L_of_d"]
            omega_suppliers = scenario_data[omega]["S_of_d"]
            result["second_stage"][omega] = {
                "assignments": {
                    f"{demand}|{location}|{time_name}": float(z2[(omega, demand, location, time_name)].X)
                    for demand in omega_demands
                    for location in omega_locations[demand]
                    for time_name in t2_names
                    if z2[(omega, demand, location, time_name)].X > 0.5
                },
                "suppliers": {
                    f"{demand}|{supplier}": float(w2[(omega, demand, supplier)].X)
                    for demand in omega_demands
                    for supplier in omega_suppliers[demand]
                    if w2[(omega, demand, supplier)].X > 0.5
                },
            }
        return result

    except Exception as exc:
        return {
            "status": "Error",
            "message": str(exc),
            "elapsed_seconds": round(time_module.time() - start_time, 6),
            "solve_time_seconds": round(time_module.time() - start_time, 6),
        }


def solve_instance_from_json(json_text):
    try:
        data = json.loads(json_text)
    except Exception as exc:
        return {
            "status": "Error",
            "message": f"invalid JSON: {exc}",
            "elapsed_seconds": 0.0,
            "solve_time_seconds": 0.0,
        }
    return solve_instance(data)


def solve_instance_from_file(file_path):
    start_time = time_module.time()
    try:
        with open(file_path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
    except Exception as exc:
        return {
            "status": "Error",
            "message": f"failed to load file: {exc}",
            "elapsed_seconds": round(time_module.time() - start_time, 6),
            "solve_time_seconds": round(time_module.time() - start_time, 6),
        }
    return solve_instance(data)


