from solver_support import checked_optimize
import json
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB

DATA = None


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


def _require_string_list(mapping, key):
    value = mapping.get(key)
    if not isinstance(value, list) or not value:
        raise ValueError(f"'{key}' must be a non-empty list.")
    return [str(item) for item in value]


def _as_float(value, name):
    try:
        return float(value)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"'{name}' must be numeric.") from exc


def _extract_named_values(mapping, key, names):
    raw = _require_dict(mapping, key)
    values = {}
    for name in names:
        if name not in raw:
            raise ValueError(f"'{key}' is missing entry '{name}'.")
        values[name] = _as_float(raw[name], f"{key}.{name}")
    return values


def _extract_service_durations(parameters, omega_names, patient_names, station_names):
    raw = _require_dict(parameters, "delta")
    durations = {}
    for omega in omega_names:
        omega_data = raw.get(omega)
        if not isinstance(omega_data, dict):
            raise ValueError(f"'delta.{omega}' must be a dictionary.")
        durations[omega] = {}
        for patient in patient_names:
            patient_data = omega_data.get(patient)
            if not isinstance(patient_data, dict):
                raise ValueError(f"'delta.{omega}.{patient}' must be a dictionary.")
            durations[omega][patient] = {}
            for station in station_names:
                if station not in patient_data:
                    raise ValueError(f"'delta.{omega}.{patient}' is missing entry '{station}'.")
                value = _as_float(patient_data[station], f"delta.{omega}.{patient}.{station}")
                if value < 0.0:
                    raise ValueError("Service durations must be nonnegative.")
                durations[omega][patient][station] = value
    return durations


def _compute_big_m(working_hours, durations, omega_names, patient_names, station_names):
    max_working_hour = max(working_hours.values())
    scenario_upper_bound = 0.0
    for omega in omega_names:
        total_duration = 0.0
        for patient in patient_names:
            for station in station_names:
                total_duration += durations[omega][patient][station]
        scenario_upper_bound = max(scenario_upper_bound, total_duration)
    return max(max_working_hour + scenario_upper_bound, 1.0)


def solve_instance(data=None):
    start_clock = time_module.time()
    data = data or DATA or {}

    try:
        if not isinstance(data, dict):
            raise ValueError("Input data must be a dictionary.")

        sets_data = _require_dict(data, "sets")
        parameters = _require_dict(data, "parameters")

        patients = _require_string_list(sets_data, "K")
        stations = _require_string_list(sets_data, "N")
        scenarios = _require_string_list(sets_data, "Omega")

        regular_wait_cost = _extract_named_values(parameters, "C_W_k", patients)
        leisure_wait_cost = _extract_named_values(parameters, "C_L_k", patients)
        regular_idle_cost = _extract_named_values(parameters, "C_I_n", stations)
        recoverable_idle_cost = _extract_named_values(parameters, "C_R_n", stations)
        overtime_cost = _extract_named_values(parameters, "C_O_n", stations)
        working_hours = _extract_named_values(parameters, "T_n", stations)
        service_durations = _extract_service_durations(parameters, scenarios, patients, stations)

        time_limit_seconds = int(data.get("time_limit_seconds", 60))
        if time_limit_seconds <= 0:
            raise ValueError("'time_limit_seconds' must be positive.")

        big_m = _compute_big_m(working_hours, service_durations, scenarios, patients, stations)
        scenario_weight = 1.0 / float(len(scenarios))

        model = gp.Model("patient_visit_itineraries_in_tandem_systems")
        model.Params.OutputFlag = 0
        model.Params.TimeLimit = float(time_limit_seconds)

        a = {}
        for patient in patients:
            for station in stations:
                a[(patient, station)] = model.addVar(
                    lb=0.0,
                    ub=working_hours[station],
                    vtype=GRB.CONTINUOUS,
                    name=f"a_{patient}_{station}",
                )

        s = {}
        r = {}
        v = {}
        z = {}
        y = {}
        f = {}
        q = {}

        for omega in scenarios:
            for patient in patients:
                for station in stations:
                    s[(omega, patient, station)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"s_{omega}_{patient}_{station}")
                    r[(omega, patient, station)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"r_{omega}_{patient}_{station}")
                    v[(omega, patient, station)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"v_{omega}_{patient}_{station}")
                    z[(omega, patient, station)] = model.addVar(vtype=GRB.BINARY, name=f"z_{omega}_{patient}_{station}")
                    y[(omega, patient, station)] = model.addVar(vtype=GRB.BINARY, name=f"y_{omega}_{patient}_{station}")
            for station in stations:
                f[(omega, station)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"f_{omega}_{station}")
            q[omega] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"q_{omega}")

        for omega in scenarios:
            for patient_index, patient in enumerate(patients):
                for station_index, station in enumerate(stations):
                    model.addConstr(s[(omega, patient, station)] >= r[(omega, patient, station)], name=f"11_{omega}_{patient}_{station}")
                    model.addConstr(s[(omega, patient, station)] >= v[(omega, patient, station)], name=f"12_{omega}_{patient}_{station}")

                    if station_index == 0:
                        model.addConstr(r[(omega, patient, station)] == a[(patient, station)], name=f"13a_{omega}_{patient}_{station}")
                    else:
                        prev_station = stations[station_index - 1]
                        prev_duration = service_durations[omega][patient][prev_station]
                        model.addConstr(r[(omega, patient, station)] >= a[(patient, station)], name=f"13b_{omega}_{patient}_{station}")
                        model.addConstr(
                            r[(omega, patient, station)] >= s[(omega, patient, prev_station)] + prev_duration,
                            name=f"14_{omega}_{patient}_{station}",
                        )
                        model.addConstr(
                            r[(omega, patient, station)] <= a[(patient, station)] + big_m * (1.0 - z[(omega, patient, station)]),
                            name=f"15_{omega}_{patient}_{station}",
                        )
                        model.addConstr(
                            r[(omega, patient, station)] <= s[(omega, patient, prev_station)] + prev_duration + big_m * z[(omega, patient, station)],
                            name=f"16_{omega}_{patient}_{station}",
                        )

                    if patient_index == 0:
                        model.addConstr(v[(omega, patient, station)] == a[(patient, station)], name=f"17_{omega}_{patient}_{station}")
                    else:
                        prev_patient = patients[patient_index - 1]
                        prev_duration = service_durations[omega][prev_patient][station]
                        model.addConstr(v[(omega, patient, station)] >= a[(patient, station)], name=f"18_{omega}_{patient}_{station}")
                        model.addConstr(
                            v[(omega, patient, station)] >= s[(omega, prev_patient, station)] + prev_duration,
                            name=f"19_{omega}_{patient}_{station}",
                        )
                        model.addConstr(
                            v[(omega, patient, station)] <= a[(patient, station)] + big_m * (1.0 - y[(omega, patient, station)]),
                            name=f"20_{omega}_{patient}_{station}",
                        )
                        model.addConstr(
                            v[(omega, patient, station)] <= s[(omega, prev_patient, station)] + prev_duration + big_m * y[(omega, patient, station)],
                            name=f"21_{omega}_{patient}_{station}",
                        )

            last_patient = patients[-1]
            for station in stations:
                last_duration = service_durations[omega][last_patient][station]
                model.addConstr(f[(omega, station)] >= working_hours[station], name=f"22_{omega}_{station}")
                model.addConstr(
                    f[(omega, station)] >= s[(omega, last_patient, station)] + last_duration,
                    name=f"23_{omega}_{station}",
                )

            regular_wait_expr = gp.quicksum(
                regular_wait_cost[patient] * gp.quicksum(s[(omega, patient, station)] - r[(omega, patient, station)] for station in stations)
                for patient in patients
            )
            leisure_wait_expr = gp.quicksum(
                leisure_wait_cost[patient]
                * gp.quicksum(
                    r[(omega, patient, stations[station_index])]
                    - s[(omega, patient, stations[station_index - 1])]
                    - service_durations[omega][patient][stations[station_index - 1]]
                    for station_index in range(1, len(stations))
                )
                for patient in patients
            )
            regular_idle_expr = gp.quicksum(
                regular_idle_cost[station] * gp.quicksum(s[(omega, patient, station)] - v[(omega, patient, station)] for patient in patients)
                for station in stations
            )
            recoverable_idle_expr = gp.quicksum(
                recoverable_idle_cost[station]
                * gp.quicksum(
                    v[(omega, patients[patient_index], station)]
                    - s[(omega, patients[patient_index - 1], station)]
                    - service_durations[omega][patients[patient_index - 1]][station]
                    for patient_index in range(1, len(patients))
                )
                for station in stations
            )
            overtime_expr = gp.quicksum(
                overtime_cost[station] * (f[(omega, station)] - working_hours[station])
                for station in stations
            )
            model.addConstr(
                q[omega] == regular_wait_expr + leisure_wait_expr + regular_idle_expr + recoverable_idle_expr + overtime_expr,
                name=f"scenario_cost_{omega}",
            )

        for station_index, station in enumerate(stations):
            for patient_index in range(1, len(patients)):
                model.addConstr(
                    a[(patients[patient_index], station)] >= a[(patients[patient_index - 1], station)],
                    name=f"24_{patients[patient_index]}_{station}",
                )

        for patient in patients:
            for station_index in range(1, len(stations)):
                model.addConstr(
                    a[(patient, stations[station_index])] >= a[(patient, stations[station_index - 1])],
                    name=f"25_{patient}_{stations[station_index]}",
                )

        model.addConstr(a[(patients[0], stations[0])] == 0.0, name="26a_origin")
        model.setObjective(scenario_weight * gp.quicksum(q[omega] for omega in scenarios), GRB.MINIMIZE)
        checked_optimize(model, data)

        result = {
            "status": _status_name(model.Status),
            "objective_value": None if model.SolCount == 0 else float(model.ObjVal),
            "solve_time_seconds": float(time_module.time() - start_clock),
            "patients": patients,
            "stations": stations,
            "scenarios": scenarios,
        }

        if model.SolCount == 0:
            return result

        result["appointment_schedule"] = {
            patient: {station: float(a[(patient, station)].X) for station in stations}
            for patient in patients
        }
        result["scenario_costs"] = {omega: float(q[omega].X) for omega in scenarios}
        result["scenario_results"] = {}
        for omega in scenarios:
            result["scenario_results"][omega] = {
                "start_times": {
                    patient: {station: float(s[(omega, patient, station)].X) for station in stations}
                    for patient in patients
                },
                "ready_times": {
                    patient: {station: float(r[(omega, patient, station)].X) for station in stations}
                    for patient in patients
                },
                "available_times": {
                    patient: {station: float(v[(omega, patient, station)].X) for station in stations}
                    for patient in patients
                },
                "finish_times": {station: float(f[(omega, station)].X) for station in stations},
            }
        return result

    except Exception as exc:
        return {
            "status": "Error",
            "objective_value": None,
            "error": str(exc),
            "solve_time_seconds": float(time_module.time() - start_clock),
        }


def solve_and_print(data=None):
    result = solve_instance(data=data)
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return result


