import json
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


LEGACY_STAGE_FIELDS = {
    "OR_duration_slots": "OR",
    "PACU_duration_slots": "PACU",
}


def _safe_int(value_in, default=0):
    try:
        return int(value_in)
    except (TypeError, ValueError):
        return default


def _safe_float(value_in, default=0.0):
    try:
        return float(value_in)
    except (TypeError, ValueError):
        return float(default)


def _status_name(status_code):
    status_map = {
        GRB.OPTIMAL: "Optimal",
        GRB.INFEASIBLE: "Infeasible",
        GRB.UNBOUNDED: "Unbounded",
        GRB.TIME_LIMIT: "TimeLimit",
        GRB.INTERRUPTED: "Interrupted",
    }
    return status_map.get(status_code, str(status_code))


def _slot_active(start_slot, duration, slot):
    return start_slot <= slot < start_slot + duration


def _extract_stage_durations(item):
    durations = {}
    raw = item.get("duration_slots", {})
    if isinstance(raw, dict):
        for stage_name, value in raw.items():
            duration = _safe_int(value, -1)
            if duration >= 0:
                durations[str(stage_name)] = duration

    for field_name, stage_name in LEGACY_STAGE_FIELDS.items():
        if field_name in item:
            duration = _safe_int(item.get(field_name), -1)
            if duration >= 0:
                durations[stage_name] = duration
    return durations


def build_patients(data):
    patients = []

    patient_list = data.get("patients", [])
    if isinstance(patient_list, list) and patient_list:
        for idx, item in enumerate(patient_list):
            if not isinstance(item, dict):
                continue

            durations = _extract_stage_durations(item)
            if not durations or "OR" not in durations or "PACU" not in durations:
                continue

            patients.append(
                {
                    "id": str(item.get("id", f"P{idx + 1:03d}")),
                    "durations": {
                        "OR": durations["OR"],
                        "PACU": durations["PACU"],
                    },
                }
            )

    if patients:
        return patients

    groups = data.get("patient_groups", {})
    if not isinstance(groups, dict):
        return patients

    counter = 1
    for group_name, group_data in groups.items():
        if not isinstance(group_data, dict):
            continue

        count = _safe_int(group_data.get("sampled_patient_count", 0), 0)
        durations = _extract_stage_durations(group_data)
        if count <= 0 or "OR" not in durations or "PACU" not in durations:
            continue

        for replica in range(count):
            patients.append(
                {
                    "id": f"P{counter:03d}",
                    "group": str(group_name),
                    "replica": replica + 1,
                    "durations": {
                        "OR": durations["OR"],
                        "PACU": durations["PACU"],
                    },
                }
            )
            counter += 1

    return patients


def _extract_fixed_capacities(data):
    fixed = data.get("fixed_capacities", {})
    if isinstance(fixed, dict):
        r_or = _safe_int(fixed.get("OR", fixed.get("R1", fixed.get("or", 0))), 0)
        r_pacu = _safe_int(fixed.get("PACU", fixed.get("R2", fixed.get("pacu", 0))), 0)
        if r_or > 0 and r_pacu > 0:
            return {"OR": r_or, "PACU": r_pacu}

    for source in (data, data.get("facility_context", {}), data.get("capacity", {}), data.get("capacities", {})):
        if not isinstance(source, dict):
            continue
        r_or = _safe_int(source.get("R1", source.get("OR", source.get("num_or", 0))), 0)
        r_pacu = _safe_int(source.get("R2", source.get("PACU", source.get("num_pacu", 0))), 0)
        if r_or > 0 and r_pacu > 0:
            return {"OR": r_or, "PACU": r_pacu}

    raise ValueError("MILP1 requires fixed capacities for OR and PACU, e.g. fixed_capacities={\"OR\":...,\"PACU\":...}.")


def _extract_costs(data):
    cost_parameters = data.get("cost_parameters", {}) if isinstance(data.get("cost_parameters"), dict) else {}
    overtime = cost_parameters.get("overtime_cost_per_slot", {}) if isinstance(cost_parameters.get("overtime_cost_per_slot"), dict) else {}
    capacity = cost_parameters.get("amortized_capacity_cost_per_unit_per_day", {}) if isinstance(cost_parameters.get("amortized_capacity_cost_per_unit_per_day"), dict) else {}

    for field, values in [("overtime_cost_per_slot", overtime), ("amortized_capacity_cost_per_unit_per_day", capacity)]:
        for stage, alias in [("OR", "1"), ("PACU", "2")]:
            if stage not in values and alias not in values:
                raise ValueError(f"Missing model cost parameter {field}.{stage}")

    return {
        "OR": {
            "overtime": _safe_float(overtime.get("OR", overtime.get("1", 0.0)), 0.0),
            "capacity": _safe_float(capacity.get("OR", capacity.get("1", 0.0)), 0.0),
        },
        "PACU": {
            "overtime": _safe_float(overtime.get("PACU", overtime.get("2", 0.0)), 0.0),
            "capacity": _safe_float(capacity.get("PACU", capacity.get("2", 0.0)), 0.0),
        },
    }


def _extract_regular_hours(data):
    planning_horizon = data.get("planning_horizon", {}) if isinstance(data.get("planning_horizon"), dict) else {}
    facility_context = data.get("facility_context", {}) if isinstance(data.get("facility_context"), dict) else {}
    regular_windows = facility_context.get("regular_time_windows", {}) if isinstance(facility_context.get("regular_time_windows"), dict) else {}

    t_direct = _safe_int(planning_horizon.get("T", data.get("T", 0)), 0)
    if t_direct > 0:
        return t_direct

    candidates = []
    for stage in ["OR", "PACU"]:
        stage_window = regular_windows.get(stage, {}) if isinstance(regular_windows.get(stage), dict) else {}
        end_slot = _safe_int(stage_window.get("end_slot", 0), 0)
        if end_slot > 0:
            candidates.append(end_slot)
    if candidates:
        return min(candidates)

    raise ValueError("Missing regular-hours parameter T")


def _extract_horizon_k(data, patients, capacities):
    planning_horizon = data.get("planning_horizon", {}) if isinstance(data.get("planning_horizon"), dict) else {}
    k_direct = _safe_int(planning_horizon.get("K", data.get("K", 0)), 0)
    if k_direct > 0:
        return k_direct

    raise ValueError("Missing planning-horizon parameter K; do not invent a horizon")


def _build_stage_rooms(stage_name, room_count, facility_context):
    resource_sets = facility_context.get("resource_sets", {}) if isinstance(facility_context.get("resource_sets"), dict) else {}
    provided = resource_sets.get(stage_name, []) if isinstance(resource_sets.get(stage_name), list) else []
    rooms = [str(item) for item in provided[:room_count]]
    while len(rooms) < room_count:
        rooms.append(f"{stage_name}_{len(rooms) + 1}")
    return rooms


def solve_milp1_fixed_capacity(data, time_limit_seconds=3600):
    if data.get('sparse_milp1'):
        import runpy
        from pathlib import Path
        return runpy.run_path(str(Path(__file__).with_name('surgery_model.py')))['solve_surgery'](data)

    start_time = time_module.time()
    if not isinstance(data, dict):
        raise ValueError("Input data must be a dictionary.")

    patients = build_patients(data)
    if len({q["id"] for q in patients}) != len(patients):
        raise ValueError("Patient IDs must be unique")
    if isinstance(data.get("patients"), list) and len(patients) != len(data["patients"]):
        raise ValueError("Missing patient processing durations; no patient may be silently omitted")
    if not patients:
        return {
            "status": "InvalidInput",
            "message": "No valid patients with OR and PACU durations were found.",
            "model_variant": "milp1_fixed_capacity",
            "paper_alignment": "Original MILP1 with fixed OR and PACU capacities.",
            "fixed_capacities": None,
            "solve_time_seconds": round(time_module.time() - start_time, 6),
            "schedule": [],
            "cost_breakdown": {
                "capacity_cost": None,
                "overtime_cost": None,
                "total_cost": None,
            },
        }

    capacities = _extract_fixed_capacities(data)
    costs = _extract_costs(data)
    regular_hours = _extract_regular_hours(data)
    facility_context = data.get("facility_context", {}) if isinstance(data.get("facility_context"), dict) else {}
    k = _extract_horizon_k(data, patients, capacities)

    stages = ["OR", "PACU"]
    stage_rooms = {
        "OR": _build_stage_rooms("OR", capacities["OR"], facility_context),
        "PACU": _build_stage_rooms("PACU", capacities["PACU"], facility_context),
    }

    model = gp.Model("milp1_fixed_capacity")
    model.Params.Threads = 2
    model.Params.OutputFlag = 0
    model.Params.TimeLimit = 3600

    patient_ids = [patient["id"] for patient in patients]
    patient_by_id = {patient["id"]: patient for patient in patients}

    x = {}
    y = {}
    z = {}
    finish = {}
    room_finish = {}
    overtime = {}
    omega = {}

    for patient in patients:
        pid = patient["id"]
        for stage in stages:
            duration = patient["durations"][stage]
            for room in stage_rooms[stage]:
                for start in range(0, k - duration + 1):
                    x[(pid, stage, room, start)] = model.addVar(vtype=GRB.BINARY, name=f"x_{pid}_{stage}_{room}_{start}")
                for slot in range(k):
                    y[(pid, stage, room, slot)] = model.addVar(vtype=GRB.BINARY, name=f"y_{pid}_{stage}_{room}_{slot}")
            finish[(pid, stage)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"f_{pid}_{stage}")

    for stage in stages:
        for slot in range(k):
            z[(stage, slot)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"z_{stage}_{slot}")
        for room in stage_rooms[stage]:
            room_finish[(stage, room)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"g_{stage}_{room}")
            overtime[(stage, room)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"h_{stage}_{room}")
            for slot in range(k):
                omega[(stage, room, slot)] = model.addVar(vtype=GRB.BINARY, name=f"omega_{stage}_{room}_{slot}")

    for pid in patient_ids:
        patient = patient_by_id[pid]
        for stage in stages:
            duration = patient["durations"][stage]
            model.addConstr(
                gp.quicksum(
                    x[(pid, stage, room, start)]
                    for room in stage_rooms[stage]
                    for start in range(0, k - duration + 1)
                ) == 1,
                name=f"assign_{pid}_{stage}",
            )

    for stage in stages:
        for room in stage_rooms[stage]:
            for slot in range(1, k + 1):
                overlapping = []
                for pid in patient_ids:
                    duration = patient_by_id[pid]["durations"][stage]
                    start_min = max(0, slot - duration)
                    start_max = min(slot, k - duration + 1)
                    for start in range(start_min, start_max):
                        overlapping.append(x[(pid, stage, room, start)])
                model.addConstr(gp.quicksum(overlapping) <= 1, name=f"no_overlap_{stage}_{room}_{slot}")

    for pid in patient_ids:
        patient = patient_by_id[pid]
        for stage in stages:
            duration = patient["durations"][stage]
            for room in stage_rooms[stage]:
                for start in range(0, k - duration + 1):
                    covered_slots = range(start, min(k, start + duration))
                    model.addConstr(
                        gp.quicksum(y[(pid, stage, room, slot)] for slot in covered_slots) >= duration * x[(pid, stage, room, start)],
                        name=f"cover_{pid}_{stage}_{room}_{start}",
                    )
                for slot in range(k):
                    covering_starts = [
                        start for start in range(0, k - duration + 1) if _slot_active(start, duration, slot)
                    ]
                    model.addConstr(
                        y[(pid, stage, room, slot)] == gp.quicksum(x[(pid, stage, room, start)] for start in covering_starts),
                        name=f"occ_{pid}_{stage}_{room}_{slot}",
                    )

    for stage in stages:
        for slot in range(k):
            model.addConstr(
                gp.quicksum(y[(pid, stage, room, slot)] for pid in patient_ids for room in stage_rooms[stage]) == z[(stage, slot)],
                name=f"z_def_{stage}_{slot}",
            )
            model.addConstr(z[(stage, slot)] <= capacities[stage], name=f"capacity_{stage}_{slot}")
        model.addConstr(
            gp.quicksum(z[(stage, slot)] for slot in range(k)) == sum(patient["durations"][stage] for patient in patients),
            name=f"total_occupancy_{stage}",
        )

    for pid in patient_ids:
        patient = patient_by_id[pid]
        for stage in stages:
            duration = patient["durations"][stage]
            model.addConstr(
                gp.quicksum(
                    (start + duration) * x[(pid, stage, room, start)]
                    for room in stage_rooms[stage]
                    for start in range(0, k - duration + 1)
                ) == finish[(pid, stage)],
                name=f"finish_lb_{pid}_{stage}",
            )

        pacu_duration = patient["durations"]["PACU"]
        model.addConstr(
            gp.quicksum(
                start * x[(pid, "PACU", room, start)]
                for room in stage_rooms["PACU"]
                for start in range(0, k - pacu_duration + 1)
            ) >= finish[(pid, "OR")],
            name=f"transfer_lb_{pid}",
        )
        model.addConstr(
            finish[(pid, "PACU")] <= finish[(pid, "OR")] + pacu_duration,
            name=f"no_wait_{pid}",
        )

    for stage in stages:
        for room in stage_rooms[stage]:
            for slot in range(k):
                model.addConstr(
                    slot + 1 - room_finish[(stage, room)] <= k * omega[(stage, room, slot)],
                    name=f"room_finish_if_{stage}_{room}_{slot}",
                )
                model.addConstr(
                    gp.quicksum(y[(pid, stage, room, slot)] for pid in patient_ids) <= k * (1 - omega[(stage, room, slot)]),
                    name=f"room_finish_only_if_used_{stage}_{room}_{slot}",
                )
            model.addConstr(
                room_finish[(stage, room)] - regular_hours <= overtime[(stage, room)],
                name=f"overtime_def_{stage}_{room}",
            )

    objective = gp.quicksum(
        costs[stage]["overtime"] * overtime[(stage, room)] for stage in stages for room in stage_rooms[stage]
    ) + sum(costs[stage]["capacity"] * capacities[stage] for stage in stages)
    model.setObjective(objective, GRB.MINIMIZE)
    checked_optimize(model)

    status_text = _status_name(model.Status)
    capacity_cost_value = sum(costs[stage]["capacity"] * capacities[stage] for stage in stages)

    if model.SolCount == 0:
        return {
            "status": status_text,
            "model_variant": "milp1_fixed_capacity",
            "paper_alignment": "Original MILP1 with fixed OR and PACU capacities.",
            "fixed_capacities": capacities,
            "solve_time_seconds": round(time_module.time() - start_time, 6),
            "schedule": [],
            "cost_breakdown": {
                "capacity_cost": float(capacity_cost_value),
                "overtime_cost": None,
                "total_cost": None,
            },
        }

    schedule = []
    for patient in patients:
        pid = patient["id"]
        patient_schedule = {"patient_id": pid, "stages": []}
        for stage in stages:
            chosen_room = None
            chosen_start = None
            duration = patient["durations"][stage]
            for room in stage_rooms[stage]:
                for start in range(0, k - duration + 1):
                    if x[(pid, stage, room, start)].X > 0.5:
                        chosen_room = room
                        chosen_start = start
                        break
                if chosen_room is not None:
                    break

            stage_record = {
                "stage": stage,
                "duration_slots": duration,
                "room": chosen_room,
                "start_slot": chosen_start,
                "end_slot": None if chosen_start is None else chosen_start + duration,
                "completion_time": round(float(finish[(pid, stage)].X), 6),
            }
            patient_schedule["stages"].append(stage_record)

            if stage == "OR":
                patient_schedule["OR_duration_slots"] = duration
                patient_schedule["OR_room"] = chosen_room
                patient_schedule["OR_start_slot"] = chosen_start
                patient_schedule["OR_end_slot"] = None if chosen_start is None else chosen_start + duration
            if stage == "PACU":
                patient_schedule["PACU_duration_slots"] = duration
                patient_schedule["PACU_room"] = chosen_room
                patient_schedule["PACU_start_slot"] = chosen_start
                patient_schedule["PACU_end_slot"] = None if chosen_start is None else chosen_start + duration

        schedule.append(patient_schedule)

    overtime_cost_value = sum(
        costs[stage]["overtime"] * float(overtime[(stage, room)].X)
        for stage in stages
        for room in stage_rooms[stage]
    )

    room_summary = {
        stage: {
            "capacity": capacities[stage],
            "rooms": stage_rooms[stage],
            "room_finish_times": {
                room: round(float(room_finish[(stage, room)].X), 6) for room in stage_rooms[stage]
            },
            "room_overtime": {
                room: round(float(overtime[(stage, room)].X), 6) for room in stage_rooms[stage]
            },
        }
        for stage in stages
    }

    occupancy = {
        stage: {str(slot): round(float(z[(stage, slot)].X), 6) for slot in range(k)}
        for stage in stages
    }

    return {
        "status": status_text,
        "model_variant": "milp1_fixed_capacity",
        "paper_alignment": "Original MILP1 with fixed OR and PACU capacities.",
        "objective_value": float(model.ObjVal),
        "validation": model._full_constraint_validation,
        "decision_values": {variable.VarName: variable.X for variable in model.getVars()},
        "fixed_capacities": capacities,
        "solve_time_seconds": round(time_module.time() - start_time, 6),
        "regular_hours_T": regular_hours,
        "planning_horizon_K": k,
        "schedule": schedule,
        "room_summary": room_summary,
        "occupancy_by_stage_and_slot": occupancy,
        "cost_breakdown": {
            "capacity_cost": float(capacity_cost_value),
            "overtime_cost": float(overtime_cost_value),
            "total_cost": float(model.ObjVal),
        },
    }


def solve_from_json_file(json_path, time_limit_seconds=3600):
    if not os.path.exists(json_path):
        raise FileNotFoundError(f"JSON file not found: {json_path}")

    with open(json_path, "r", encoding="utf-8") as file_obj:
        data = json.load(file_obj)

    return solve_milp1_fixed_capacity(data, time_limit_seconds=time_limit_seconds)


if __name__ == "__main__":
    input_path = sys.argv[1] if len(sys.argv) > 1 else "input.json"
    if os.path.exists(input_path):
        result = solve_from_json_file(input_path, time_limit_seconds=3600)
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(
            json.dumps(
                {
                    "status": "InvalidInput",
                    "message": f"input file not found: {input_path}",
                },
                ensure_ascii=False,
                indent=2,
            )
        )
