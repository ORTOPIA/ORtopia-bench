from constraint_validation import checked_optimize
import json
import sys
import time as time_module
from itertools import combinations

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


def solve(data):
    start = time_module.time()

    def error_result(message):
        return {
            "status": "Error",
            "objective_value": None,
            "error": message,
            "solve_time": round(time_module.time() - start, 4),
        }

    try:
        if not isinstance(data, dict):
            return error_result("Input data must be a dictionary.")

        operations_data = data.get("operations", [])
        if not isinstance(operations_data, list) or not operations_data:
            return error_result("No operations found in input data.")

        operations = {}
        resource_ids = set()

        for op in operations_data:
            if not isinstance(op, dict):
                return error_result("Each operation must be a dictionary.")

            op_id = str(op.get("operation_id"))
            if not op_id or op_id == "None":
                return error_result("Each operation must define operation_id.")

            predecessors = [str(pred) for pred in op.get("predecessors", [])]
            job_id = str(op.get("job_id", op_id))
            necessary_resources_raw = op.get("necessary_resources", [])
            processing_time_by_resource = op.get("processing_time_by_resource", {})

            if not isinstance(necessary_resources_raw, list) or not necessary_resources_raw:
                return error_result(f"Operation {op_id} has no necessary_resources.")
            if not isinstance(processing_time_by_resource, dict) or not processing_time_by_resource:
                return error_result(f"Operation {op_id} has no processing_time_by_resource map.")

            groups = []
            for index, group_raw in enumerate(necessary_resources_raw, start=1):
                if not isinstance(group_raw, dict):
                    return error_result(f"Operation {op_id} has an invalid necessary resource entry.")
                group_id = str(group_raw.get("necessary_resource_id", index))
                available = [str(resource) for resource in group_raw.get("available_resources", [])]
                if not available:
                    return error_result(f"Operation {op_id} group {group_id} has no available resources.")
                resource_ids.update(available)
                groups.append(
                    {
                        "group_id": group_id,
                        "resources": available,
                    }
                )

            operations[op_id] = {
                "job_id": job_id,
                "predecessors": predecessors,
                "groups": groups,
                "processing_time_by_resource": {str(k): float(v) for k, v in processing_time_by_resource.items()},
            }

        operation_ids = sorted(operations)
        resource_ids = sorted(resource_ids)

        for op_id, op in operations.items():
            for predecessor in op["predecessors"]:
                if predecessor not in operations:
                    return error_result(f"Operation {op_id} references unknown predecessor {predecessor}.")

        horizon = 0.0
        for op_id in operation_ids:
            durations = []
            for resource in operations[op_id]["processing_time_by_resource"].values():
                if resource < 0:
                    return error_result(f"Operation {op_id} has a negative processing time.")
                durations.append(resource)
            horizon += max(durations) if durations else 0.0
        horizon = max(horizon, 1.0)

        time_limit = 3600
        model = gp.Model("multiresource_flexible_job_shop")
        model.Params.OutputFlag = 0
        model.Params.TimeLimit = float(time_limit)
        model.Params.Threads = 2

        start_vars = {op_id: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"t_{op_id}") for op_id in operation_ids}
        duration_vars = {op_id: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_{op_id}") for op_id in operation_ids}
        makespan = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name="C_max")

        y_vars = {}
        for op_id in operation_ids:
            for group in operations[op_id]["groups"]:
                for resource in group["resources"]:
                    y_vars[(op_id, group["group_id"], resource)] = model.addVar(
                        vtype=GRB.BINARY,
                        name=f"Y_{op_id}_{group['group_id']}_{resource}",
                    )

        use_vars = {
            (op_id, resource): model.addVar(vtype=GRB.BINARY, name=f"U_{op_id}_{resource}")
            for op_id in operation_ids
            for resource in resource_ids
        }

        x_vars = {}
        for op_i, op_j in combinations(operation_ids, 2):
            common_resources = [
                resource
                for resource in resource_ids
                if any(resource in group["resources"] for group in operations[op_i]["groups"])
                and any(resource in group["resources"] for group in operations[op_j]["groups"])
            ]
            for resource in common_resources:
                x_vars[(op_i, op_j, resource)] = model.addVar(
                    vtype=GRB.BINARY,
                    name=f"X_{op_i}_{op_j}_{resource}",
                )

        model.setObjective(makespan, GRB.MINIMIZE)

        for op_id in operation_ids:
            op = operations[op_id]

            for group in op["groups"]:
                model.addConstr(
                    gp.quicksum(y_vars[(op_id, group["group_id"], resource)] for resource in group["resources"]) == 1,
                    name=f"assign_group_{op_id}_{group['group_id']}",
                )

            # Distinct actual resources across simultaneous requirements.
            for resource in resource_ids:
                relevant_groups = [group for group in op["groups"] if resource in group["resources"]]
                if relevant_groups:
                    model.addConstr(
                        gp.quicksum(y_vars[(op_id, group["group_id"], resource)] for group in relevant_groups) <= 1,
                        name=f"distinct_resource_{op_id}_{resource}",
                    )

            for resource in resource_ids:
                relevant_groups = [group for group in op["groups"] if resource in group["resources"]]
                if relevant_groups:
                    model.addConstr(
                        use_vars[(op_id, resource)]
                        == gp.quicksum(y_vars[(op_id, group["group_id"], resource)] for group in relevant_groups),
                        name=f"use_definition_{op_id}_{resource}",
                    )
                else:
                    model.addConstr(use_vars[(op_id, resource)] == 0.0, name=f"use_zero_{op_id}_{resource}")

            for group in op["groups"]:
                model.addConstr(
                    duration_vars[op_id]
                    >= gp.quicksum(
                        op["processing_time_by_resource"][resource] * y_vars[(op_id, group["group_id"], resource)]
                        for resource in group["resources"]
                    ),
                    name=f"duration_lb_{op_id}_{group['group_id']}",
                )

            for predecessor in op["predecessors"]:
                model.addConstr(
                    start_vars[op_id] >= start_vars[predecessor] + duration_vars[predecessor],
                    name=f"precedence_{predecessor}_{op_id}",
                )

            model.addConstr(makespan >= start_vars[op_id] + duration_vars[op_id], name=f"makespan_{op_id}")

        big_m = horizon
        for (op_i, op_j, resource), order_var in x_vars.items():
            model.addConstr(
                start_vars[op_j]
                >= start_vars[op_i] + duration_vars[op_i] - big_m * (3 - order_var - use_vars[(op_i, resource)] - use_vars[(op_j, resource)]),
                name=f"resource_order_forward_{op_i}_{op_j}_{resource}",
            )
            model.addConstr(
                start_vars[op_i]
                >= start_vars[op_j] + duration_vars[op_j] - big_m * (2 + order_var - use_vars[(op_i, resource)] - use_vars[(op_j, resource)]),
                name=f"resource_order_backward_{op_i}_{op_j}_{resource}",
            )

        checked_optimize(model)

        status_str = _status_name(model.Status)
        if model.SolCount == 0:
            return {
                "status": status_str,
                "objective_value": None,
                "error": f"Solver finished with status {status_str}.",
                "solve_time": round(time_module.time() - start, 4),
            }

        result_operations = []
        for op_id in operation_ids:
            assignment_detail = []
            for group in operations[op_id]["groups"]:
                chosen_resource = None
                for resource in group["resources"]:
                    if y_vars[(op_id, group["group_id"], resource)].X > 0.5:
                        chosen_resource = resource
                        break
                assignment_detail.append(
                    {
                        "necessary_resource_id": group["group_id"],
                        "resource_id": chosen_resource,
                    }
                )

            start_time = float(start_vars[op_id].X)
            duration = float(duration_vars[op_id].X)
            result_operations.append(
                {
                    "operation_id": op_id,
                    "job_id": operations[op_id]["job_id"],
                    "start_time": start_time,
                    "duration": duration,
                    "end_time": start_time + duration,
                    "assigned_resources": assignment_detail,
                }
            )

        return {
            "status": status_str,
            "objective_value": float(makespan.X),
            "solve_time": round(time_module.time() - start, 4),
            "operations": result_operations,
            "decision_values": {v.VarName:float(v.X) for v in model.getVars()},
            "full_constraint_validation": model._full_constraint_validation,
        }

    except Exception as exc:
        return error_result(str(exc))


def main():
    try:
        if len(sys.argv) > 1:
            with open(sys.argv[1], "r", encoding="utf-8") as handle:
                data = json.load(handle)
        else:
            payload = sys.stdin.read().strip()
            if not payload:
                raise ValueError("No input JSON provided.")
            data = json.loads(payload)

        result = solve(data)
        print(json.dumps(result, ensure_ascii=False, indent=2))
    except Exception as exc:
        print(
            json.dumps(
                {
                    "status": "Error",
                    "objective_value": None,
                    "error": str(exc),
                    "solve_time": 0.0,
                },
                ensure_ascii=False,
                indent=2,
            )
        )


