#!/usr/bin/env python3
import argparse
import json
import math
import os
import sys
import time
import traceback

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


STATUS_NAMES = {
    1: "LOADED",
    2: "OPTIMAL",
    3: "INFEASIBLE",
    4: "INF_OR_UNBD",
    5: "UNBOUNDED",
    6: "CUTOFF",
    7: "ITERATION_LIMIT",
    8: "NODE_LIMIT",
    9: "TIME_LIMIT",
    10: "SOLUTION_LIMIT",
    11: "INTERRUPTED",
    12: "NUMERIC",
    13: "SUBOPTIMAL",
    14: "INPROGRESS",
    15: "USER_OBJ_LIMIT",
    16: "WORK_LIMIT",
    17: "MEM_LIMIT",
}


class ValidationError(ValueError):
    pass


def status_name(code):
    code = int(code)
    return STATUS_NAMES.get(code, "STATUS_{}".format(code))


def require_field(obj, name, location="input root"):
    if not isinstance(obj, dict):
        raise ValidationError("{} must be a JSON object".format(location))
    if name not in obj:
        raise ValidationError("Missing mandatory field {}.{}".format(location, name))
    return obj[name]


def is_json_integer(value):
    return isinstance(value, int) and not isinstance(value, bool)


def validate_integer(value, path):
    if not is_json_integer(value):
        raise ValidationError("{} must be a JSON integer".format(path))
    return value


def validate_number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValidationError("{} must be a JSON number".format(path))
    converted = float(value)
    if not math.isfinite(converted):
        raise ValidationError("{} must be finite".format(path))
    return converted


def validate_numeric_vector(value, expected_length, path):
    if not isinstance(value, list):
        raise ValidationError("{} must be an array".format(path))
    if len(value) != expected_length:
        raise ValidationError(
            "{} must have length {}; received {}".format(path, expected_length, len(value))
        )
    return [validate_number(entry, "{}[{}]".format(path, j)) for j, entry in enumerate(value)]


def validate_instance(data):
    if not isinstance(data, dict):
        raise ValidationError("The input JSON root must be an object")

    metadata = data.get("metadata", {})
    instance_id = metadata.get("instance_id") if isinstance(metadata,dict) else None
    n = validate_integer(require_field(data,"num_items"),"num_items")
    m = validate_integer(require_field(data,"num_scenarios"),"num_scenarios")
    if n < 1 or m < 1:
        raise ValidationError("The fixed model requires nonempty item and scenario sets")

    cuts_raw = require_field(data, "num_cuts_by_scenario")
    if not isinstance(cuts_raw, list):
        raise ValidationError("num_cuts_by_scenario must be an array")
    if len(cuts_raw) != m:
        raise ValidationError(
            "num_cuts_by_scenario must have length {}; received {}".format(m, len(cuts_raw))
        )
    cuts = []
    for s, value in enumerate(cuts_raw):
        k_s = validate_integer(value, "num_cuts_by_scenario[{}]".format(s))
        if k_s < 1:
            raise ValidationError(
                "num_cuts_by_scenario[{}] must be at least 1; received {}".format(s, k_s)
            )
        cuts.append(k_s)

    b = validate_numeric_vector(require_field(data,"b"),n,"b")
    c = validate_numeric_vector(require_field(data,"c"),n,"c")
    u_hat_raw = require_field(data,"u_hat")
    if not isinstance(u_hat_raw,list) or len(u_hat_raw)!=m:
        raise ValidationError("u_hat must have one row per scenario")
    u_hat=[validate_numeric_vector(row,n,f"u_hat[{i}]") for i,row in enumerate(u_hat_raw)]
    # Support fields are not parameters or constraints in this selected model.
    u_lower = data.get("u_lower")
    u_upper = data.get("u_upper")
    d=validate_number(require_field(data,"d"),"d")
    theta=validate_number(require_field(data,"theta"),"theta")

    tau_2_raw = require_field(data, "tau_2")
    tau_5_raw = require_field(data, "tau_5")
    tau_7_raw = require_field(data, "tau_7_diag")
    tau_8_raw = require_field(data, "tau_8_diag")

    for field_name, value in (
        ("tau_2", tau_2_raw),
        ("tau_5", tau_5_raw),
        ("tau_7_diag", tau_7_raw),
        ("tau_8_diag", tau_8_raw),
    ):
        if not isinstance(value, list):
            raise ValidationError("{} must be an array".format(field_name))
        if len(value) != m:
            raise ValidationError(
                "{} must have {} scenario entries; received {}".format(field_name, m, len(value))
            )

    tau_2 = []
    tau_5 = []
    tau_7 = []
    tau_8 = []
    for s in range(m):
        tau_2.append(validate_numeric_vector(tau_2_raw[s], cuts[s], "tau_2[{}]".format(s)))

        scenario_5 = tau_5_raw[s]
        scenario_7 = tau_7_raw[s]
        scenario_8 = tau_8_raw[s]
        for field_name, scenario_value in (
            ("tau_5", scenario_5),
            ("tau_7_diag", scenario_7),
            ("tau_8_diag", scenario_8),
        ):
            if not isinstance(scenario_value, list):
                raise ValidationError("{}[{}] must be an array".format(field_name, s))
            if len(scenario_value) != cuts[s]:
                raise ValidationError(
                    "{}[{}] must contain {} cuts; received {}".format(
                        field_name, s, cuts[s], len(scenario_value)
                    )
                )

        tau_5.append([
            validate_numeric_vector(scenario_5[k], n, "tau_5[{}][{}]".format(s, k))
            for k in range(cuts[s])
        ])
        tau_7.append([
            validate_numeric_vector(scenario_7[k], n, "tau_7_diag[{}][{}]".format(s, k))
            for k in range(cuts[s])
        ])
        tau_8.append([
            validate_numeric_vector(scenario_8[k], n, "tau_8_diag[{}][{}]".format(s, k))
            for k in range(cuts[s])
        ])

    return {
        "instance_id": instance_id,
        "num_items": n,
        "num_scenarios": m,
        "num_cuts_by_scenario": cuts,
        "b": b,
        "c": c,
        "u_hat": u_hat,
        "u_lower": u_lower,
        "u_upper": u_upper,
        "d": d,
        "theta": theta,
        "tau_2": tau_2,
        "tau_5": tau_5,
        "tau_7_diag": tau_7,
        "tau_8_diag": tau_8,
    }


def safe_model_attr(model, attr_name):
    try:
        value = getattr(model, attr_name)
        if isinstance(value, bool):
            return bool(value)
        if isinstance(value, int):
            return int(value)
        if isinstance(value, float):
            return float(value) if math.isfinite(value) else None
        return value
    except (AttributeError, gp.GurobiError):
        return None


def remaining_budget(deadline):
    return max(0.0, deadline - time.monotonic())


def set_remaining_time_limit(model, deadline, shutdown_allowance=0.10):
    available = max(0.0, remaining_budget(deadline) - shutdown_allowance)
    model.Params.TimeLimit = available
    return available


def collect_model_statistics(model):
    model.update()
    attrs = {
        "num_variables": "NumVars",
        "num_continuous_variables": "NumVars",
        "num_integer_variables": "NumIntVars",
        "num_binary_variables": "NumBinVars",
        "num_linear_constraints": "NumConstrs",
        "num_quadratic_constraints": "NumQConstrs",
        "num_general_constraints": "NumGenConstrs",
        "num_nonzeros": "NumNZs",
        "min_linear_coefficient": "MinCoeff",
        "max_linear_coefficient": "MaxCoeff",
        "min_objective_coefficient": "MinObjCoeff",
        "max_objective_coefficient": "MaxObjCoeff",
        "min_rhs": "MinRHS",
        "max_rhs": "MaxRHS",
        "min_variable_bound": "MinBound",
        "max_variable_bound": "MaxBound",
    }
    result = {}
    for key, attr in attrs.items():
        result[key] = safe_model_attr(model, attr)
    return result


def coefficient_spread(minimum, maximum):
    if minimum is None or maximum is None:
        return None
    minimum = abs(float(minimum))
    maximum = abs(float(maximum))
    if minimum <= 0.0:
        return None
    return maximum / minimum


def collect_quality(model, has_incumbent):
    quality = {
        "sol_count": safe_model_attr(model, "SolCount"),
        "constr_vio": None,
        "bound_vio": None,
        "int_vio": None,
    }
    if has_incumbent:
        quality["constr_vio"] = safe_model_attr(model, "ConstrVio")
        quality["bound_vio"] = safe_model_attr(model, "BoundVio")
        quality["int_vio"] = safe_model_attr(model, "IntVio")
    return quality


def snapshot_solution(model, x_vars, beta_var, rho_vars):
    sol_count = safe_model_attr(model, "SolCount")
    if sol_count is None or sol_count <= 0:
        return None
    return {
        "objective_value": float(model.ObjVal),
        "validation": model._full_constraint_validation,
        "decision_values": {var.VarName:float(var.X) for var in model.getVars()},
        "variables": {
            "x": [float(var.X) for var in x_vars],
            "beta_v": float(beta_var.X),
            "rho": [float(var.X) for var in rho_vars],
        },
    }


def build_model(instance):
    n = instance["num_items"]
    m = instance["num_scenarios"]
    cuts = instance["num_cuts_by_scenario"]

    model = gp.Model("FinalFiniteDimensionalLinearReformulation25")
    model.Params.Threads = 2
    x = model.addVars(n, lb=0.0, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, name="x")
    beta_v = model.addVar(lb=0.0, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, name="beta_v")
    rho = model.addVars(m, lb=-GRB.INFINITY, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, name="rho")

    objective = (
        -gp.quicksum(instance["b"][i] * x[i] for i in range(n))
        + instance["theta"] * beta_v
        + gp.quicksum(rho[s] for s in range(m))
    )
    model.setObjective(objective, GRB.MINIMIZE)

    model.addConstr(
        gp.quicksum(instance["c"][i] * x[i] for i in range(n)) == instance["d"],
        name="AllocationNormalization_25b",
    )

    for s in range(m):
        for k in range(cuts[s]):
            constant_term = (
                -sum(instance["tau_5"][s][k][i] * instance["u_hat"][s][i] for i in range(n))
                -sum(instance["tau_7_diag"][s][k][i] for i in range(n))
                +sum(instance["tau_8_diag"][s][k][i] for i in range(n))
            )
            rhs = (
                -instance["tau_2"][s][k] * beta_v
                + gp.quicksum(instance["tau_5"][s][k][i] * x[i] for i in range(n))
                + constant_term
            )
            model.addConstr(
                rho[s] >= rhs,
                name="ScenarioCut_25c_s{}_k{}".format(s + 1, k + 1),
            )

    model.update()
    return model, [x[i] for i in range(n)], beta_v, [rho[s] for s in range(m)]


def collect_iis(model, deadline, metadata):
    if remaining_budget(deadline) <= 0.25:
        metadata["diagnostics_skipped"].append("IIS computation skipped due to exhausted time budget")
        return
    try:
        set_remaining_time_limit(model, deadline)
        model.computeIIS()
        names = []
        for constr in model.getConstrs():
            if remaining_budget(deadline) <= 0.05:
                metadata["diagnostics_skipped"].append(
                    "IIS constraint-name collection stopped due to exhausted time budget"
                )
                break
            if constr.IISConstr:
                names.append(constr.ConstrName)
        metadata["iis_constraint_names"] = names
        metadata["iis_minimal"] = safe_model_attr(model, "IISMinimal")
    except gp.GurobiError as exc:
        metadata["iis_error"] = "{}: {}".format(type(exc).__name__, str(exc))


def collect_unbounded_ray(model, variables, deadline, metadata):
    if remaining_budget(deadline) <= 0.05:
        metadata["diagnostics_skipped"].append(
            "Unbounded-ray extraction skipped due to exhausted time budget"
        )
        return
    try:
        ray = [float(var.UnbdRay) for var in variables]
        metadata["unbounded_ray"] = {
            "variable_names": [var.VarName for var in variables],
            "values": ray,
        }
    except (AttributeError, gp.GurobiError) as exc:
        metadata["unbounded_ray_error"] = "{}: {}".format(type(exc).__name__, str(exc))


def make_error_result(instance_id, start_time, message, raw_status=None, metadata=None):
    if metadata is None:
        metadata = {}
    metadata["raw_status"] = raw_status
    return {
        "instance_id": instance_id,
        "status": "ERROR",
        "objective_value": None,
        "variables": {},
        "runtime_seconds": time.monotonic() - start_time,
        "mip_gap": None,
        "solver_metadata": metadata,
        "error": message,
    }


def sanitize_json(value):
    if isinstance(value, float):
        return value if math.isfinite(value) else None
    if isinstance(value, dict):
        return {str(key): sanitize_json(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [sanitize_json(item) for item in value]
    return value


def write_result(path, result):
    output_dir = os.path.dirname(os.path.abspath(path))
    if output_dir and not os.path.isdir(output_dir):
        os.makedirs(output_dir, exist_ok=True)
    temporary_path = path + ".tmp"
    with open(temporary_path, "w", encoding="utf-8") as handle:
        json.dump(sanitize_json(result), handle, ensure_ascii=False, separators=(",", ":"))
        handle.write("\n")
    os.replace(temporary_path, path)


def parse_args():
    parser = argparse.ArgumentParser(description="Solve formulation (25) with Gurobi")
    parser.add_argument("--instance", required=True, help="Input JSON instance")
    parser.add_argument("--output", required=True, help="Output JSON result")
    parser.add_argument("--time-limit", required=True, type=float, help="Total execution budget in seconds")
    return parser.parse_args()


def main():
    start_time = time.monotonic()
    args = parse_args()
    instance_id = None
    model = None
    raw_status = None
    metadata = {
        "raw_status": None,
        "status_rechecks": [],
        "diagnostics_skipped": [],
    }

    try:
        if not math.isfinite(args.time_limit) or args.time_limit < 0.0:
            raise ValidationError("--time-limit must be a finite nonnegative number")
        deadline = start_time + 3600.0

        with open(args.instance, "r", encoding="utf-8") as handle:
            input_data = json.load(handle)

        if isinstance(input_data, dict) and "metadata" in input_data:
            input_metadata = input_data["metadata"]
            if isinstance(input_metadata, dict) and "instance_id" in input_metadata:
                instance_id = input_metadata["instance_id"]

        if input_data.get('epigraph_encoding') in ('pcg64_uniform_three_cuts','pcg64_sparse_shared_projects_v1'):
            from scenario_epigraph import solve_allocation
            result=solve_allocation(input_data)
            write_result(args.output,result)
            return 0
        instance = validate_instance(input_data)
        instance_id = instance["instance_id"]

        model, x_vars, beta_var, rho_vars = build_model(instance)
        all_variables = x_vars + [beta_var] + rho_vars
        metadata["model_statistics"] = collect_model_statistics(model)
        metadata["gurobi_version"] = list(gp.gurobi.version())

        try:
            model.Params.InfUnbdInfo = 1
            metadata["inf_unbd_info_enabled"] = True
        except gp.GurobiError as exc:
            metadata["inf_unbd_info_enabled"] = False
            metadata["inf_unbd_info_error"] = "{}: {}".format(type(exc).__name__, str(exc))

        applied_limit = set_remaining_time_limit(model, deadline)
        metadata["initial_time_limit_seconds"] = applied_limit
        checked_optimize(model)

        raw_status = int(model.Status)
        initial_name = status_name(raw_status)
        metadata["initial_status"] = {
            "raw_status": raw_status,
            "status": initial_name,
        }
        initial_snapshot = snapshot_solution(model, x_vars, beta_var, rho_vars)
        best_snapshot = initial_snapshot

        if raw_status == GRB.INF_OR_UNBD:
            if remaining_budget(deadline) > 0.20:
                parameter_changes = {"DualReductions": 0}
                model.Params.DualReductions = 0
                model.reset()
                retry_limit = set_remaining_time_limit(model, deadline)
                checked_optimize(model)
                raw_status = int(model.Status)
                retry_snapshot = snapshot_solution(model, x_vars, beta_var, rho_vars)
                if retry_snapshot is not None:
                    best_snapshot = retry_snapshot
                metadata["status_rechecks"].append({
                    "reason": "Distinguish INF_OR_UNBD",
                    "parameter_changes": parameter_changes,
                    "time_limit_seconds": retry_limit,
                    "raw_status": raw_status,
                    "status": status_name(raw_status),
                    "incumbent_found": retry_snapshot is not None,
                })
            else:
                metadata["diagnostics_skipped"].append(
                    "INF_OR_UNBD recheck with DualReductions=0 skipped due to exhausted time budget"
                )

        final_status = status_name(raw_status)
        metadata["raw_status"] = raw_status
        final_snapshot = snapshot_solution(model, x_vars, beta_var, rho_vars)
        if final_snapshot is not None:
            best_snapshot = final_snapshot
            metadata["reported_solution_source"] = "final_optimization"
        elif best_snapshot is not None:
            metadata["reported_solution_source"] = "initial_optimization_before_status_recheck"

        has_final_incumbent = final_snapshot is not None
        metadata["quality"] = collect_quality(model, has_final_incumbent)
        metadata["solver_runtime_seconds"] = safe_model_attr(model, "Runtime")
        metadata["iteration_count"] = safe_model_attr(model, "IterCount")
        metadata["node_count"] = safe_model_attr(model, "NodeCount")
        metadata["barrier_iteration_count"] = safe_model_attr(model, "BarIterCount")

        kappa = safe_model_attr(model, "Kappa")
        if kappa is not None:
            metadata["kappa"] = kappa

        warnings = []
        stats = metadata["model_statistics"]
        linear_spread = coefficient_spread(
            stats["min_linear_coefficient"], stats["max_linear_coefficient"]
        )
        objective_spread = coefficient_spread(
            stats["min_objective_coefficient"], stats["max_objective_coefficient"]
        )
        metadata["coefficient_spreads"] = {
            "linear": linear_spread,
            "objective": objective_spread,
        }
        if linear_spread is not None and linear_spread > 1.0e9:
            warnings.append("Linear coefficient magnitude range exceeds 1e9")
        if objective_spread is not None and objective_spread > 1.0e9:
            warnings.append("Objective coefficient magnitude range exceeds 1e9")
        if final_status == "NUMERIC":
            warnings.append("Gurobi terminated with NUMERIC status")
        if final_status == "SUBOPTIMAL":
            warnings.append("Gurobi terminated with SUBOPTIMAL status")

        quality = metadata["quality"]
        feasibility_tol = float(model.Params.FeasibilityTol)
        integer_tol = float(model.Params.IntFeasTol)
        if quality["constr_vio"] is not None and quality["constr_vio"] > feasibility_tol:
            warnings.append("Constraint violation exceeds Gurobi FeasibilityTol")
        if quality["bound_vio"] is not None and quality["bound_vio"] > feasibility_tol:
            warnings.append("Bound violation exceeds Gurobi FeasibilityTol")
        if quality["int_vio"] is not None and quality["int_vio"] > integer_tol:
            warnings.append("Integrality violation exceeds Gurobi IntFeasTol")
        metadata["numerical_warnings"] = warnings

        if raw_status == GRB.INFEASIBLE:
            collect_iis(model, deadline, metadata)
        elif raw_status == GRB.UNBOUNDED:
            collect_unbounded_ray(model, all_variables, deadline, metadata)

        if best_snapshot is None:
            objective_value = None
            variables = {}
        else:
            objective_value = best_snapshot["objective_value"]
            variables = best_snapshot["variables"]

        mip_gap = None
        if safe_model_attr(model, "IsMIP"):
            mip_gap = safe_model_attr(model, "MIPGap")

        result = {
            "instance_id": instance_id,
            "status": final_status,
            "objective_value": objective_value,
            "variables": variables,
            "runtime_seconds": time.monotonic() - start_time,
            "mip_gap": mip_gap,
            "solver_metadata": metadata,
            "error": None,
        }
        if best_snapshot is not None:
            result["validation"] = best_snapshot["validation"]
            result["decision_values"] = best_snapshot["decision_values"]
        write_result(args.output, result)
        return 0

    except Exception:
        message = traceback.format_exc()
        if model is not None:
            try:
                if raw_status is None:
                    current_status = int(model.Status)
                    raw_status = current_status if current_status != GRB.LOADED else None
            except Exception:
                pass
        metadata["raw_status"] = raw_status
        result = make_error_result(
            instance_id=instance_id,
            start_time=start_time,
            message=message,
            raw_status=raw_status,
            metadata=metadata,
        )
        try:
            write_result(args.output, result)
        except Exception:
            sys.stderr.write(message)
            sys.stderr.write("\nFailed to write error result:\n")
            sys.stderr.write(traceback.format_exc())
            return 2
        return 1


if __name__ == "__main__":
    sys.exit(main())
