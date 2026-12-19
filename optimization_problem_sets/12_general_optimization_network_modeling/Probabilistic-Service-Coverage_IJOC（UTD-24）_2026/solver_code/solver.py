#!/usr/bin/env python3
"""Standalone Gurobi solver for the deterministic mixed-integer linear reformulation."""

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
from selected_model_check import check_cover


PROGRAM_START = time.monotonic()
SHUTDOWN_RESERVE_SECONDS = 0.10
OPTIONAL_DIAGNOSTIC_MIN_SECONDS = 0.05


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


def status_name(raw_status):
    if raw_status is None:
        return None
    code = int(raw_status)
    return STATUS_NAMES.get(code, "STATUS_{}".format(code))


def finite_number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError("{} must be a JSON number".format(path))
    result = float(value)
    if not math.isfinite(result):
        raise ValueError("{} must be finite".format(path))
    return result


def integer_value(value, path, positive=False):
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError("{} must be a JSON integer".format(path))
    if positive and value <= 0:
        raise ValueError("{} must be a positive integer".format(path))
    return value


def require_key(obj, key, path):
    if not isinstance(obj, dict):
        raise ValueError("{} must be a JSON object".format(path))
    if key not in obj:
        full_path = key if path == "input_data" else "{}.{}".format(path, key)
        raise ValueError("missing required field {}".format(full_path))
    return obj[key]


def validate_instance(data):
    if not isinstance(data, dict):
        raise ValueError("input_data must be a JSON object")

    # Metadata describes the experiment and is not a mathematical input.
    metadata = data.get("metadata", {})
    instance_id = metadata.get("instance_id") if isinstance(metadata, dict) else None

    n = integer_value(require_key(data, "n", "input_data"), "n", positive=True)
    m = integer_value(require_key(data, "m", "input_data"), "m", positive=True)
    s = integer_value(require_key(data, "s", "input_data"), "s", positive=True)

    A_raw = require_key(data, "A", "input_data")
    if not isinstance(A_raw, list):
        raise ValueError("A must be a two-dimensional JSON array")
    if len(A_raw) != m:
        raise ValueError("A must have exactly m={} rows; found {}".format(m, len(A_raw)))
    A = []
    for k, row in enumerate(A_raw):
        if not isinstance(row, list):
            raise ValueError("A[{}] must be a JSON array".format(k))
        if len(row) != n:
            raise ValueError("A[{}] must have exactly n={} entries; found {}".format(k, n, len(row)))
        A.append([finite_number(value, "A[{}][{}]".format(k, j)) for j, value in enumerate(row)])

    c_raw = require_key(data, "c", "input_data")
    if not isinstance(c_raw, list):
        raise ValueError("c must be a one-dimensional JSON array")
    if len(c_raw) != n:
        raise ValueError("c must have exactly n={} entries; found {}".format(n, len(c_raw)))
    c = [finite_number(value, "c[{}]".format(j)) for j, value in enumerate(c_raw)]

    epsilon = finite_number(require_key(data, "epsilon", "input_data"), "epsilon")
    if not 0.0 <= epsilon < 1.0:
        raise ValueError("epsilon must lie in [0,1), as specified in the fixed model")

    xi_raw = require_key(data, "xi", "input_data")
    if not isinstance(xi_raw, list):
        raise ValueError("xi must be a two-dimensional JSON array")
    if len(xi_raw) != s:
        raise ValueError("xi must have exactly s={} rows; found {}".format(s, len(xi_raw)))
    xi = []
    for i, row in enumerate(xi_raw):
        if not isinstance(row, list):
            raise ValueError("xi[{}] must be a JSON array".format(i))
        if len(row) != m:
            raise ValueError("xi[{}] must have exactly m={} entries; found {}".format(i, m, len(row)))
        validated_row = []
        for k, value in enumerate(row):
            if isinstance(value, bool) or not isinstance(value, (int, float)):
                raise ValueError("xi[{}][{}] must be binary (0 or 1)".format(i, k))
            numeric = float(value)
            if not math.isfinite(numeric) or numeric not in (0.0, 1.0):
                raise ValueError("xi[{}][{}] must be binary (0 or 1)".format(i, k))
            validated_row.append(int(numeric))
        xi.append(validated_row)

    p_raw = require_key(data, "p", "input_data")
    if not isinstance(p_raw, list):
        raise ValueError("p must be a one-dimensional JSON array")
    if len(p_raw) != s:
        raise ValueError("p must have exactly s={} entries; found {}".format(s, len(p_raw)))
    p = []
    for i, value in enumerate(p_raw):
        numeric = finite_number(value, "p[{}]".format(i))
        if numeric < 0.0:
            raise ValueError("p[{}] must be nonnegative".format(i))
        p.append(numeric)
    probability_sum = math.fsum(p)
    if not math.isclose(probability_sum, 1.0, rel_tol=1e-12, abs_tol=1e-12):
        raise ValueError("scenario probabilities must sum to 1; computed sum is {!r}".format(probability_sum))

    return {
        "instance_id": instance_id,
        "metadata": metadata,
        "n": n,
        "m": m,
        "s": s,
        "A": A,
        "c": c,
        "epsilon": epsilon,
        "xi": xi,
        "p": p,
        "probability_sum": probability_sum,
    }


def build_model(instance):
    n = instance["n"]
    m = instance["m"]
    s = instance["s"]
    A = instance["A"]
    c = instance["c"]
    epsilon = instance["epsilon"]
    xi = instance["xi"]
    p = instance["p"]

    # Exact aggregation, not scenario sampling: equal binary requirement rows
    # have identical links to v. Because p>=0, z has no objective coefficient,
    # and its only other role is a probability lower bound, a feasible solution
    # can set all z of an allowed pattern to 1 simultaneously. Thus one binary
    # per pattern with summed probability preserves the feasible (x,v) set.
    groups = {}
    for row, weight in zip(xi, p):
        groups.setdefault(tuple(row), []).append(weight)
    patterns = list(groups)
    probabilities = [math.fsum(groups[row]) for row in patterns]
    counts = [len(groups[row]) for row in patterns]
    original_s = s
    s = len(patterns)
    xi, p = patterns, probabilities

    model = gp.Model("Deterministic_Mixed_Integer_Linear_Reformulation")
    model.ModelSense = GRB.MINIMIZE
    model.Params.Threads = 2
    model.Params.MIPGap = 0
    model._scenario_groups = [dict(pattern=list(row), probability=probability,
                                   original_count=count)
                              for row, probability, count in zip(patterns, probabilities, counts)]
    model._original_scenario_count = original_s

    x = model.addVars(n, vtype=GRB.BINARY, name="x")
    v = model.addVars(m, vtype=GRB.BINARY, name="v")
    z = model.addVars(s, vtype=GRB.BINARY, name="z_group")
    # The fixed model explicitly permits zero scenarios to be fixed satisfied.
    for i, row in enumerate(patterns):
        if not any(row):
            z[i].LB = 1

    model.setObjective(gp.quicksum(c[j] * x[j] for j in range(n)), GRB.MINIMIZE)

    for k in range(m):
        model.addConstr(
            gp.quicksum(A[k][j] * x[j] for j in range(n)) >= v[k],
            name="covering[{}]".format(k + 1),
        )

    for i in range(s):
        for k in range(m):
            if xi[i][k] == 1:
                model.addConstr(
                    v[k] >= z[i],
                    name="scenario_link[k={},i={}]".format(k + 1, i + 1),
                )

    model.addConstr(
        gp.quicksum(p[i] * z[i] for i in range(s)) >= 1.0 - epsilon,
        name="chance_probability_requirement",
    )

    model.update()
    return model, {"x": x, "v": v, "z": z}


def safe_model_attr(model, name):
    try:
        value = model.getAttr(name)
    except Exception:
        try:
            value = getattr(model, name)
        except Exception:
            return None
    if isinstance(value, bool):
        return bool(value)
    if isinstance(value, int):
        return int(value)
    if isinstance(value, float):
        return float(value) if math.isfinite(value) else None
    return value


def coefficient_statistics(model):
    attribute_map = {
        "num_variables": "NumVars",
        "num_binary_variables": "NumBinVars",
        "num_integer_variables": "NumIntVars",
        "num_continuous_variables": "NumVars",
        "num_constraints": "NumConstrs",
        "num_nonzeros": "NumNZs",
        "min_constraint_coefficient": "MinCoeff",
        "max_constraint_coefficient": "MaxCoeff",
        "min_objective_coefficient": "MinObjCoeff",
        "max_objective_coefficient": "MaxObjCoeff",
        "min_rhs": "MinRHS",
        "max_rhs": "MaxRHS",
        "min_variable_bound": "MinBound",
        "max_variable_bound": "MaxBound",
    }
    stats = {}
    for output_name, attr_name in attribute_map.items():
        value = safe_model_attr(model, attr_name)
        if value is not None:
            stats[output_name] = value

    num_vars = safe_model_attr(model, "NumVars")
    num_continuous = safe_model_attr(model, "NumVars")
    num_binary = safe_model_attr(model, "NumBinVars")
    num_integer = safe_model_attr(model, "NumIntVars")
    if None not in (num_vars, num_binary, num_integer):
        stats["num_continuous_variables"] = int(num_vars) - int(num_integer)
    elif num_continuous is None:
        stats.pop("num_continuous_variables", None)
    return stats


def numerical_warnings_from_statistics(stats):
    warnings = []
    ranges = [
        ("constraint coefficients", stats.get("min_constraint_coefficient"), stats.get("max_constraint_coefficient")),
        ("objective coefficients", stats.get("min_objective_coefficient"), stats.get("max_objective_coefficient")),
        ("right-hand sides", stats.get("min_rhs"), stats.get("max_rhs")),
        ("variable bounds", stats.get("min_variable_bound"), stats.get("max_variable_bound")),
    ]
    for label, minimum, maximum in ranges:
        if isinstance(minimum, (int, float)) and isinstance(maximum, (int, float)):
            abs_min = abs(float(minimum))
            abs_max = abs(float(maximum))
            if abs_min > 0.0 and abs_max / abs_min >= 1.0e9:
                warnings.append("Large {} range: maximum/minimum magnitude is {:.6g}".format(label, abs_max / abs_min))
    return warnings


def remaining_budget(deadline, reserve=SHUTDOWN_RESERVE_SECONDS):
    return max(0.0, deadline - time.monotonic() - reserve)


def set_time_limit(model, seconds):
    model.Params.TimeLimit = max(0.0, float(seconds))


def incumbent_snapshot(model, variables):
    try:
        sol_count = int(model.SolCount)
    except Exception:
        return None
    if sol_count <= 0:
        return None
    try:
        return {
            "objective_value": float(model.ObjVal),
            "variables": {
                "x": [float(variables["x"][j].X) for j in range(len(variables["x"]))],
                "v": [float(variables["v"][k].X) for k in range(len(variables["v"]))],
                "z_groups": [float(variables["z"][i].X) for i in range(len(variables["z"]))],
                "scenario_groups": model._scenario_groups,
                "lifting_rule": "Every original scenario receives the z_groups value of its identical pattern.",
            },
            "quality": collect_solution_quality(model),
        }
    except Exception:
        return None


def collect_solution_quality(model):
    quality = {}
    mapping = {
        "sol_count": "SolCount",
        "constr_vio": "ConstrVio",
        "bound_vio": "BoundVio",
        "int_vio": "IntVio",
    }
    for output_name, attr_name in mapping.items():
        value = safe_model_attr(model, attr_name)
        if value is not None:
            quality[output_name] = value
    return quality


def collect_iis(model, metadata, deadline):
    available = remaining_budget(deadline)
    if available < OPTIONAL_DIAGNOSTIC_MIN_SECONDS:
        metadata.setdefault("diagnostics_skipped_due_to_budget", []).append("IIS computation")
        return
    try:
        set_time_limit(model, available)
        model.computeIIS()
        names = []
        for constr in model.getConstrs():
            try:
                if int(constr.IISConstr) == 1:
                    names.append(constr.ConstrName)
            except Exception:
                pass
        metadata["iis_constraint_names"] = names
        minimal = safe_model_attr(model, "IISMinimal")
        if minimal is not None:
            metadata["iis_minimal"] = bool(minimal)
    except Exception as exc:
        metadata["iis_error"] = "{}: {}".format(type(exc).__name__, str(exc))


def write_result(path, result):
    directory = os.path.dirname(os.path.abspath(path))
    if directory and not os.path.exists(directory):
        os.makedirs(directory, exist_ok=True)
    temporary = path + ".tmp"
    with open(temporary, "w", encoding="utf-8") as handle:
        json.dump(result, handle, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
        handle.write("\n")
    os.replace(temporary, path)


def base_result(instance_id=None):
    return {
        "instance_id": instance_id,
        "status": "ERROR",
        "objective_value": None,
        "variables": {},
        "runtime_seconds": None,
        "mip_gap": None,
        "solver_metadata": {"raw_status": None},
        "error": None,
    }


def parse_arguments():
    parser = argparse.ArgumentParser(description="Solve the deterministic MIP with Gurobi.")
    parser.add_argument("--instance", required=True, help="Input instance JSON path")
    parser.add_argument("--output", required=True, help="Output result JSON path")
    parser.add_argument("--time-limit", required=True, type=float, help="Total execution budget in seconds")
    parser.add_argument("--validate-only", action="store_true", help="Validate and construct without optimizing")
    args = parser.parse_args()
    if not math.isfinite(args.time_limit) or args.time_limit < 0.0:
        parser.error("--time-limit must be a finite nonnegative number")
    return args


def main():
    args = parse_arguments()
    deadline = PROGRAM_START + args.time_limit
    result = base_result()
    model = None
    variables = None

    try:
        with open(args.instance, "r", encoding="utf-8") as handle:
            input_data = json.load(handle)

        if isinstance(input_data, dict) and isinstance(input_data.get("metadata"), dict):
            candidate_id = input_data["metadata"].get("instance_id")
            if isinstance(candidate_id, str):
                result["instance_id"] = candidate_id

        if 'action_indices_by_component' in input_data:
            from pathlib import Path
            import importlib.util
            from chance_cover_check import sparse_inputs
            if args.validate_only:
                a,xi,groups,probs,lift=sparse_inputs(input_data)
                result.update(status='VALIDATED',variables={},objective_value=None,
                              solver_metadata=dict(original_scenarios=len(xi),distinct_patterns=len(groups)))
            else:
                entry=Path(__file__).resolve().parents[1]/'generator.py'
                spec=importlib.util.spec_from_file_location('cover_generator',entry)
                bundle=importlib.util.module_from_spec(spec);spec.loader.exec_module(bundle)
                bundle._begin_case_budget(min(3600.,deadline-time.monotonic()))
                bundle._set_incumbent_checkpoint(Path(args.output).with_suffix('.latest-incumbent.npz'))
                adapter=bundle._load_component('generator.py','cover_adapter');result=adapter.solve_generated(input_data,None)
            result['instance_id']=input_data['metadata']['instance_id']
            write_result(args.output,result)
            return
        instance = validate_instance(input_data)
        result["instance_id"] = instance["instance_id"]

        model, variables = build_model(instance)
        stats = coefficient_statistics(model)
        solver_metadata = {
            "raw_status": None,
            "gurobi_version": list(gp.gurobi.version()),
            "coefficient_statistics": stats,
            "numerical_warnings": numerical_warnings_from_statistics(stats),
            "status_rechecks": [],
            "probability_sum": instance["probability_sum"],
            "original_scenarios": instance["s"],
            "aggregated_scenarios": len(model._scenario_groups),
            "aggregation": "exact identical-pattern probability aggregation; no renormalization",
        }
        result["solver_metadata"] = solver_metadata

        if args.validate_only:
            result["status"] = "VALIDATED"
            result["objective_value"] = None
            result["variables"] = {}
            result["mip_gap"] = None
            result["error"] = None
            result["runtime_seconds"] = time.monotonic() - PROGRAM_START
            write_result(args.output, result)
            return 0

        try:
            model.Params.OutputFlag = 0
            try:
                model.Params.InfUnbdInfo = 1
                solver_metadata["inf_unbd_info_enabled"] = True
            except Exception as exc:
                solver_metadata["inf_unbd_info_enabled"] = False
                solver_metadata["inf_unbd_info_error"] = "{}: {}".format(type(exc).__name__, str(exc))

            set_time_limit(model, remaining_budget(deadline))
            checked_optimize(model)

            raw_status = int(model.Status)
            initial_snapshot = incumbent_snapshot(model, variables)

            if raw_status == GRB.INF_OR_UNBD:
                solver_metadata["initial_status"] = {
                    "raw_status": raw_status,
                    "status": status_name(raw_status),
                }
                available = remaining_budget(deadline)
                if available >= OPTIONAL_DIAGNOSTIC_MIN_SECONDS:
                    model.Params.DualReductions = 0
                    set_time_limit(model, available)
                    model.reset()
                    checked_optimize(model)
                    recheck_raw = int(model.Status)
                    recheck_snapshot = incumbent_snapshot(model, variables)
                    solver_metadata["status_rechecks"].append({
                        "parameter_changes": {"DualReductions": 0, "TimeLimit": available},
                        "raw_status": recheck_raw,
                        "status": status_name(recheck_raw),
                        "incumbent_found": recheck_snapshot is not None,
                    })
                    raw_status = recheck_raw
                else:
                    solver_metadata.setdefault("diagnostics_skipped_due_to_budget", []).append(
                        "INF_OR_UNBD recheck with DualReductions=0"
                    )

            result["status"] = status_name(raw_status)
            solver_metadata["raw_status"] = raw_status

            final_snapshot = incumbent_snapshot(model, variables)
            selected_snapshot = final_snapshot
            if selected_snapshot is None and initial_snapshot is not None:
                selected_snapshot = initial_snapshot
                solver_metadata["incumbent_source"] = "initial_optimization_before_status_recheck"
            elif selected_snapshot is not None:
                solver_metadata["incumbent_source"] = "final_optimization"

            if selected_snapshot is not None:
                result["objective_value"] = selected_snapshot["objective_value"]
                result["variables"] = selected_snapshot["variables"]
                result["validation"] = check_cover(instance, result["variables"], result["objective_value"])
                if not result["validation"]["passed"]: raise ValueError("Original TeX constraint check failed")
                result["coded_model_validation"] = getattr(model,"_full_constraint_validation",None)
                solver_metadata.update(selected_snapshot["quality"])
                gap = safe_model_attr(model, "MIPGap")
                if gap is not None:
                    result["mip_gap"] = gap
            else:
                result["objective_value"] = None
                result["variables"] = {}
                result["mip_gap"] = None
                sol_count = safe_model_attr(model, "SolCount")
                if sol_count is not None:
                    solver_metadata["sol_count"] = sol_count

            if raw_status == GRB.INFEASIBLE:
                collect_iis(model, solver_metadata, deadline)
            elif raw_status == GRB.UNBOUNDED:
                solver_metadata["unbounded_ray"] = None
                solver_metadata["unbounded_ray_note"] = (
                    "The exact model contains integer variables; Gurobi does not generally provide "
                    "an unbounded ray for a mixed-integer model."
                )

            if raw_status in (GRB.NUMERIC, GRB.SUBOPTIMAL):
                solver_metadata["numerical_warnings"].append(
                    "Gurobi terminated with status {}".format(status_name(raw_status))
                )

            result["error"] = None

        except Exception as exc:
            result["status"] = "ERROR"
            result["objective_value"] = None
            result["variables"] = {}
            result["mip_gap"] = None
            result["error"] = "{}: {}".format(type(exc).__name__, str(exc))
            result["solver_metadata"]["exception_traceback"] = traceback.format_exc()
            if model is not None:
                raw = safe_model_attr(model, "Status")
                if raw is not None:
                    result["solver_metadata"]["raw_status"] = int(raw)

    except Exception as exc:
        result["status"] = "ERROR"
        result["objective_value"] = None
        result["variables"] = {}
        result["mip_gap"] = None
        result["error"] = "{}: {}".format(type(exc).__name__, str(exc))
        result.setdefault("solver_metadata", {"raw_status": None})
        result["solver_metadata"]["exception_traceback"] = traceback.format_exc()

    result["runtime_seconds"] = time.monotonic() - PROGRAM_START
    try:
        write_result(args.output, result)
    except Exception as write_exc:
        sys.stderr.write("Failed to write result JSON: {}: {}\n".format(type(write_exc).__name__, str(write_exc)))
        return 2
    return 0 if result["status"] != "ERROR" else 1


def solve(data):
    instance = validate_instance(data)
    model, variables = build_model(instance)
    model.Params.TimeLimit = 3600
    model.Params.DualReductions = 0
    checked_optimize(model)
    answer = {"status": status_name(model.Status), "objective": None,
              "original_scenarios": instance["s"],
              "aggregated_scenarios": len(model._scenario_groups)}
    if model.SolCount:
        snapshot = incumbent_snapshot(model, variables)
        answer.update(snapshot)
        answer["validation"] = check_cover(instance, snapshot["variables"], snapshot["objective_value"])
        answer["coded_model_validation"] = model._full_constraint_validation
        if not answer["validation"]["passed"]: raise ValueError("Original TeX constraint check failed")
        answer["objective"] = model.ObjVal
        z_by_pattern = {tuple(group["pattern"]): variables["z"][i].X
                        for i, group in enumerate(model._scenario_groups)}
        lifted_probability = math.fsum(weight*z_by_pattern[tuple(row)]
                                      for row, weight in zip(instance["xi"], instance["p"]))
        link_violation = max([0.0] + [z_by_pattern[tuple(row)] - variables["v"][k].X
                                     for row in z_by_pattern for k, bit in enumerate(row) if bit])
        answer["original_instance_lift_check"] = {
            "probability": lifted_probability,
            "probability_violation": max(0.0, 1-instance["epsilon"]-lifted_probability),
            "link_violation": link_violation,
            "probability_mass": instance["probability_sum"],
        }
        answer["bound"] = model.ObjBound
        answer["gap"] = model.MIPGap
    return answer


if __name__ == "__main__":
    sys.exit(main())
