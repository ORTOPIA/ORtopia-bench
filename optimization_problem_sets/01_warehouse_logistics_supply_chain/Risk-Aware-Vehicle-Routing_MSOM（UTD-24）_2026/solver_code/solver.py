#!/usr/bin/env python3
import argparse
import itertools
import json
import math
import os
import sys
import time
import traceback
from decimal import Decimal, InvalidOperation, ROUND_CEILING

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)



START_TIME = time.monotonic()
SHUTDOWN_ALLOWANCE = 0.10


def finite_number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float, Decimal)):
        raise ValueError(f"{path} must be a finite JSON number")
    try:
        dec = value if isinstance(value, Decimal) else Decimal(str(value))
    except (InvalidOperation, ValueError) as exc:
        raise ValueError(f"{path} must be a finite JSON number") from exc
    if not dec.is_finite():
        raise ValueError(f"{path} must be finite")
    return dec


def strict_integer(value, path, minimum=None):
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{path} must be an integer")
    if minimum is not None and value < minimum:
        raise ValueError(f"{path} must be at least {minimum}")
    return value


def as_gurobi_float(value, path):
    dec = finite_number(value, path)
    converted = float(dec)
    if not math.isfinite(converted):
        raise ValueError(
            f"{path} is finite JSON data but is outside the finite numeric range supported by Gurobi"
        )
    return converted


def require_key(obj, key, path):
    if not isinstance(obj, dict):
        raise ValueError(f"{path} must be an object")
    if key not in obj:
        raise ValueError(f"missing required field {path}.{key}")
    return obj[key]


def validate_instance(data):
    if not isinstance(data, dict):
        raise ValueError("input JSON root must be an object")

    metadata = require_key(data, "metadata", "input")
    if not isinstance(metadata, dict):
        raise ValueError("input.metadata must be an object")

    instance_id = require_key(metadata, "instance_id", "input.metadata")
    size = require_key(metadata, "size", "input.metadata")
    scale = require_key(metadata, "scale", "input.metadata")
    seed = require_key(metadata, "seed", "input.metadata")
    generator = require_key(metadata, "generator", "input.metadata")

    if not isinstance(instance_id, str):
        raise ValueError("input.metadata.instance_id must be a string")
    if not isinstance(size, str) or size not in ("small", "medium", "large"):
        raise ValueError("input.metadata.size must be one of: small, medium, large")
    strict_integer(scale, "input.metadata.scale", 1)
    strict_integer(seed, "input.metadata.seed")
    if not isinstance(generator, str):
        raise ValueError("input.metadata.generator must be a string")

    I = strict_integer(require_key(data, "I", "input"), "input.I", 1)
    L = strict_integer(require_key(data, "L", "input"), "input.L", 1)
    d_raw = require_key(data, "d", "input")
    Q_raw = require_key(data, "Q", "input")
    tau_raw = require_key(data, "tau", "input")
    T = strict_integer(require_key(data, "T", "input"), "input.T", 1)
    rho_raw = require_key(data, "rho", "input")
    theta_raw = require_key(data, "theta", "input")
    bar_theta_raw = require_key(data, "bar_theta", "input")

    Q_dec = finite_number(Q_raw, "input.Q")
    if Q_dec <= 0:
        raise ValueError("input.Q must be strictly positive")
    tau_dec = finite_number(tau_raw, "input.tau")
    rho_dec = finite_number(rho_raw, "input.rho")
    if rho_dec < 0:
        raise ValueError("input.rho must be nonnegative")

    if not isinstance(d_raw, list):
        raise ValueError("input.d must be an array")
    if len(d_raw) != I:
        raise ValueError(f"input.d must have length I={I}, but has length {len(d_raw)}")
    d_dec = [finite_number(value, f"input.d[{idx}]") for idx, value in enumerate(d_raw)]

    arc_count = I * (I + L)
    if not isinstance(theta_raw, list):
        raise ValueError("input.theta must be an array")
    if len(theta_raw) != T:
        raise ValueError(f"input.theta must have T={T} rows, but has {len(theta_raw)}")
    theta_dec = []
    for t_idx, row in enumerate(theta_raw):
        if not isinstance(row, list):
            raise ValueError(f"input.theta[{t_idx}] must be an array")
        if len(row) != arc_count:
            raise ValueError(
                f"input.theta[{t_idx}] must have {arc_count} entries in canonical arc order, "
                f"but has {len(row)}"
            )
        theta_dec.append(
            [finite_number(value, f"input.theta[{t_idx}][{a_idx}]") for a_idx, value in enumerate(row)]
        )

    if not isinstance(bar_theta_raw, list):
        raise ValueError("input.bar_theta must be an array")
    if len(bar_theta_raw) != T:
        raise ValueError(
            f"input.bar_theta must have length T={T}, but has length {len(bar_theta_raw)}"
        )
    bar_theta_dec = [
        finite_number(value, f"input.bar_theta[{idx}]")
        for idx, value in enumerate(bar_theta_raw)
    ]

    # Check conversion only after all schema and mathematical validation has completed.
    d = [as_gurobi_float(value, f"input.d[{idx}]") for idx, value in enumerate(d_dec)]
    Q = as_gurobi_float(Q_dec, "input.Q")
    tau = as_gurobi_float(tau_dec, "input.tau")
    rho = as_gurobi_float(rho_dec, "input.rho")
    theta = [
        [as_gurobi_float(value, f"input.theta[{t}][{a}]") for a, value in enumerate(row)]
        for t, row in enumerate(theta_dec)
    ]
    bar_theta = [
        as_gurobi_float(value, f"input.bar_theta[{t}]")
        for t, value in enumerate(bar_theta_dec)
    ]

    return {
        "instance_id": instance_id,
        "I": I,
        "L": L,
        "T": T,
        "d_decimal": d_dec,
        "d": d,
        "Q_decimal": Q_dec,
        "Q": Q,
        "tau": tau,
        "rho": rho,
        "theta": theta,
        "bar_theta": bar_theta,
    }


def remaining_budget(deadline, reserve=SHUTDOWN_ALLOWANCE):
    return max(0.0, deadline - time.monotonic() - reserve)


def ensure_construction_budget(deadline, context):
    if remaining_budget(deadline) <= 0.0:
        raise TimeoutError(f"total execution budget exhausted during {context}")


def build_model(instance, deadline):
    I = instance["I"]
    L = instance["L"]
    T = instance["T"]
    d_dec = instance["d_decimal"]
    Q_dec = instance["Q_decimal"]
    tau = instance["tau"]
    rho = instance["rho"]
    theta = instance["theta"]
    bar_theta = instance["bar_theta"]

    customers = list(range(1, I + 1))
    destinations = list(range(I + 1, I + L + 1))
    nodes = [0] + customers + destinations

    arcs_o = [(0, j) for j in customers]
    arcs_c = [(i, j) for i in customers for j in customers if i != j]
    arcs_d = [(i, ell) for i in customers for ell in destinations]
    arcs = arcs_o + arcs_c + arcs_d
    if len(arcs) != I * (I + L):
        raise RuntimeError("internal canonical arc-generation cardinality error")

    outgoing = {node: [] for node in nodes}
    incoming = {node: [] for node in nodes}
    for arc in arcs:
        outgoing[arc[0]].append(arc)
        incoming[arc[1]].append(arc)

    ensure_construction_budget(deadline, "model initialization")
    model = gp.Model("scaled_deterministic_positive_part_surrogate_routing")
    model.Params.Threads = 2

    x = {
        arc: model.addVar(vtype=GRB.BINARY, name=f"x[{arc[0]},{arc[1]}]")
        for arc in arcs
    }
    s = {
        (ell, arc): model.addVar(
            vtype=GRB.BINARY, name=f"s[{ell},{arc[0]},{arc[1]}]"
        )
        for ell in destinations
        for arc in arcs
    }
    eta = {
        ell: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"eta[{ell}]")
        for ell in destinations
    }
    w = {
        (ell, t): model.addVar(
            lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"w[{ell},{t}]"
        )
        for ell in destinations
        for t in range(1, T + 1)
    }
    u = {
        (ell, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"u[{ell},{t}]")
        for ell in destinations
        for t in range(1, T + 1)
    }

    model.setObjective(gp.quicksum(eta[ell] for ell in destinations), GRB.MINIMIZE)

    for i in customers:
        model.addConstr(
            gp.quicksum(x[a] for a in outgoing[i]) == 1,
            name=f"customer-out[{i}]",
        )
        model.addConstr(
            gp.quicksum(x[a] for a in incoming[i]) == 1,
            name=f"customer-in[{i}]",
        )

    model.addConstr(
        gp.quicksum(x[a] for a in outgoing[0])
        == gp.quicksum(x[a] for ell in destinations for a in incoming[ell]),
        name="depot-balance",
    )

    for ell in destinations:
        used = gp.quicksum(x[a] for a in incoming[ell])
        model.addConstr(used <= 1, name=f"destination-use[{ell}]")
        model.addConstr(
            gp.quicksum(s[(ell, a)] for a in outgoing[0]) == used,
            name=f"route-start[{ell}]",
        )
        model.addConstr(
            gp.quicksum(s[(ell, a)] for a in incoming[ell]) == used,
            name=f"route-end[{ell}]",
        )
        for i in customers:
            model.addConstr(
                gp.quicksum(s[(ell, a)] for a in incoming[i])
                - gp.quicksum(s[(ell, a)] for a in outgoing[i])
                == 0,
                name=f"route-flow[{ell},{i}]",
            )
        for a_idx, arc in enumerate(arcs):
            model.addConstr(
                s[(ell, arc)] <= x[arc],
                name=f"route-link[{ell},{a_idx}]",
            )

    # Enumerate the complete canonical family of all customer subsets of cardinality at least two.
    cut_counter = 0
    for subset_size in range(2, I + 1):
        for subset in itertools.combinations(customers, subset_size):
            cut_counter += 1
            if (cut_counter & 1023) == 0:
                ensure_construction_budget(deadline, "complete capacity-cut enumeration")
            subset_set = set(subset)
            cut_arcs = [
                arc for arc in arcs if arc[0] in subset_set and arc[1] not in subset_set
            ]
            demand_sum = sum((d_dec[i - 1] for i in subset), Decimal(0))
            rhs_decimal = (demand_sum / Q_dec).to_integral_value(rounding=ROUND_CEILING)
            rhs_int = int(rhs_decimal)
            rhs_float = float(rhs_int)
            if not math.isfinite(rhs_float):
                raise ValueError(
                    f"capacity-cut RHS for subset {subset} is outside Gurobi's finite numeric range"
                )
            mask = sum(1 << (i - 1) for i in subset)
            model.addConstr(
                gp.quicksum(x[a] for a in cut_arcs) >= rhs_float,
                name=f"capacity-cuts[0x{mask:x}]",
            )

    first_destination = I + 1
    for ell in destinations:
        if ell != first_destination:
            model.addConstr(
                gp.quicksum(s[(ell, a)] for a in arcs)
                <= gp.quicksum(s[(ell - 1, a)] for a in arcs),
                name=f"route-ordering[{ell}]",
            )

    for ell in destinations:
        for t in range(1, T + 1):
            model.addConstr(
                w[(ell, t)]
                == gp.quicksum(theta[t - 1][a_idx] * s[(ell, arc)]
                               for a_idx, arc in enumerate(arcs))
                + bar_theta[t - 1]
                - tau,
                name=f"affine-risk[{ell},{t}]",
            )
            model.addGenConstrMax(
                u[(ell, t)],
                [w[(ell, t)]],
                constant=0.0,
                name=f"max-general[{ell},{t}]",
            )
        model.addConstr(
            eta[ell] >= (rho / (T + 1.0)) * gp.quicksum(u[(ell, t)] for t in range(1, T + 1)),
            name=f"surrogate-risk[{ell}]",
        )

    model.update()
    ensure_construction_budget(deadline, "model construction")
    variables = {
        "x": x,
        "s": s,
        "eta": eta,
        "w": w,
        "u": u,
        "arcs": arcs,
        "destinations": destinations,
        "T": T,
    }
    return model, variables, cut_counter


def safe_attr(model, attr):
    try:
        value = model.getAttr(attr)
    except Exception:
        try:
            value = getattr(model, attr)
        except Exception:
            return None
    if isinstance(value, bool):
        return value
    if isinstance(value, int):
        return value
    if isinstance(value, float):
        return value if math.isfinite(value) else None
    return value


def model_statistics(model, capacity_cut_count):
    attrs = {
        "num_vars": "NumVars",
        "num_binary_vars": "NumBinVars",
        "num_integer_vars": "NumIntVars",
        "num_continuous_vars": "NumVars",
        "num_linear_constraints": "NumConstrs",
        "num_general_constraints": "NumGenConstrs",
        "num_nonzeros": "NumNZs",
        "min_linear_coefficient": "MinCoeff",
        "max_linear_coefficient": "MaxCoeff",
        "min_objective_coefficient": "MinObjCoeff",
        "max_objective_coefficient": "MaxObjCoeff",
        "min_rhs": "MinRHS",
        "max_rhs": "MaxRHS",
        "min_variable_lower_bound": "MinBound",
        "max_variable_upper_bound": "MaxBound",
    }
    result = {key: safe_attr(model, attr) for key, attr in attrs.items()}
    if isinstance(result.get("num_vars"), int) and isinstance(result.get("num_integer_vars"), int):
        result["num_continuous_vars"] = result["num_vars"] - result["num_integer_vars"]
    result["capacity_cut_count"] = capacity_cut_count
    return result


def status_name(code):
    known = {}
    names = [
        "LOADED", "OPTIMAL", "INFEASIBLE", "INF_OR_UNBD", "UNBOUNDED",
        "CUTOFF", "ITERATION_LIMIT", "NODE_LIMIT", "TIME_LIMIT",
        "SOLUTION_LIMIT", "INTERRUPTED", "NUMERIC", "SUBOPTIMAL",
        "INPROGRESS", "USER_OBJ_LIMIT", "WORK_LIMIT", "MEM_LIMIT",
    ]
    for name in names:
        if hasattr(GRB, name):
            known[getattr(GRB, name)] = name
    if code in known:
        return known[code]
    return f"STATUS_{code}"


def gurobi_version_string():
    try:
        version = gp.gurobi.version()
        return ".".join(str(part) for part in version)
    except Exception:
        return None


def collect_solution(variable_data):
    arcs = variable_data["arcs"]
    destinations = variable_data["destinations"]
    T = variable_data["T"]
    x = variable_data["x"]
    s = variable_data["s"]
    eta = variable_data["eta"]
    w = variable_data["w"]
    u = variable_data["u"]
    return {
        "x": [
            {"tail": arc[0], "head": arc[1], "value": float(x[arc].X)}
            for arc in arcs
        ],
        "s": {
            str(ell): [
                {"tail": arc[0], "head": arc[1], "value": float(s[(ell, arc)].X)}
                for arc in arcs
            ]
            for ell in destinations
        },
        "eta": {str(ell): float(eta[ell].X) for ell in destinations},
        "w": {
            str(ell): [float(w[(ell, t)].X) for t in range(1, T + 1)]
            for ell in destinations
        },
        "u": {
            str(ell): [float(u[(ell, t)].X) for t in range(1, T + 1)]
            for ell in destinations
        },
    }


def add_numerical_warnings(metadata, model):
    warnings = []
    stats = metadata.get("model_statistics", {})
    min_coeff = stats.get("min_linear_coefficient")
    max_coeff = stats.get("max_linear_coefficient")
    if isinstance(min_coeff, (int, float)) and isinstance(max_coeff, (int, float)):
        if min_coeff > 0 and max_coeff / min_coeff > 1.0e9:
            warnings.append(
                f"linear coefficient range ratio is {max_coeff / min_coeff:.6g}, exceeding 1e9"
            )
    min_obj = stats.get("min_objective_coefficient")
    max_obj = stats.get("max_objective_coefficient")
    if isinstance(min_obj, (int, float)) and isinstance(max_obj, (int, float)):
        if min_obj > 0 and max_obj / min_obj > 1.0e9:
            warnings.append(
                f"objective coefficient range ratio is {max_obj / min_obj:.6g}, exceeding 1e9"
            )

    try:
        feasibility_tol = float(model.Params.FeasibilityTol)
    except Exception:
        feasibility_tol = None
    try:
        integer_tol = float(model.Params.IntFeasTol)
    except Exception:
        integer_tol = None

    constr_vio = metadata.get("constr_vio")
    bound_vio = metadata.get("bound_vio")
    int_vio = metadata.get("int_vio")
    if feasibility_tol is not None:
        if isinstance(constr_vio, (int, float)) and constr_vio > feasibility_tol:
            warnings.append(
                f"constraint violation {constr_vio:.6g} exceeds FeasibilityTol {feasibility_tol:.6g}"
            )
        if isinstance(bound_vio, (int, float)) and bound_vio > feasibility_tol:
            warnings.append(
                f"bound violation {bound_vio:.6g} exceeds FeasibilityTol {feasibility_tol:.6g}"
            )
    if integer_tol is not None and isinstance(int_vio, (int, float)) and int_vio > integer_tol:
        warnings.append(
            f"integrality violation {int_vio:.6g} exceeds IntFeasTol {integer_tol:.6g}"
        )
    metadata["numerical_quality_warnings"] = warnings


def collect_iis(model, metadata, deadline):
    if remaining_budget(deadline) <= 0.0:
        metadata["diagnostics_skipped_due_to_budget"].append("IIS computation")
        return
    try:
        model.Params.TimeLimit = remaining_budget(deadline)
        model.computeIIS()
        names = []
        for constr in model.getConstrs():
            if constr.IISConstr:
                names.append(constr.ConstrName)
        for constr in model.getQConstrs():
            if constr.IISQConstr:
                names.append(constr.QCName)
        for constr in model.getGenConstrs():
            if constr.IISGenConstr:
                names.append(constr.GenConstrName)
        metadata["iis_constraint_names"] = names
        metadata["iis_minimal"] = bool(safe_attr(model, "IISMinimal"))
    except Exception as exc:
        metadata["iis_error"] = str(exc)


def collect_unbounded_ray(model, metadata, deadline):
    if remaining_budget(deadline) <= 0.0:
        metadata["diagnostics_skipped_due_to_budget"].append("unbounded-ray extraction")
        return
    try:
        ray = {}
        for var in model.getVars():
            value = float(var.UnbdRay)
            if math.isfinite(value) and value != 0.0:
                ray[var.VarName] = value
        metadata["unbounded_ray_nonzero"] = ray
    except Exception as exc:
        metadata["unbounded_ray_error"] = str(exc)


def optimize_with_diagnostics(model, metadata, deadline):
    try:
        model.Params.InfUnbdInfo = 1
        metadata["inf_unbd_info_enabled"] = True
    except Exception as exc:
        metadata["inf_unbd_info_enabled"] = False
        metadata["inf_unbd_info_parameter_error"] = str(exc)

    model.Params.TimeLimit = remaining_budget(deadline)
    model.optimize()
    raw_status = int(model.Status)

    if raw_status == GRB.INF_OR_UNBD:
        metadata["initial_status"] = {
            "raw_status": raw_status,
            "status": status_name(raw_status),
        }
        if remaining_budget(deadline) <= 0.0:
            metadata["diagnostics_skipped_due_to_budget"].append(
                "INF_OR_UNBD recheck with DualReductions=0"
            )
        else:
            retry = {
                "parameter_changes": {"DualReductions": 0},
                "incumbent_found": False,
            }
            try:
                model.Params.DualReductions = 0
                model.reset()
                model.Params.TimeLimit = remaining_budget(deadline)
                model.optimize()
                retry_raw = int(model.Status)
                retry["raw_status"] = retry_raw
                retry["status"] = status_name(retry_raw)
                retry["incumbent_found"] = int(model.SolCount) > 0
                raw_status = retry_raw
            except Exception as exc:
                retry["error"] = str(exc)
                retry["raw_status"] = safe_attr(model, "Status")
                if isinstance(retry["raw_status"], int):
                    retry["status"] = status_name(retry["raw_status"])
                else:
                    retry["status"] = None
            metadata["status_rechecks"].append(retry)

    return raw_status


def make_base_result(instance_id):
    return {
        "instance_id": instance_id,
        "status": "ERROR",
        "objective_value": None,
        "variables": {},
        "runtime_seconds": None,
        "mip_gap": None,
        "solver_metadata": {
            "raw_status": None,
            "gurobi_version": gurobi_version_string(),
            "status_rechecks": [],
            "diagnostics_skipped_due_to_budget": [],
        },
        "error": None,
    }


def write_result(path, result):
    result["runtime_seconds"] = max(0.0, time.monotonic() - START_TIME)
    parent = os.path.dirname(os.path.abspath(path))
    if parent:
        os.makedirs(parent, exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(result, handle, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
        handle.write("\n")


def parse_args():
    parser = argparse.ArgumentParser(description="Exact Gurobi solver for model 05")
    parser.add_argument("--instance", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--time-limit", default=3600, type=float)
    parser.add_argument("--validate-only", action="store_true")
    args = parser.parse_args()
    if not math.isfinite(args.time_limit) or args.time_limit != 3600.0:
        parser.error("--time-limit must be 3600 seconds")
    return args


def main():
    args = parse_args()
    deadline = START_TIME + args.time_limit
    instance_id = None
    result = make_base_result(instance_id)
    model = None

    try:
        ensure_construction_budget(deadline, "instance loading")
        with open(args.instance, "r", encoding="utf-8") as handle:
            input_data = json.load(handle, parse_float=Decimal)

        # The instance identifier is read only from the mandatory nested contract path.
        if isinstance(input_data, dict) and isinstance(input_data.get("metadata"), dict):
            if "instance_id" in input_data["metadata"]:
                instance_id = input_data["metadata"]["instance_id"]
                result["instance_id"] = instance_id

        instance = validate_instance(input_data)
        instance_id = instance["instance_id"]
        result["instance_id"] = instance_id
        ensure_construction_budget(deadline, "validated instance processing")

        model, variable_data, capacity_cut_count = build_model(instance, deadline)
        result["solver_metadata"]["model_statistics"] = model_statistics(
            model, capacity_cut_count
        )

        if args.validate_only:
            result["status"] = "VALIDATED"
            result["objective_value"] = None
            result["variables"] = {}
            result["mip_gap"] = None
            result["error"] = None
            add_numerical_warnings(result["solver_metadata"], model)
            write_result(args.output, result)
            return 0

        raw_status = optimize_with_diagnostics(model, result["solver_metadata"], deadline)
        result["solver_metadata"]["raw_status"] = raw_status
        result["status"] = status_name(raw_status)

        sol_count = int(model.SolCount)
        if sol_count > 0:
            result["solver_metadata"]["sol_count"] = sol_count
            result["solver_metadata"]["constr_vio"] = safe_attr(model, "ConstrVio")
            result["solver_metadata"]["bound_vio"] = safe_attr(model, "BoundVio")
            result["solver_metadata"]["int_vio"] = safe_attr(model, "IntVio")
            objective = safe_attr(model, "ObjVal")
            result["objective_value"] = objective
            result["variables"] = collect_solution(variable_data)
            result['validation']=_validation.audit_gurobi_model(model)
            result['decision_values']={v.VarName:v.X for v in model.getVars()}
            if not result['validation']['passed']:result['status']='validation_failed' 
            mip_gap = safe_attr(model, "MIPGap")
            result["mip_gap"] = mip_gap
        else:
            result["objective_value"] = None
            result["variables"] = {}
            result["mip_gap"] = None

        if raw_status == GRB.INFEASIBLE:
            collect_iis(model, result["solver_metadata"], deadline)
        elif raw_status == GRB.UNBOUNDED:
            collect_unbounded_ray(model, result["solver_metadata"], deadline)

        add_numerical_warnings(result["solver_metadata"], model)
        result["error"] = None

    except Exception:
        result["status"] = "ERROR"
        result["objective_value"] = None
        result["variables"] = {}
        result["mip_gap"] = None
        result["error"] = traceback.format_exc()
        if model is not None:
            raw = safe_attr(model, "Status")
            if isinstance(raw, int):
                result["solver_metadata"]["raw_status"] = raw
            try:
                add_numerical_warnings(result["solver_metadata"], model)
            except Exception:
                pass

    try:
        write_result(args.output, result)
    except Exception:
        # If normal serialization fails, make one final best effort with a minimal contract-preserving error result.
        fallback = make_base_result(instance_id)
        fallback["error"] = result.get("error") or traceback.format_exc()
        fallback["solver_metadata"]["raw_status"] = result.get("solver_metadata", {}).get("raw_status")
        write_result(args.output, fallback)
        return 1
    return 0 if result["status"] != "ERROR" else 1



def _audit_model(model):
    if model.SolCount == 0: return None
    violations=[]
    for c in model.getConstrs():
        lhs=model.getRow(c).getValue()
        violations.append(abs(lhs-c.RHS) if c.Sense=='=' else max(0.0,lhs-c.RHS) if c.Sense=='<' else max(0.0,c.RHS-lhs))
    for v in model.getVars():
        violations.extend([max(0.0,v.LB-v.X),max(0.0,v.X-v.UB)])
        if v.VType in (GRB.BINARY,GRB.INTEGER):violations.append(abs(v.X-round(v.X)))
    objective=model.getObjective().getValue();err=abs(objective-model.ObjVal);maximum=max(violations,default=0.0)
    return {'passed':maximum<=1e-5 and err<=1e-5,'max_constraint_domain_violation':maximum,'objective_error':err,'recomputed_objective':objective,'checked_rows':model.NumConstrs,'checked_variables':model.NumVars,'decisions':{v.VarName:v.X for v in model.getVars()}}

def solve(data):
    if "risk_grid" in data:
        from risk_terms import solve_risk_grid
        return solve_risk_grid(data)
    global START_TIME
    START_TIME = time.monotonic()
    deadline = START_TIME + 3600.0
    instance = validate_instance(data)
    model, variables, cut_count = build_model(instance, deadline)
    result = make_base_result(instance['instance_id'])
    result['solver_metadata']['model_statistics'] = model_statistics(model,cut_count)
    code = optimize_with_diagnostics(model,result['solver_metadata'],deadline)
    result['status'] = status_name(code)
    result['best_bound'] = safe_attr(model,'ObjBound')
    result['solver_metadata']['raw_status'] = int(code)
    if model.SolCount:
        result['objective_value'] = float(model.ObjVal)
        result['mip_gap'] = safe_attr(model,'MIPGap')
        result['variables'] = collect_solution(variables)
        result['validation'] = _validation.audit_gurobi_model(model)
        result['decision_values']={v.VarName:v.X for v in model.getVars()}
        max_error = max(abs(variables['u'][key].X - max(variables['w'][key].X,0.0)) for key in variables['w'])
        result['validation']['max_general_constraint_error'] = max_error
        result['validation']['passed'] = result['validation']['passed'] and max_error <= 1e-5
        if not result['validation']['passed']:result['status']='validation_failed'
    result['runtime_seconds'] = time.monotonic()-START_TIME
    result['error'] = None
    return result


if __name__ == "__main__":
    sys.exit(main())
