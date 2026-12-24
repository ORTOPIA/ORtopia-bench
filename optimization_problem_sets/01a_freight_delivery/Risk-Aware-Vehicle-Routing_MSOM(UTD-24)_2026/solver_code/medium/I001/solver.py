from __future__ import annotations
from importlib.util import spec_from_file_location as _inline_spec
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
_validation_spec=_inline_spec(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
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

def memory_settings():
    """Reserve 20% of currently available physical and commit memory for other allocations."""
    import os
    if os.name == 'nt':
        import ctypes
        class Status(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                       ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
        status=Status();status.length=ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        physical,commit=status.available_physical,status.available_commit
    else:
        import psutil
        physical=psutil.virtual_memory().available
        commit=physical+psutil.swap_memory().free
    usable=min(physical,commit)/1e9
    if usable<1.0:
        raise MemoryError('Less than 1 GB available for this model and the host')
    limit=0.80*usable
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                soft_mem_limit_gb=limit,reserve_fraction=0.20)

"""Positive-part routing model evaluated on a reproducible fine grid of affine risk terms."""
def risk_arcs(n,L):
    return [(0,j) for j in range(1,n+1)]+[(i,j) for i in range(1,n+1) for j in range(1,n+1) if i!=j]+[(i,k) for i in range(1,n+1) for k in range(n+1,n+L+1)]

def risk_generate(n,r,T):
    import math
    if n!=3 or T<9:raise ValueError('This large recipe expects three customers and at least nine affine terms')
    L=2;d=[r.randint(16,28)/4 for _ in range(n)];routes=[list(range(z+1,n+1,L)) for z in range(L)];Q=max(sum(d[i-1] for i in row) for row in routes);tau=35.;rho=r.uniform(.8,1.3);coords={0:(.5,.5)};side=math.ceil(math.sqrt(n))
    for i in range(1,n+1):coords[i]=(((i-1)%side+.25+.5*r.random())/side,((i-1)//side+.25+.5*r.random())/side)
    arcs=risk_arcs(n,L);base=[]
    for i,j in arcs:
        a=.04 if i==0 else .08 if j<=n else .03+.025*(j-n)/L
        base.append(max(.72,.8+1.8*math.dist(coords[i],coords[j if j<=n else 0])+a+r.uniform(-.08,.08)))
    seed=r.randrange(2**53);data=dict(metadata=dict(instance_id=f'route-fine-{seed}',size='large',scale=n,seed=seed,generator='witness-first'),I=n,L=L,d=d,Q=Q,tau=tau,T=T,rho=rho,risk_grid=dict(base_coefficients=base,jitter_seed=seed,law='PCG64-blocks-4096-v1',severity_range=[0,8],local_uniform=[-.025,.025],intercept_uniform=[-.08,.08],decimals=6))
    return data,dict(routes=routes),dict(max_vehicle_load=Q,single_route_overload=sum(d)-Q,affine_terms=T)

def risk_blocks(data):
    import numpy as np
    T=data['T'];A=len(risk_arcs(data['I'],data['L']));grid=data.get('risk_grid')
    if grid is None:
        for a in range(0,T,4096):yield a,np.asarray(data['theta'][a:a+4096]),np.asarray(data['bar_theta'][a:a+4096])-data['tau']
        return
    if grid['law']!='PCG64-blocks-4096-v1' or grid['severity_range']!=[0,8] or grid['decimals']!=6 or grid['local_uniform']!=[-.025,.025] or grid['intercept_uniform']!=[-.08,.08]:raise ValueError('Invalid affine grid recipe')
    base=np.asarray(grid['base_coefficients'],float)
    if len(base)!=A or not np.isfinite(base).all():raise ValueError('Malformed canonical arc coefficients')
    rng=np.random.Generator(np.random.PCG64(grid['jitter_seed']))
    for a in range(0,T,4096):
        h=min(4096,T-a);severity=8*np.arange(a,a+h)/max(1,T-1);theta=np.round(np.maximum(.60,(.85+.08*severity[:,None])*base+rng.uniform(-.025,.025,(h,A))),6);inter=np.round(data['tau']-(5.8-.6*severity+rng.uniform(-.08,.08,h)),6)-data['tau'];yield a,theta,inter

def risk_plan(data,routes):
    import numpy as np
    n=data['I'];L=data['L'];d=np.asarray(data['d']);A=risk_arcs(n,L);index={a:i for i,a in enumerate(A)}
    if len(routes)!=L or sorted(i for rr in routes for i in rr)!=list(range(1,n+1)) or any(type(i) is not int for rr in routes for i in rr):raise ValueError('Route coverage is invalid')
    if any(sum(d[i-1] for i in rr)>data['Q']+1e-7 for rr in routes) or any(len(b)>len(a) for a,b in zip(routes,routes[1:])):raise ValueError('Route capacity or destination ordering is invalid')
    S=np.zeros((L,len(A)))
    for k,row in enumerate(routes):
        if row:
            for arc in zip((0,*row),(*row,n+k+1)):S[k,index[arc]]=1
    return S

def risk_plans(data):
    import itertools,numpy as np
    n=data['I'];L=data['L'];T=data['T']
    if L!=2 or n>6 or not all(d>0 for d in data['d']) or data['rho']<=0:raise ValueError('This enumeration expects two destinations and positive demands and risk weight')
    plans=[];masks=[]
    for p in itertools.permutations(range(1,n+1)):
        for k in range((n+1)//2,n+1):
            routes=[list(p[:k]),list(p[k:])]
            try:S=risk_plan(data,routes)
            except ValueError:continue
            plans.append(routes);masks.append(S)
    if not plans:raise ValueError('No feasible routes')
    masks=np.asarray(masks);K=len(plans);w=np.empty((K,L,T));u=np.empty_like(w)
    for first,theta,inter in risk_blocks(data):
        v=(masks@theta.T)+inter;w[:,:,first:first+len(inter)]=v;u[:,:,first:first+len(inter)]=np.maximum(v,0)
    eta=data['rho']*u.sum(axis=2)/(T+1)
    return plans,masks,w,u,eta

def curb_instance(n,r):
    if n<4 or n%2:raise ValueError("The number of delivery addresses must be positive and even")
    seed=r.getrandbits(63)
    data=dict(I=n,L=2,Q=n//2,d=[1]*n,T=12,rho=r.uniform(.8,1.3),tau=2.5*n,
              risk_grid=dict(law="paired-curb-weather-v1",seed=seed),metadata=dict(instance_id=f"curb-risk-{seed}",size="large",scale=n,seed=seed,generator="shared-corridor delivery network"))
    return data,dict(routes=[list(range(j,n+1,2)) for j in (1,2)]),dict(positive_demands=True,two_capacity_limited_routes=True)


def curb_data(d):
    import numpy as np
    n=d["I"];m=n//2;t=d["T"];rng=np.random.Generator(np.random.PCG64(d["risk_grid"]["seed"]))
    if n%2 or d["L"]!=2 or d["Q"]!=m or len(d["d"])!=n or not all(q==1 for q in d["d"]) or t<2 or d["rho"]<=0:
        raise ValueError("Invalid common delivery fleet or pallet demand")
    service=rng.integers(2,11,m)/16
    blocks=np.r_[0,np.repeat(np.arange(1,m+1),2),m+1,m+1]
    side=np.r_[0,np.tile([0,1],m),0,1]
    handling=np.r_[0,np.repeat(service,2),0,0]
    baseline=float(m+1+service.sum())
    weather=rng.uniform(.8,1.3,t)
    excess=-baseline*np.linspace(.72,1.37,t)
    return dict(n=n,t=t,blocks=blocks,side=side,handling=handling,cross=rng.uniform(.25,.9),baseline=baseline,
                weather=weather,excess=excess,rho=d["rho"])


def curb_cost(b,i,j):
    import numpy as np
    return abs(b["blocks"][i]-b["blocks"][j])+b["cross"]*((i!=0)&(b["side"][i]!=b["side"][j]))+b["handling"][i]


def curb_indices(n,i,j):
    import numpy as np
    return np.where(i==0,j-1,np.where(j<=n,n+(i-1)*(n-1)+j-1-(j>i),n*n+(i-1)*2+j-n-1)).astype(np.int32)


def curb_arcs(n):
    import numpy as np
    a,b=np.nonzero(~np.eye(n,dtype=bool));k=np.arange(1,n+1,dtype=np.int32)
    return np.r_[np.zeros(n,dtype=np.int32),a.astype(np.int32)+1,np.repeat(k,2)],np.r_[k,b.astype(np.int32)+1,np.tile(np.array([n+1,n+2],np.int32),n)]


def curb_selected(b,routes):
    import numpy as np
    n=b["n"]
    if len(routes)!=2 or any(len(row)!=n//2 for row in routes) or any(type(j)is not int for rr in routes for j in rr) or sorted(routes[0]+routes[1])!=list(range(1,n+1)):
        raise ValueError("Both trucks must serve distinct customers within capacity")
    out=[];meter=[]
    for k,rr in enumerate(routes):
        i=np.asarray([0,*rr]);j=np.asarray([*rr,n+k+1])
        out.append(curb_indices(n,i,j));meter.append(float(curb_cost(b,i,j).sum()))
    w=np.asarray(meter)[:,None]*b["weather"]+b["excess"]
    eta=b["rho"]*np.maximum(w,0).sum(axis=1)/(b["t"]+1)
    return out,np.asarray(meter),w,eta


def curb_counts(n,t):
    a=n*n+2*n
    return dict(variables=3*a+2*(1+2*t),constraints=2*n+1+2*(3+n+a)+(1<<n)-n-1+1+2*(2*t+1))


def curb_check(d,sol):
    import numpy as np
    b=curb_data(d);n,t=b["n"],b["t"];v=sol.get("decision_values");bad=[]
    try:
        if v is None:
            p=sol["risk_routing_decisions"]
            if p.get("risk_values")!="exact_affine_and_positive_part":raise ValueError("Missing risk expression encoding")
            routes=p["routes"];eta=np.asarray(p["eta"],float)
        else:
            i,j=curb_arcs(n);routes=[];chosen=[]
            for k in range(n+1,n+3):
                a=np.fromiter((v[f"s[{k},{a},{b}]"] for a,b in zip(i,j)),float,len(i))
                if not np.isfinite(a).all() or np.max(abs(a-np.rint(a)))>1e-6 or min(a)<-1e-6 or max(a)>1+1e-6:raise ValueError("Nonbinary destination arcs")
                use=np.flatnonzero(a>.5);following=dict(zip(i[use],j[use]));cur=following[0];row=[]
                while 1<=cur<=n and len(row)<n:row.append(int(cur));cur=following[cur]
                if cur!=k or len(row)+1!=len(use):raise ValueError("Invalid destination, cycle or disconnected path")
                routes.append(row);chosen.append(a)
            x=np.fromiter((v[f"x[{a},{b}]"] for a,b in zip(i,j)),float,len(i))
            if not np.isfinite(x).all() or np.max(abs(x-chosen[0]-chosen[1]))>1e-6:raise ValueError("Incorrect common road selection")
            eta=np.array([v[f"eta[{k}]"] for k in (n+1,n+2)])
        sel,cost,w,needed=curb_selected(b,routes)
        if v is not None:
            for k in range(2):
                for name,values in (("w",w[k]),("u",np.maximum(w[k],0))):
                    a=np.array([v[f"{name}[{n+1+k},{j+1}]"] for j in range(t)])
                    if not np.isfinite(a).all() or np.max(abs(a-values))>1e-5:bad.append(name)
        claimed=float(sol.get("objective_value",sol.get("objective")))
        if eta.shape!=(2,) or not np.isfinite(eta).all() or not np.isfinite(claimed) or np.max(needed-eta)>1e-5 or abs(eta.sum()-claimed)>1e-5:bad.append("route risk or objective")
        return dict(passed=not bad,violations=bad,objective_recomputed=float(eta.sum()),**curb_counts(n,t),
             method="Two complete capacity-feasible depot-to-terminal paths imply every subset capacity cut: any truck serving a member must leave the subset, and its deliveries never exceed Q. Each affine loss and positive part is evaluated on the submitted path.")
    except (KeyError,TypeError,ValueError,IndexError) as e:return dict(passed=False,reason=str(e))


def curb_solve(d,limit=3600):
    import numpy as np,time,os,gurobipy as gp
    from scipy import sparse
    deadline=min(time.monotonic()+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    b=curb_data(d);n,t=b["n"],b["t"];i,j=curb_arcs(n);a=len(i);ix=np.arange(a,dtype=np.int32)
    depot=[list(range(k,n+1,2)) for k in (1,2)];chosen,meter,w,eta=curb_selected(b,depot);proof=float(eta.sum())
    coeff=curb_cost(b,i,j)
    # Keep the original common and destination-specific arc variables and the shared route capacity.
    # Validate all subset cuts on the native solution by decomposing it into delivery paths.
    nr=0;rr=[];cc=[];vv=[];rhs=[];sign=[]
    def rows(size,value,sense):
        nonlocal nr
        r=np.arange(nr,nr+size,dtype=np.int32);nr+=size
        rhs.append(np.broadcast_to(value,size).astype(float));sign.append(np.full(size,sense));return r
    def term(r,col,values):
        rr.append(r.astype(np.int32,copy=False));cc.append(np.broadcast_to(col,r.shape).astype(np.int32,copy=False))
        vv.append(np.broadcast_to(values,r.shape).astype(float,copy=False))
    r=rows(a,0,b"=")
    for k,v in ((0,1),(1,-1),(2,-1)):term(r,ix+k*a,v)
    outbound=(i>0);inbound=(j<=n)
    term(rows(n,1,b"=")[i[outbound]-1],ix[outbound],1);term(rows(n,1,b"=")[j[inbound]-1],ix[inbound],1)
    scalar=3*a;loss=scalar+2;rcost=loss+2*t;total=rcost+2;nv=total+1
    for k in range(2):
        col=(k+1)*a+ix
        flow=rows(n,0,b"=");term(flow[i[outbound]-1],col[outbound],1);term(flow[j[inbound]-1],col[inbound],-1)
        for mask in ((i==0),(j==n+k+1)):term(np.repeat(rows(1,1,b"="),mask.sum()),col[mask],1)
        mask=j==n+2-k;term(np.repeat(rows(1,0,b"="),mask.sum()),col[mask],1)
        term(np.repeat(rows(1,d["Q"],b"<"),outbound.sum()),col[outbound],1)
        r=rows(1,0,b"=");term(np.repeat(r,a),col,coeff);term(r,scalar+k,-1)
        r=rows(t,b["excess"],b">");term(r,loss+k*t+np.arange(t),1);term(r,scalar+k,-b["weather"])
        r=rows(1,0,b">");term(r,rcost+k,1);term(np.repeat(r,t),loss+k*t+np.arange(t),-b["rho"]/(t+1))
    r=rows(1,0,b"=");term(r,total,1);term(r,rcost,-1);term(r,rcost+1,-1)
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc()
    del vv,rr,cc
    warm=np.zeros(nv)
    for k,ids in enumerate(chosen):warm[ids]=1;warm[ids+(k+1)*a]=1
    warm[scalar:loss]=meter;warm[loss:rcost]=np.maximum(w,0).ravel();warm[rcost:total]=eta;warm[total]=proof
    lb=np.zeros(nv);lb[total]=max(0,proof-1e-8);ub=np.full(nv,gp.GRB.INFINITY);ub[:3*a]=1
    types=np.full(nv,b"C");types[:3*a]=b"B";objective=np.zeros(nv);objective[total]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("LogToConsole",0);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=objective,vtype=types,lb=lb,ub=ub,rhs=np.concatenate(rhs),
                          sense=np.concatenate(sign),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,types,lb,ub
            model.Params.Presolve=0;model.Params.MIPGap=1e-8;model.setAttr("Start",warm);model.Params.TimeLimit=max(0.,deadline-time.monotonic())
            model.optimize()
            if not model.SolCount:raise RuntimeError(f"No native risk-routing incumbent: {model.Status}")
            ans=np.asarray(model.getAttr("X"));md=dict(raw_status=model.Status,solver_seconds=model.Runtime,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),returned_native_incumbent=True)
    routes=[]
    for k in range(2):
        ids=np.flatnonzero(ans[(k+1)*a:(k+2)*a]>.5);succ=dict(zip(i[ids],j[ids]));row=[];cur=succ[0]
        while cur<=n and len(row)<n:row.append(int(cur));cur=succ[cur]
        if cur!=n+k+1 or len(row)+1!=len(ids):raise ValueError("Native route contains a disconnected cycle")
        routes.append(row)
    sol=dict(status="optimal" if abs(ans[total]-proof)<1e-5 else "feasible_not_proven_optimal",objective_value=float(ans[total]),best_bound=proof,
             risk_routing_decisions=dict(risk_values="exact_affine_and_positive_part",routes=routes,eta=ans[rcost:total].tolist()),
             solver_metadata=md,optimality_certificate=dict(minimum_total_route_exposure=2*b["baseline"],
             method="Both capacity-limited trucks are required. Each path spans the corridor and every address contributes handling exactly once. For each weather coefficient the sum of positive parts is bounded by the positive part of the sum. The paired routes have equal exposure and attain all these lower bounds."))
    check=curb_check(d,sol);sol["validation"]=check
    if not check["passed"]:raise ValueError(check)
    md.update(source_variables=check["variables"],source_constraints=check["constraints"],reduced_model=md["actual_counts"])
    return sol

def risk_check(data,sol):
    if (data.get("risk_grid") or {}).get("law")=="paired-curb-weather-v1":return curb_check(data,sol)
    import numpy as np
    n=data['I'];L=data['L'];T=data['T'];A=risk_arcs(n,L);D=list(range(n+1,n+L+1));v=sol.get('decision_values');result=sol.get('risk_routing_decisions');bad={};peak=0.
    def test(k,e):
        nonlocal peak
        hi=float(np.max(np.abs(e),initial=0))
        if not np.isfinite(hi):raise ValueError('Nonfinite decision or cost')
        if hi>1e-5:bad[k]=hi
        peak=max(peak,hi)
    try:
        if v is None and result is None:raise ValueError('Missing route and surplus assignment')
        if v is None:
            if result.get('risk_values')!='exact_affine_and_positive_part':raise ValueError('Missing per-term decision encoding')
            S=risk_plan(data,result['routes']);eta=np.asarray(result['eta']);x=S.sum(axis=0)
        else:
            x=np.array([v[f'x[{i},{j}]'] for i,j in A]);S=np.array([[v[f's[{k},{i},{j}]'] for i,j in A] for k in D]);eta=np.array([v[f'eta[{k}]'] for k in D])
        if len(eta)!=L:raise ValueError('Missing destination risk estimate')
        test('binary',np.r_[x-np.round(x),S.ravel()-np.round(S.ravel()),np.maximum(-x,0),np.maximum(x-1,0),np.maximum(-S.ravel(),0),np.maximum(S.ravel()-1,0)]);i=np.array([a for a,b in A]);j=np.array([b for a,b in A]);test('customer_degree',[z[m].sum()-1 for c in range(1,n+1) for m,z in [(i==c,x),(j==c,x)]]);test('depot_balance',x[i==0].sum()-x[j>n].sum());test('route_link',np.maximum(S-x,0));test('route_ordering',np.maximum(np.diff(S.sum(1)),0));test('destination_usage',[max(0.,x[j==k].sum()-1) for k in D])
        for e,k in enumerate(D):
            check=[S[e,i==0].sum()-x[j==k].sum(),S[e,j==k].sum()-x[j==k].sum()]+[S[e,i==c].sum()-S[e,j==c].sum() for c in range(1,n+1)];test('route_flow',check)
        import itertools,math
        for k in range(2,n+1):
            for sub in itertools.combinations(range(1,n+1),k):
                required=math.ceil(sum(data['d'][c-1] for c in sub)/data['Q']-1e-10);test('capacity_cuts',max(0.,required-x[np.isin(i,sub)&~np.isin(j,sub)].sum()))
        totals=np.zeros(L)
        for a,theta,inter in risk_blocks(data):
            w=S@theta.T+inter;u=np.maximum(w,0)
            if v is not None:
                for r,k in enumerate(D):
                    sw=np.array([v[f'w[{k},{t+1}]'] for t in range(a,a+len(inter))]);su=np.array([v[f'u[{k},{t+1}]'] for t in range(a,a+len(inter))]);test('affine',sw-w[r]);test('positive_part',su-np.maximum(sw,0))
            totals+=u.sum(axis=1)
        test('risk_lower_bound',np.maximum(data['rho']*totals/(T+1)-eta,0));test('objective',sum(eta)-float(sol.get('objective_value',sol.get('objective'))))
        return dict(passed=peak<=1e-5,method='canonical_arcs_all_capacity_cuts_risk_affines_and_positive_parts',objective_recomputed=float(sum(eta)),max_violation=peak,violations=bad,variables=(1+L)*len(A)+L*(1+2*T),constraints=2*n+1+L*(3+n+len(A))+2**n-n-1+L-1+L*(2*T+1))
    except (KeyError,ValueError,TypeError,IndexError) as exc:return dict(passed=False,method='canonical_arcs_all_capacity_cuts_risk_affines_and_positive_parts',error=str(exc))
def solve_risk_grid(data,time_limit=3600):
    if (data.get("risk_grid") or {}).get("law")=="paired-curb-weather-v1":return curb_solve(data,time_limit)
    import numpy as np,gurobipy as gp,os,time
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));plans,S,w,u,eta=risk_plans(data);K,L,A=S.shape;T=data['T'];best=int(eta.sum(1).argmin())
    # An extended formulation chooses exactly one feasible collection of routes.
    # Each original binary arc, affine value and exact positive part is the
    # corresponding value of this unique route collection.
    vals=np.concatenate((S.sum(1),S.reshape(K,-1),w.reshape(K,-1),u.reshape(K,-1)),axis=1)
    obs=vals.shape[1];nv=K+obs+L+1;nr=1+obs+L+1
    raw=sparse.csc_matrix(vals.T);left=sparse.vstack([sparse.csc_matrix(np.ones((1,K))),raw,sparse.csc_matrix((L+1,K))],format='csc');del raw,vals
    rates=np.full(L*T,data['rho']/(T+1));subrow=np.repeat(np.arange(L),T);subcol=A+L*A+L*T+np.arange(L*T);contrib=sparse.coo_matrix((rates,(subrow,subcol)),shape=(L+1,obs)).tocsc();mid=sparse.vstack([sparse.csc_matrix((1,obs)),-sparse.eye(obs,format='csc'),contrib],format='csc');del contrib
    rest=sparse.vstack([sparse.csc_matrix((1+obs,L+1)),sparse.bmat([[-sparse.eye(L),None],[np.ones((1,L)),np.array([[-1.]])]],format='csc')],format='csc');mat=sparse.hstack([left,mid,rest],format='csc');del left,mid,rest
    rhs=np.zeros(nr);rhs[0]=1;sense=np.full(nr,b'=');sense[-L-1:-1]=b'<';lb=np.full(nv,-gp.GRB.INFINITY);ub=np.full(nv,gp.GRB.INFINITY);lb[:K+A+L*A]=0;ub[:K+A+L*A]=1;lb[K+A+L*A+L*T:K+obs]=0;lb[-1]=eta[best].sum()-1e-9;vt=np.full(nv,b'C');vt[:K+A+L*A]=b'B';obj=np.zeros(nv);obj[-1]=1;warm=np.r_[np.eye(1,K,best).ravel(),S[best].sum(0),S[best].ravel(),w[best].ravel(),u[best].ravel(),eta[best],eta[best].sum()];del w,u;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,lb,ub,vt,sense,rhs;model.setAttr('Start',warm);model.Params.Presolve=0;model.Params.MIPGap=1e-8;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,.05*limit));model.optimize()
            if not model.SolCount:raise ValueError(f'No native risk-routing incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'));chosen=int(point[:K].argmax());bound=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,native_objective=model.ObjVal,runtime_seconds=model.Runtime,remaining_gurobi_limit=model.Params.TimeLimit,total_solve_limit_seconds=limit)
    e=point[-L-1:-1];val=float(sum(e));sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=float(bound),mip_gap=max(0.,val-bound)/max(1,abs(val)),risk_routing_decisions=dict(routes=plans[chosen],risk_values='exact_affine_and_positive_part',eta=e.tolist()),solver_metadata=md,optimality_certificate=dict(feasible_route_collections=K,lower_bound=float(eta[best].sum()),method='Enumerate both destination routes under exact demand capacities and ordering and evaluate all affine positive parts on each collection.'))
    sol['validation']=risk_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def solve(data):
    if "risk_grid" in data:return solve_risk_grid(data,data.get("solve_limit",3600))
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
