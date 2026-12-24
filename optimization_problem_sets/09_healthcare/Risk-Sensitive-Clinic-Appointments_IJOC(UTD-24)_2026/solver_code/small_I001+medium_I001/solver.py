from __future__ import annotations
#!/usr/bin/env python3
import argparse
import json
import math
import os
import sys
import time

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

STATUS_NAMES = {
    GRB.LOADED: "LOADED",
    GRB.OPTIMAL: "OPTIMAL",
    GRB.INFEASIBLE: "INFEASIBLE",
    GRB.INF_OR_UNBD: "INF_OR_UNBD",
    GRB.UNBOUNDED: "UNBOUNDED",
    GRB.CUTOFF: "CUTOFF",
    GRB.ITERATION_LIMIT: "ITERATION_LIMIT",
    GRB.NODE_LIMIT: "NODE_LIMIT",
    GRB.TIME_LIMIT: "TIME_LIMIT",
    GRB.SOLUTION_LIMIT: "SOLUTION_LIMIT",
    GRB.INTERRUPTED: "INTERRUPTED",
    GRB.NUMERIC: "NUMERIC",
    GRB.SUBOPTIMAL: "SUBOPTIMAL",
    GRB.INPROGRESS: "INPROGRESS",
    GRB.USER_OBJ_LIMIT: "USER_OBJ_LIMIT",
}

def status_name(code):
    return STATUS_NAMES.get(code, f"STATUS_{code}")

def fail(message):
    raise ValueError(message)

def require(data, path):
    cur = data
    for part in path.split("."):
        if not isinstance(cur, dict) or part not in cur:
            fail(f"Missing required field '{path}'")
        cur = cur[part]
    return cur

def integer(value, name):
    if isinstance(value, bool) or not isinstance(value, int):
        fail(f"Field '{name}' must be an integer")
    return value

def real(value, name):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        fail(f"Field '{name}' must be a number")
    value = float(value)
    if not math.isfinite(value):
        fail(f"Field '{name}' must be finite")
    return value

def validate_instance(data):
    I = integer(require(data, "I"), "I")
    J = integer(require(data, "J"), "J")
    N = integer(require(data, "N"), "N")
    T = integer(require(data, "T"), "T")
    if I < 1:
        fail("I must be a positive integer")
    if J <= 0 or N <= 0 or T <= 0:
        fail("J, N, and T must be positive")

    counts = require(data, "I_j")
    if not isinstance(counts, list) or len(counts) != J:
        fail(f"I_j must be an array of length J={J}")
    counts = [integer(v, f"I_j[{j}]") for j, v in enumerate(counts)]
    if any(v <= 0 for v in counts):
        fail("Every I_j must be a positive integer")
    if sum(counts) != I:
        fail("sum(I_j) must equal I")

    beta = real(require(data, "beta"), "beta")
    varphi = real(require(data, "varphi"), "varphi")
    p = real(require(data, "p"), "p")
    if not (0.0 < beta <= 1.0):
        fail("beta must satisfy 0<beta<=1")
    if varphi < 0.0:
        fail("varphi must be nonnegative")
    if p < 1.0:
        fail("p must satisfy p>=1")

    tau = require(data, "tau")
    if not isinstance(tau, list) or len(tau) != J:
        fail(f"tau must be an array of length J={J}")
    tau = [real(v, f"tau[{j}]") for j, v in enumerate(tau)]

    z = require(data, "z")
    if not isinstance(z, list) or len(z) != I:
        fail(f"z must have first dimension I={I}")
    for l in range(I):
        if not isinstance(z[l], list) or len(z[l]) != N:
            fail(f"z[{l}] must have second dimension N={N}")
        for n in range(N):
            if not isinstance(z[l][n], list) or len(z[l][n]) != J:
                fail(f"z[{l}][{n}] must have third dimension J={J}")
            for j in range(J):
                value = real(z[l][n][j], f"z[{l}][{n}][{j}]")

    return I, J, N, counts, T, beta, varphi, p, tau, z

def build_model(data):
    I, J, N, counts, T, beta, varphi, p, tau, z = validate_instance(data)
    model = gp.Model("explicit_auxiliary_variable_reformulation")
    model.Params.Threads = 2
    model.Params.MIPGap = 0
    x = {(i, j): model.addVar(vtype=GRB.BINARY, name=f"x_{i+1}_{j+1}")
         for i in range(I) for j in range(J)}
    y = {i: model.addVar(vtype=GRB.INTEGER, lb=0.0, ub=T, name=f"y_{i+1}")
         for i in range(I)}
    eta = {i: model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY, name=f"eta_{i}")
           for i in [0] + list(range(1, I))}
    gamma = {(i, n): model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY,
                                   name=f"gamma_{i}_{n+1}")
             for i in [0] + list(range(1, I)) for n in range(N)}
    model.update()

    a = 1.0 - 1.0 / beta
    b = 1.0 / (N * beta)
    for i in range(1, I):
        lhs = a * eta[i] - y[i] + gp.quicksum(b * gamma[i, n] for n in range(N))
        rhs = gp.quicksum(tau[j] * x[i, j] for j in range(J)) - (varphi / beta) * ((i + 1 - 1) ** ((p - 1.0) / p))
        model.addConstr(lhs <= rhs, name=f"delay_cvar_limit_{i+1}")

    for i in range(1, I):
        for n in range(N):
            for t in range(i):
                expr = y[t] + gp.quicksum(z[l][n][j] * x[l, j]
                                            for l in range(t, i) for j in range(J))
                model.addConstr(gamma[i, n] >= expr,
                                name=f"delay_scenario_{i+1}_{n+1}_{t+1}")
            model.addConstr(gamma[i, n] >= y[i],
                            name=f"appointment_scenario_{i+1}_{n+1}")

    for i in [0] + list(range(1, I)):
        for n in range(N):
            model.addConstr(gamma[i, n] >= eta[i],
                            name=f"threshold_scenario_{i}_{n+1}")

    for n in range(N):
        model.addConstr(gamma[0, n] >= T, name=f"overtime_horizon_{n+1}")
        for t in range(I):
            expr = y[t] + gp.quicksum(z[l][n][j] * x[l, j]
                                       for l in range(t, I) for j in range(J))
            model.addConstr(gamma[0, n] >= expr,
                            name=f"overtime_scenario_{n+1}_{t+1}")

    for i in range(I):
        model.addConstr(gp.quicksum(x[i, j] for j in range(J)) == 1,
                        name=f"sequencing_row_assignment_{i+1}")
    for j in range(J):
        model.addConstr(gp.quicksum(x[i, j] for i in range(I)) == counts[j],
                        name=f"patient_type_count_{j+1}")
    for i in range(I - 1):
        model.addConstr(y[i] <= y[i + 1], name=f"appointment_time_ordering_{i+1}")
    model.addConstr(y[I - 1] <= T, name="appointment_time_horizon_upper_bound")

    model.setObjective(a * eta[0] - T + gp.quicksum(b * gamma[0, n] for n in range(N)), GRB.MINIMIZE)
    model.update()
    return model, x, y, eta, gamma

def coefficient_stats(model):
    vals = []
    obj = []
    for v in model.getVars():
        if v.Obj != 0.0:
            obj.append(abs(v.Obj))
    for c in model.getConstrs():
        row = model.getRow(c)
        for k in range(row.size()):
            vals.append(abs(row.getCoeff(k)))
    def stats(a):
        return None if not a else {"min_abs": min(a), "max_abs": max(a), "count": len(a)}
    return {"num_vars": model.NumVars, "num_constraints": model.NumConstrs,
            "num_nonzeros": model.NumNZs, "matrix_coefficients": stats(vals),
            "objective_coefficients": stats(obj)}

def remaining(deadline):
    return max(0.0, deadline - time.monotonic())

def set_remaining_time(model, deadline):
    r = remaining(deadline)
    if r <= 0.0:
        return False
    model.Params.TimeLimit = r
    return True

def collect_solution(model, x, y, eta, gamma):
    if model.SolCount <= 0:
        return {}
    out = {"x": [[float(x[i, j].X) for j in range(len({j for _, j in x}))]
                   for i in range(len({i for i, _ in x}))],
           "y": [float(y[i].X) for i in sorted(y)],
           "eta": {str(i): float(eta[i].X) for i in sorted(eta)},
           "gamma": {str(i): [float(gamma[i, n].X) for n in range(model._N)]
                     for i in sorted(eta)}}
    return out

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--time-limit", required=True, type=float)
    parser.add_argument("--validate-only", action="store_true")
    args = parser.parse_args()
    if not math.isfinite(args.time_limit) or args.time_limit < 0:
        raise ValueError("--time-limit must be a finite nonnegative number")

    start = time.monotonic()
    deadline = start + args.time_limit
    data = None
    instance_id = None
    result = None
    try:
        with open(args.instance, "r", encoding="utf-8") as f:
            data = json.load(f)
        instance_id = data.get("metadata", {}).get("instance_id")
        model, x, y, eta, gamma = build_model(data)
        model._N = len({n for _, n in gamma})
        metadata = {"coefficient_statistics": coefficient_stats(model),
                    "status_rechecks": [], "diagnostics_skipped_due_to_budget": []}
        try:
            model.Params.InfUnbdInfo = 1
        except Exception:
            metadata["diagnostics_skipped_due_to_budget"].append("InfUnbdInfo unsupported")
        if args.validate_only:
            result = {"instance_id": instance_id, "status": "VALIDATED",
                      "objective_value": None, "variables": {},
                      "runtime_seconds": time.monotonic() - start, "mip_gap": None,
                      "solver_metadata": metadata, "error": None}
        else:
            if not set_remaining_time(model, deadline):
                model.Params.TimeLimit = 0.0
            checked_optimize(model,)
            initial = model.Status
            metadata["initial_status"] = status_name(initial)
            if initial == GRB.INF_OR_UNBD and remaining(deadline) > 0.0:
                model.Params.DualReductions = 0
                set_remaining_time(model, deadline)
                model.reset()
                checked_optimize(model,)
                metadata["status_rechecks"].append({"parameter_changes": {"DualReductions": 0},
                                                     "raw_status": model.Status,
                                                     "status": status_name(model.Status),
                                                     "incumbent_found": model.SolCount > 0})
            code = model.Status
            if code == GRB.INFEASIBLE and remaining(deadline) > 0.0:
                try:
                    set_remaining_time(model, deadline)
                    model.computeIIS()
                    metadata["iis_constraints"] = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
                except Exception as exc:
                    metadata["iis_error"] = str(exc)
            elif code == GRB.INFEASIBLE:
                metadata["diagnostics_skipped_due_to_budget"].append("IIS")
            if model.SolCount > 0:
                metadata["complete_constraint_validation"] = model._full_constraint_validation
                metadata["sol_count"] = model.SolCount
                for attr, key in (("ConstrVio", "constr_vio"), ("BoundVio", "bound_vio"),
                                  ("IntVio", "int_vio")):
                    try:
                        metadata[key] = float(getattr(model, attr))
                    except Exception:
                        pass
            result = {"instance_id": instance_id, "status": status_name(code),
                      "objective_value": float(model.ObjVal) if model.SolCount > 0 else None,
                      "variables": collect_solution(model, x, y, eta, gamma),
                      "runtime_seconds": time.monotonic() - start,
                      "mip_gap": float(model.MIPGap) if model.SolCount > 0 else None,
                      "solver_metadata": dict(metadata, raw_status=code), "error": None,
                      "validation": getattr(model,"_full_constraint_validation",None)}
    except Exception as exc:
        result = {"instance_id": instance_id, "status": "ERROR", "objective_value": None,
                  "variables": {}, "runtime_seconds": time.monotonic() - start,
                  "mip_gap": None, "solver_metadata": {}, "error": str(exc)}
    finally:
        if result is None:
            result = {"instance_id": instance_id, "status": "ERROR", "objective_value": None,
                      "variables": {}, "runtime_seconds": time.monotonic() - start,
                      "mip_gap": None, "solver_metadata": {}, "error": "solver failed without result"}
        with open(args.output, "w", encoding="utf-8") as f:
            json.dump(result, f, allow_nan=False)

if __name__ == "__main__":
    main()
