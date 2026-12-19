import argparse
import json
import math
import os
import sys
import time

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def fail(msg):
    raise ValueError(msg)


def finite(v, name):
    if not isinstance(v, (int, float)) or isinstance(v, bool) or not math.isfinite(float(v)):
        fail(f"{name} must contain finite real numbers")
    return float(v)


def path(data, field):
    cur = data
    for part in field.split('.'):
        if not isinstance(cur, dict) or part not in cur:
            fail(f"missing required field: {field}")
        cur = cur[part]
    return cur


def validate_instance(data):
    iid = path(data, "metadata.instance_id")
    if not isinstance(iid, str):
        fail("metadata.instance_id must be a string")
    n = path(data, "n")
    m = path(data, "m")
    d = path(data, "d")
    for name, v in (("n", n), ("m", m), ("d", d)):
        if not isinstance(v, int) or isinstance(v, bool) or v <= 0:
            fail(f"{name} must be a positive integer")
    if not isinstance(path(data, "metadata.size"), str):
        fail("metadata.size must be a string")
    if not isinstance(path(data, "metadata.scale"), int) or path(data, "metadata.scale") < 1:
        fail("metadata.scale must be a positive integer")
    if not isinstance(path(data, "metadata.seed"), int):
        fail("metadata.seed must be an integer")
    if not isinstance(path(data, "metadata.generator"), str):
        fail("metadata.generator must be a string")

    Braw = path(data, "bilinear_terms")
    Qraw = path(data, "quadratic_indices")
    if not isinstance(Braw, list):
        fail("bilinear_terms must be an array")
    if not isinstance(Qraw, list):
        fail("quadratic_indices must be an array")
    B = []
    seen = set()
    for z in Braw:
        if not isinstance(z, (list, tuple)) or len(z) != 2:
            fail("each bilinear_terms entry must be a pair")
        i, j = z
        if not all(isinstance(t, int) and not isinstance(t, bool) for t in (i, j)) or not (1 <= i < j <= n):
            fail("bilinear_terms contains an invalid pair")
        if (i, j) in seen:
            fail("bilinear_terms contains duplicates")
        seen.add((i, j)); B.append((i, j))
    Q = []
    for z in Qraw:
        if not isinstance(z, int) or isinstance(z, bool) or not (1 <= z <= n):
            fail("quadratic_indices contains an invalid index")
        if z in Q:
            fail("quadratic_indices contains duplicates")
        Q.append(z)
    nc = set(Q)
    for i, j in B:
        nc.add(i); nc.add(j)
    if "nc_indices" in data:
        supplied = data["nc_indices"]
        if not isinstance(supplied, list) or set(supplied) != nc or len(supplied) != len(nc):
            fail("nc_indices does not equal the derived nonconvex-variable set")
    bp = path(data, "breakpoints")
    if isinstance(bp, dict):
        getbp = lambda i: bp[str(i)] if str(i) in bp else bp[i] if i in bp else None
    elif isinstance(bp, list):
        getbp = lambda i: bp[i - 1] if i - 1 < len(bp) else None
    else:
        fail("breakpoints must be an object keyed by index or an array")
    P = {}
    for i in sorted(nc):
        a = getbp(i)
        if not isinstance(a, list) or len(a) != d + 2:
            fail(f"breakpoints[{i}] must have length d+2")
        P[i] = [finite(v, f"breakpoints[{i}]") for v in a]
        if P[i][0] != 0.0 or P[i][-1] != 1.0 or any(P[i][t] > P[i][t + 1] for t in range(d + 1)):
            fail(f"breakpoints[{i}] must satisfy 0=P1<=...<=P(d+2)=1")

    Q0 = path(data, "objective_quadratic")
    Qc = path(data, "constraint_quadratic")
    r0 = path(data, "objective_linear")
    rc = path(data, "constraint_linear")
    b = path(data, "constraint_rhs")
    def matrix(A, shape, name):
        if not isinstance(A, list) or len(A) != shape[0]: fail(f"{name} has invalid dimensions")
        out = []
        for i, row in enumerate(A):
            if not isinstance(row, list) or len(row) != shape[1]: fail(f"{name} has invalid dimensions")
            out.append([finite(v, name) for v in row])
        return out
    Q0 = matrix(Q0, (n, n), "objective_quadratic")
    Qc = matrix(Qc, (m, n * n), "constraint_quadratic")
    Qc = [[row[i * n:(i + 1) * n] for i in range(n)] for row in Qc]
    for name, A in (("objective_quadratic", Q0), ("constraint_quadratic", Qc)):
        mats = [A] if name.startswith("objective") else A
        for M in mats:
            for i in range(n):
                for j in range(n):
                    if M[i][j] != M[j][i]: fail(f"{name} must be symmetric")
    if not isinstance(r0, list) or len(r0) != n: fail("objective_linear has invalid dimensions")
    r0 = [finite(v, "objective_linear") for v in r0]
    if not isinstance(rc, list) or len(rc) != m: fail("constraint_linear has invalid dimensions")
    rc = [[finite(v, "constraint_linear") for v in row] for row in rc]
    if any(len(row) != n for row in rc): fail("constraint_linear has invalid dimensions")
    if not isinstance(b, list) or len(b) != m: fail("constraint_rhs has invalid dimensions")
    b = [finite(v, "constraint_rhs") for v in b]
    return iid, n, m, d, B, Q, nc, P, Q0, Qc, r0, rc, b


def status_name(code):
    names = {getattr(GRB, x): x for x in ("LOADED", "OPTIMAL", "INFEASIBLE", "INF_OR_UNBD", "UNBOUNDED", "CUTOFF", "ITERATION_LIMIT", "NODE_LIMIT", "TIME_LIMIT", "SOLUTION_LIMIT", "INTERRUPTED", "NUMERIC", "SUBOPTIMAL", "INPROGRESS", "USER_OBJ_LIMIT") if hasattr(GRB, x)}
    return names.get(code, f"STATUS_{code}")


def remaining(deadline):
    return max(0.0, deadline - time.monotonic())


def build(data):
    iid, n, m, d, B, Q, nc, P, Q0, Qc, r0, rc, rhs = validate_instance(data)
    model = gp.Model("PMR")
    model.Params.Threads = 2
    x = {i: model.addVar(lb=0.0, ub=1.0, name=f"x[{i}]") for i in range(1, n + 1)}
    W = {(i, j): model.addVar(lb=-GRB.INFINITY, name=f"W[{i},{j}]") for i in range(1, n + 1) for j in range(i, n + 1)}
    Y = {(i, l): model.addVar(vtype=GRB.BINARY, name=f"Y[{i},{l}]") for i in nc for l in range(1, d + 2)}
    Lp = {(i, j, k, l): model.addVar(lb=0.0, name=f"Lambda[{i},{j},{k},{l}]") for i, j in B for k in range(1, d + 3) for l in range(1, d + 3)}
    Lq = {(k, l): model.addVar(lb=0.0, name=f"LambdaDiag[{k},{l}]") for k in Q for l in range(1, d + 3)}
    ww = lambda i, j: W[(i, j)] if i <= j else W[(j, i)]
    obj = gp.quicksum(r0[i - 1] * x[i] for i in range(1, n + 1)) + gp.quicksum(Q0[i - 1][i - 1] * W[(i, i)] for i in range(1, n + 1)) + 2 * gp.quicksum(Q0[i - 1][j - 1] * W[(i, j)] for i in range(1, n + 1) for j in range(i + 1, n + 1))
    model.setObjective(obj, GRB.MINIMIZE)
    for t in range(1, m + 1):
        e = gp.quicksum(rc[t - 1][j - 1] * x[j] for j in range(1, n + 1)) + gp.quicksum(Qc[t - 1][i - 1][i - 1] * W[(i, i)] for i in range(1, n + 1)) + 2 * gp.quicksum(Qc[t - 1][i - 1][j - 1] * W[(i, j)] for i in range(1, n + 1) for j in range(i + 1, n + 1))
        model.addConstr(e <= rhs[t - 1], name=f"base_quadratic_inequality[{t}]")
    for i, j in B:
        z = lambda k, l: Lp[i, j, k, l]
        model.addConstr(x[i] == gp.quicksum(z(k, l) * P[i][l - 1] for k in range(1, d + 3) for l in range(1, d + 3)), name=f"pair_x_i_link[{i},{j}]")
        model.addConstr(x[j] == gp.quicksum(z(k, l) * P[j][k - 1] for k in range(1, d + 3) for l in range(1, d + 3)), name=f"pair_x_j_link[{i},{j}]")
        model.addConstr(W[i, j] == gp.quicksum(z(k, l) * P[i][l - 1] * P[j][k - 1] for k in range(1, d + 3) for l in range(1, d + 3)), name=f"pair_product_link[{i},{j}]")
        model.addConstr(gp.quicksum(z(k, l) for k in range(1, d + 3) for l in range(1, d + 3)) == 1, name=f"pair_lambda_normalization[{i},{j}]")
        model.addConstr(gp.quicksum(z(k, 1) for k in range(1, d + 3)) <= Y[i, 1], name=f"pair_i_left_endpoint[{i},{j}]")
        model.addConstr(gp.quicksum(z(k, d + 2) for k in range(1, d + 3)) <= Y[i, d + 1], name=f"pair_i_right_endpoint[{i},{j}]")
        for l in range(1, d + 1): model.addConstr(gp.quicksum(z(k, l + 1) for k in range(1, d + 3)) <= Y[i, l] + Y[i, l + 1], name=f"pair_i_interior[{i},{j},{l}]")
        model.addConstr(gp.quicksum(z(1, l) for l in range(1, d + 3)) <= Y[j, 1], name=f"pair_j_left_endpoint[{i},{j}]")
        model.addConstr(gp.quicksum(z(d + 2, l) for l in range(1, d + 3)) <= Y[j, d + 1], name=f"pair_j_right_endpoint[{i},{j}]")
        for k in range(1, d + 1): model.addConstr(gp.quicksum(z(k + 1, l) for l in range(1, d + 3)) <= Y[j, k] + Y[j, k + 1], name=f"pair_j_interior[{i},{j},{k}]")
    for k in Q:
        z = lambda l: Lq[k, l]
        model.addConstr(gp.quicksum(z(l) for l in range(1, d + 3)) == 1, name=f"diagonal_lambda_normalization[{k}]")
        model.addConstr(x[k] == gp.quicksum(z(l) * P[k][l - 1] for l in range(1, d + 3)), name=f"diagonal_x_link[{k}]")
        model.addConstr(W[k, k] <= gp.quicksum(z(l) * P[k][l - 1] ** 2 for l in range(1, d + 3)), name=f"diagonal_upper_bound[{k}]")
        model.addConstr(gp.quicksum(Y[k, l] * P[k][l - 1] for l in range(1, d + 2)) <= x[k], name=f"diagonal_selected_interval_lb[{k}]")
        model.addConstr(x[k] <= gp.quicksum(Y[k, l] * P[k][l] for l in range(1, d + 2)), name=f"diagonal_selected_interval_ub[{k}]")
        model.addConstr(gp.quicksum(Y[k, l] for l in range(1, d + 2)) == 1, name=f"diagonal_partition_normalization[{k}]")
        model.addQConstr(W[k, k] >= x[k] * x[k], name=f"diagonal_lower_bound[{k}]")
        model.addConstr(z(1) <= Y[k, 1], name=f"diagonal_left_endpoint[{k}]")
        model.addConstr(z(d + 2) <= Y[k, d + 1], name=f"diagonal_right_endpoint[{k}]")
        for l in range(1, d + 1): model.addConstr(z(l + 1) <= Y[k, l] + Y[k, l + 1], name=f"diagonal_interior[{k},{l}]")
    for i in nc: model.addConstr(gp.quicksum(Y[i, l] for l in range(1, d + 2)) == 1, name=f"shared_partition_one_hot[{i}]")
    model.update()
    return iid, model, x, W, Y, Lp, Lq


def coefficients(model):
    vals = []
    for v in model.getVars():
        vals.append(abs(float(v.Obj)))
    for c in model.getConstrs():
        row = model.getRow(c)
        for p in range(row.size()): vals.append(abs(float(row.getCoeff(p))))
    vals = [v for v in vals if math.isfinite(v)]
    return {"nonzero_abs_min": min((v for v in vals if v > 0), default=None), "abs_max": max(vals, default=None), "nonzero_count": sum(v > 0 for v in vals)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--instance", required=True)
    ap.add_argument("--output", required=True)
    ap.add_argument("--time-limit", required=True, type=float)
    ap.add_argument("--validate-only", action="store_true")
    args = ap.parse_args()
    start = time.monotonic(); deadline = start + max(0.0, args.time_limit)
    data = None; iid = None
    out = {"instance_id": None, "status": "ERROR", "objective_value": None, "variables": {}, "runtime_seconds": None, "mip_gap": None, "solver_metadata": {}, "error": None}
    try:
        with open(args.instance, "r", encoding="utf-8") as f: data = json.load(f)
        iid = data["metadata"]["instance_id"]; out["instance_id"] = iid
        if 'quadratic_chain' in data:
            from quadratic_chain import solve_quadratic_chain
            ans=solve_quadratic_chain(data,max(0.,deadline-time.monotonic()),args.validate_only)
            with open(args.output,"w",encoding="utf8") as stream:json.dump(ans,stream,allow_nan=False,separators=(',',':'))
            return
        iid, model, x, W, Y, Lp, Lq = build(data)
        meta = {"coefficient_statistics": coefficients(model), "status_rechecks": [], "diagnostics_skipped_due_to_budget": []}
        if args.validate_only:
            out.update(status="VALIDATED", solver_metadata=meta, runtime_seconds=time.monotonic() - start)
        else:
            model.Params.TimeLimit = max(0.0, args.time_limit)
            model.Params.InfUnbdInfo = 1
            checked_optimize(model,)
            code = model.Status; name = status_name(code)
            if code == GRB.INF_OR_UNBD and remaining(deadline) > 0.05:
                meta["initial_status"] = name
                model.Params.DualReductions = 0; model.Params.TimeLimit = remaining(deadline); model.reset(); checked_optimize(model,)
                meta["status_rechecks"].append({"parameter_changes": {"DualReductions": 0}, "raw_status": model.Status, "status": status_name(model.Status), "incumbent_found": model.SolCount > 0})
            elif code == GRB.INF_OR_UNBD:
                meta["initial_status"] = name; meta["diagnostics_skipped_due_to_budget"].append("INF_OR_UNBD recheck")
            code = model.Status; out["status"] = status_name(code)
            if model.SolCount > 0:
                out["objective_value"] = float(model.ObjVal)
                out["validation"] = model._full_constraint_validation
                out["variables"] = {v.VarName: float(v.X) for v in model.getVars()}
                meta["sol_count"] = model.SolCount
                for key, attr in (("constr_vio", "ConstrVio"), ("bound_vio", "BoundVio"), ("int_vio", "IntVio")):
                    try: meta[key] = float(model.getAttr(attr))
                    except Exception: pass
            try: out["mip_gap"] = float(model.MIPGap) if model.SolCount > 0 else None
            except Exception: pass
            if code == GRB.INFEASIBLE and remaining(deadline) > 0.05:
                model.Params.TimeLimit = remaining(deadline); model.computeIIS(); meta["iis_constraints"] = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
            elif code == GRB.INFEASIBLE: meta["diagnostics_skipped_due_to_budget"].append("IIS")
            out["solver_metadata"] = meta
        out["runtime_seconds"] = time.monotonic() - start
    except Exception as e:
        out["instance_id"] = iid; out["error"] = str(e); out["runtime_seconds"] = time.monotonic() - start
    try:
        with open(args.output, "w", encoding="utf-8") as f: json.dump(out, f, allow_nan=False)
    except Exception as e:
        print(f"failed to write output: {e}", file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
