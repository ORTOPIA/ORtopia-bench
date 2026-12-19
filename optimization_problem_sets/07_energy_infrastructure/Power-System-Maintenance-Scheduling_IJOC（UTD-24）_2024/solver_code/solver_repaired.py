import argparse
import json
import math
import os
import sys
import time
from numbers import Real

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def fail(msg):
    raise ValueError(msg)


def finite_number(x, where):
    if isinstance(x, bool) or not isinstance(x, Real) or not math.isfinite(float(x)):
        fail(f"{where} must be a finite real number")
    return float(x)


def require(data, path):
    cur = data
    for p in path.split('.'):
        if not isinstance(cur, dict) or p not in cur:
            fail(f"Missing required field '{path}'")
        cur = cur[p]
    return cur


def validate_instance(data):
    metadata = require(data, "metadata")
    if not isinstance(metadata, dict):
        fail("metadata must be an object")
    instance_id = require(data, "metadata.instance_id")
    if not isinstance(instance_id, str):
        fail("metadata.instance_id must be a string")

    generators = require(data, "maintained_generators")
    lines = require(data, "maintained_lines")
    scenarios = require(data, "scenario_ids")
    if not isinstance(generators, list) or not all(isinstance(x, str) for x in generators):
        fail("maintained_generators must be an array of strings")
    if not isinstance(lines, list) or not all(isinstance(x, str) for x in lines):
        fail("maintained_lines must be an array of strings")
    if len(set(generators)) != len(generators):
        fail("maintained_generators must contain distinct identifiers")
    if len(set(lines)) != len(lines):
        fail("maintained_lines must contain distinct identifiers")
    if set(generators) & set(lines):
        fail("maintained_generators and maintained_lines must be disjoint")
    H = generators + lines
    if not isinstance(scenarios, list) or not scenarios or not all(isinstance(x, str) for x in scenarios):
        fail("scenario_ids must be a nonempty array of strings")
    if len(set(scenarios)) != len(scenarios):
        fail("scenario_ids must contain distinct identifiers")

    N = require(data, "planning_period_count")
    if isinstance(N, bool) or not isinstance(N, int) or N < 1:
        fail("planning_period_count must be an integer >= 1")
    alpha = finite_number(require(data, "risk_tolerance"), "risk_tolerance")
    if not 0.0 <= alpha <= 1.0:
        fail("risk_tolerance must lie in [0,1]")

    periods = list(range(1, N + 2))
    coords = [(h, t) for h in H for t in periods]
    coord_set = set(coords)
    d = len(coords)
    K = len(scenarios)

    weights = require(data, "scenario_weights")
    costs = require(data, "scenario_maintenance_costs")
    lbs = require(data, "scenario_recourse_lower_bounds")
    if not isinstance(weights, list) or len(weights) != K:
        fail("scenario_weights must have length |K|")
    weights = [finite_number(x, f"scenario_weights[{i}]") for i, x in enumerate(weights)]
    if any(x < 0 for x in weights) or not math.isclose(sum(weights), 1.0, rel_tol=0.0, abs_tol=1e-9):
        fail("scenario_weights must be nonnegative and sum to 1")
    if not isinstance(costs, list) or len(costs) != K:
        fail("scenario_maintenance_costs must have |K| rows")
    for k, row in enumerate(costs):
        if not isinstance(row, list) or len(row) != d:
            fail(f"scenario_maintenance_costs[{k}] must have length d={d}")
        costs[k] = [finite_number(x, f"scenario_maintenance_costs[{k}][{i}]") for i, x in enumerate(row)]
    if not isinstance(lbs, list) or len(lbs) != K:
        fail("scenario_recourse_lower_bounds must have length |K|")
    lbs = [finite_number(x, f"scenario_recourse_lower_bounds[{i}]") for i, x in enumerate(lbs)]

    def parse_schedule(obj, where):
        if not isinstance(obj, list) or len(obj) != len(H):
            fail(f"{where} must contain exactly |H'| coordinates")
        vals = []
        seen = set()
        for i, item in enumerate(obj):
            if not isinstance(item, dict) or set(item.keys()) != {"h", "t"}:
                fail(f"{where}[{i}] must be an object with exactly h and t")
            h, t = item["h"], item["t"]
            if h not in H or h in seen or isinstance(t, bool) or not isinstance(t, int) or t not in periods:
                fail(f"Invalid coordinate in {where}[{i}]")
            seen.add(h)
            vals.append((h, t))
        if seen != set(H):
            fail(f"{where} must contain exactly one coordinate for every component")
        lookup = dict(vals)
        return tuple((h, lookup[h]) for h in H)

    infeasible = require(data, "reliability_infeasible_schedules")
    if not isinstance(infeasible, list):
        fail("reliability_infeasible_schedules must be an array")
    F = []
    for i, s in enumerate(infeasible):
        q = parse_schedule(s, f"reliability_infeasible_schedules[{i}]")
        if q in F:
            fail("reliability_infeasible_schedules must not contain duplicates")
        F.append(q)
    Fset = set(F)

    covers = require(data, "accumulated_reliability_covers")
    supports = require(data, "accumulated_reliability_supports")
    if not isinstance(covers, list) or not isinstance(supports, list) or len(covers) != len(supports):
        fail("accumulated reliability covers and supports must be arrays of equal length")
    cover_tuples = []
    support_tuples = []
    for j, (cobj, sobj) in enumerate(zip(covers, supports)):
        c = parse_schedule(cobj, f"accumulated_reliability_covers[{j}]")
        if c not in Fset:
            fail(f"accumulated_reliability_covers[{j}] must belong to reliability_infeasible_schedules")
        if not isinstance(sobj, list):
            fail(f"accumulated_reliability_supports[{j}] must be an array")
        s = []
        for i, item in enumerate(sobj):
            if not isinstance(item, dict) or set(item.keys()) != {"h", "t"}:
                fail(f"Invalid coordinate in accumulated_reliability_supports[{j}][{i}]")
            h, t = item["h"], item["t"]
            if (h, t) not in coord_set:
                fail(f"Invalid coordinate in accumulated_reliability_supports[{j}][{i}]")
            s.append((h, t))
        if len(set(s)) != len(s):
            fail(f"accumulated_reliability_supports[{j}] contains duplicate coordinates")
        ct = dict(c)
        expected_original = set(c)
        expected_extended = {(h, t) for h in H for t in periods if t >= ct[h]}
        if set(s) not in (expected_original, expected_extended):
            fail(f"accumulated_reliability_supports[{j}] must equal C_j or E(C_j)")
        cover_tuples.append(c)
        support_tuples.append(tuple(s))

    A = require(data, "optimality_cut_assignment_coefficients")
    B = require(data, "optimality_cut_scenario_coefficients")
    b = require(data, "optimality_cut_rhs")
    if not isinstance(A, list) or not isinstance(B, list) or not isinstance(b, list):
        fail("optimality-cut coefficient fields must be arrays")
    m = len(A)
    if len(B) != m or len(b) != m:
        fail("optimality-cut arrays must have matching row counts")
    for r in range(m):
        if not isinstance(A[r], list) or len(A[r]) != d:
            fail(f"optimality_cut_assignment_coefficients[{r}] must have length d={d}")
        if not isinstance(B[r], list) or len(B[r]) != K:
            fail(f"optimality_cut_scenario_coefficients[{r}] must have length |K|")
        A[r] = [finite_number(x, f"A[{r}][{i}]") for i, x in enumerate(A[r])]
        B[r] = [finite_number(x, f"B[{r}][{i}]") for i, x in enumerate(B[r])]
        b[r] = finite_number(b[r], f"optimality_cut_rhs[{r}]")

    return dict(instance_id=instance_id, H=H, scenarios=scenarios, periods=periods,
                coords=coords, weights=weights, costs=costs, lbs=lbs, F=F,
                covers=cover_tuples, supports=support_tuples, A=A, B=B, rhs=b)


def build_model(p):
    model = gp.Model("cut_based_maintenance_master")
    model.Params.Threads = 2
    model.Params.MIPGap = 0
    v = {(h, t): model.addVar(vtype=GRB.BINARY, name=f"v[{h},{t}]") for h, t in p["coords"]}
    theta = {k: model.addVar(lb=p["lbs"][i], vtype=GRB.CONTINUOUS, name=f"theta[{k}]")
             for i, k in enumerate(p["scenarios"])}
    for h in p["H"]:
        model.addConstr(gp.quicksum(v[h, t] for t in p["periods"]) == 1, name=f"assignment[{h}]")
    for i, C in enumerate(p["F"]):
        model.addConstr(gp.quicksum(v[x] for x in C) <= len(p["H"]) - 1,
                        name=f"exact_reliability[{i}]")
    for j, D in enumerate(p["supports"]):
        model.addConstr(gp.quicksum(v[x] for x in D) <= len(p["H"]) - 1,
                        name=f"accumulated_cover[{j}]")
    for i, k in enumerate(p["scenarios"]):
        model.addConstr(theta[k] >= p["lbs"][i], name=f"lower_bound[{k}]")
    for r in range(len(p["A"])):
        lhs = gp.quicksum(p["B"][r][i] * theta[k] for i, k in enumerate(p["scenarios"]))
        rhs = p["rhs"][r] + gp.quicksum(p["A"][r][i] * v[x] for i, x in enumerate(p["coords"]))
        model.addConstr(lhs >= rhs, name=f"optimality_cut[{r}]")
    obj = gp.quicksum(p["weights"][i] *
                      (gp.quicksum(p["costs"][i][q] * v[x] for q, x in enumerate(p["coords"])) + theta[k])
                      for i, k in enumerate(p["scenarios"]))
    model.setObjective(obj, GRB.MINIMIZE)
    model.update()
    return model, v, theta


def status_name(code):
    names = {GRB.OPTIMAL: "OPTIMAL", GRB.INFEASIBLE: "INFEASIBLE", GRB.UNBOUNDED: "UNBOUNDED",
             GRB.INF_OR_UNBD: "INF_OR_UNBD", GRB.TIME_LIMIT: "TIME_LIMIT", GRB.NUMERIC: "NUMERIC",
             GRB.SUBOPTIMAL: "SUBOPTIMAL", GRB.INTERRUPTED: "INTERRUPTED", GRB.SOLUTION_LIMIT: "SOLUTION_LIMIT"}
    return names.get(code, f"STATUS_{code}")


def write_result(path, result):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2, allow_nan=False)


"""Independent evaluation of exported model rows at the returned point."""
import math

def check_model(m):
    violations=[];max_relative=0.;max_absolute=0.;counts={'linear':0,'quadratic':0,'general':0,'domain':0}
    def assess(lhs,rhs,sense,name):
        nonlocal max_relative,max_absolute
        v=max(0.,lhs-rhs) if sense=='<' else max(0.,rhs-lhs) if sense=='>' else abs(lhs-rhs)
        rel=v/(1+abs(lhs)+abs(rhs));max_relative=max(max_relative,rel);max_absolute=max(max_absolute,v)
        if not math.isfinite(lhs) or rel>1e-6:violations.append({'name':name,'lhs':lhs,'rhs':rhs,'violation':v})
    def linear(e):return e.getConstant()+sum(e.getCoeff(i)*e.getVar(i).X for i in range(e.size()))
    def quadratic(e):return linear(e.getLinExpr())+sum(e.getCoeff(i)*e.getVar1(i).X*e.getVar2(i).X for i in range(e.size()))
    for v in m.getVars():
        counts['domain']+=1
        if v.LB>-1e90:assess(v.X,v.LB,'>',v.VarName+' LB')
        if v.UB<1e90:assess(v.X,v.UB,'<',v.VarName+' UB')
        if v.VType in 'BI':assess(v.X,round(v.X),'=',v.VarName+' integer')
    for c in m.getConstrs():
        counts['linear']+=1;assess(linear(m.getRow(c)),c.RHS,c.Sense,c.ConstrName)
    for c in m.getQConstrs():
        counts['quadratic']+=1;assess(quadratic(m.getQCRow(c)),c.QCRHS,c.QCSense,c.QCName)
    unchecked=[]
    for c in m.getGenConstrs():
        typ=c.GenConstrType;counts['general']+=1
        if typ==2:
            a,b=m.getGenConstrAbs(c);assess(a.X,abs(b.X),'=',c.GenConstrName)
        elif typ in [0,1]:
            a,b,k=(m.getGenConstrMax(c) if typ==0 else m.getGenConstrMin(c));vals=[v.X for v in b]+[k]
            assess(a.X,(max(vals) if typ==0 else min(vals)),'=',c.GenConstrName)
        elif typ==7:
            bv,bval,expr,sense,rhs=m.getGenConstrIndicator(c)
            if abs(bv.X-bval)<1e-5:assess(linear(expr),rhs,sense,c.GenConstrName)
        else:unchecked.append({'name':c.GenConstrName,'type':typ})
    obj=m.getObjective();value=quadratic(obj) if hasattr(obj,'getLinExpr') else linear(obj)
    assess(value,m.ObjVal,'=','objective')
    return {'passed':not violations and not unchecked,'counts':counts,'max_relative_violation':max_relative,'max_absolute_violation':max_absolute,'objective_recomputed':value,'violations':violations[:30],'unchecked_general_constraints':unchecked}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--instance", required=True)
    ap.add_argument("--output", required=True)
    ap.add_argument("--time-limit", default=3600, type=float)
    ap.add_argument("--validate-only", action="store_true")
    args = ap.parse_args()
    start = time.monotonic()
    deadline = start + max(0.0, args.time_limit)
    data = None
    instance_id = None
    try:
        with open(args.instance, encoding="utf-8") as f:
            data = json.load(f)
        instance_id = data["metadata"]["instance_id"]
        if 'scenario_recipe' in data:
            from maintenance_scenarios import solve_maintenance
            write_result(args.output,solve_maintenance(data,max(0.,deadline-time.monotonic()),args.validate_only))
            return
        p = validate_instance(data)
        model, v, theta = build_model(p)
        metadata = {"raw_status": None, "status_rechecks": [], "diagnostics_skipped_due_to_budget": []}
        metadata["coefficient_stats"] = {
            "num_variables": model.NumVars, "num_constraints": model.NumConstrs,
            "num_nonzeros": model.NumNZs,
            "objective_min": min((float(x.Obj) for x in model.getVars()), default=0.0),
            "objective_max": max((float(x.Obj) for x in model.getVars()), default=0.0)
        }
        if args.validate_only:
            result = {"instance_id": instance_id, "status": "VALIDATED", "objective_value": None,
                      "variables": {}, "runtime_seconds": time.monotonic() - start, "mip_gap": None,
                      "solver_metadata": metadata, "error": None}
            write_result(args.output, result)
            return

        remaining = max(0.0, deadline - time.monotonic())
        model.Params.TimeLimit = remaining
        try:
            model.Params.InfUnbdInfo = 1
        except Exception:
            metadata["diagnostics_skipped_due_to_budget"].append("InfUnbdInfo_parameter")
        checked_optimize(model)
        raw = int(model.Status)
        metadata["raw_status"] = raw
        st = status_name(raw)
        if raw == GRB.INF_OR_UNBD and time.monotonic() < deadline:
            metadata["initial_status"] = st
            model.Params.DualReductions = 0
            model.reset()
            rem = max(0.0, deadline - time.monotonic())
            model.Params.TimeLimit = rem
            checked_optimize(model)
            raw = int(model.Status)
            st = status_name(raw)
            metadata["raw_status"] = raw
            metadata["status_rechecks"].append({"parameter_changes": {"DualReductions": 0},
                                                  "raw_status": raw, "status": st,
                                                  "incumbent_found": bool(model.SolCount > 0)})
        elif raw == GRB.INF_OR_UNBD:
            metadata["diagnostics_skipped_due_to_budget"].append("DualReductions_recheck")

        if raw == GRB.INFEASIBLE and time.monotonic() < deadline:
            try:
                model.Params.TimeLimit = max(0.0, deadline - time.monotonic())
                model.computeIIS()
                metadata["iis_constraints"] = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
            except Exception as e:
                metadata["iis_error"] = str(e)
        elif raw == GRB.INFEASIBLE:
            metadata["diagnostics_skipped_due_to_budget"].append("IIS")

        objective = float(model.ObjVal) if model.SolCount > 0 else None
        variables = {}
        if model.SolCount > 0:
            variables["v"] = {h: {str(t): float(v[h, t].X) for t in p["periods"]} for h in p["H"]}
            variables["theta"] = {k: float(theta[k].X) for k in p["scenarios"]}
            metadata["sol_count"] = int(model.SolCount)
            for attr, key in (("ConstrVio", "constr_vio"), ("BoundVio", "bound_vio"), ("IntVio", "int_vio")):
                try:
                    metadata[key] = float(model.getAttr(attr))
                except Exception:
                    pass
        else:
            metadata["diagnostics_skipped_due_to_budget"].append("quality_collection") if time.monotonic() >= deadline else None
        try:
            gap = float(model.MIPGap) if model.SolCount > 0 else None
        except Exception:
            gap = None
        best_bound = float(model.ObjBound) if math.isfinite(model.ObjBound) else None
        result = {"instance_id": instance_id, "status": st, "objective_value": objective,
                  "best_bound": best_bound,
                  "variables": variables, "runtime_seconds": time.monotonic() - start,
                  "mip_gap": gap, "solver_metadata": metadata, "error": None}
        if model.SolCount > 0: result["validation"] = model._full_constraint_validation
        write_result(args.output, result)
    except Exception as e:
        result = {"instance_id": instance_id, "status": "ERROR", "objective_value": None,
                  "variables": {}, "runtime_seconds": time.monotonic() - start,
                  "mip_gap": None, "solver_metadata": {}, "error": str(e)}
        write_result(args.output, result)


if __name__ == "__main__":
    main()
