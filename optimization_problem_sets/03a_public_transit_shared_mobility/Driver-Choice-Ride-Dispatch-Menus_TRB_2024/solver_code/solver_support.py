
import json
import math
import time

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

import sys
from pathlib import Path

CHECKS = []

def number(value, label, minimum=None, strict=False, integer=False):
    if isinstance(value, bool):
        raise ValueError(f"{label} must be numeric, not boolean")
    x = float(value)
    if not math.isfinite(x):
        raise ValueError(f"{label} must be finite")
    if minimum is not None and (x <= minimum if strict else x < minimum):
        raise ValueError(f"{label} outside domain")
    if integer and x != int(x):
        raise ValueError(f"{label} must be an integer")
    return int(x) if integer else x

def unique(values, label, nonempty=True):
    if not isinstance(values, list) or (nonempty and not values):
        raise ValueError(f"{label} must be a {'nonempty ' if nonempty else ''}list")
    names = list(map(str, values))
    if len(names) != len(set(names)):
        raise ValueError(f"{label} contains duplicate identifiers")
    return names

def checked_optimize(model, data):
    import gurobipy as gp
    limit = max(0.001,min(3600,data.get("_constraint_check_deadline",time.monotonic()+3600)-time.monotonic()))
    model.Params.TimeLimit = limit
    model.Params.Threads = 2
    model.Params.OutputFlag = int(bool(data.get("solver_log", False)))
    model.optimize()
    info = {"status_code": model.Status, "variables": model.NumVars,
            "linear_constraints": model.NumConstrs, "quadratic_constraints": model.NumQConstrs,
            "general_constraints": model.NumGenConstrs, "runtime": model.Runtime,
            "has_incumbent": model.SolCount > 0}
    if model.IsMIP:
        for attr in ("ObjBound", "MIPGap"):
            try:
                v = float(getattr(model, attr))
                info[attr] = v if math.isfinite(v) else None
            except (AttributeError, gp.GurobiError):
                pass
    if model.SolCount:
        variables = model.getVars()
        x = [v.X for v in variables]
        residual = 0.0
        for con in model.getConstrs():
            row = model.getRow(con)
            lhs = sum(row.getCoeff(i)*row.getVar(i).X for i in range(row.size()))
            violation = abs(lhs-con.RHS) if con.Sense == "=" else (
                lhs-con.RHS if con.Sense == "<" else con.RHS-lhs)
            residual = max(residual, violation)
        bounds = max([0.0]+[max(v.LB-v.X, v.X-v.UB, 0) for v in variables])
        integrality = max([0.0]+[abs(v.X-round(v.X)) for v in variables if v.VType in ("B", "I")])
        obj = model.getObjective().getValue()
        info.update(objective_value=model.ObjVal, objective_recomputed=obj,
                    objective_error=abs(obj-model.ObjVal), max_linear_violation=residual,
                    max_bound_violation=bounds, max_integrality_violation=integrality,
                    solver_constraint_violation=float(model.ConstrVio),
                    primal_values={v.VarName: v.X for v in variables})
        info["passed"] = max(residual,bounds,integrality,abs(obj-model.ObjVal),
                             model.ConstrVio) <= 1e-4
    else:
        info["passed"] = None
    if model.SolCount:
        report=_validation.audit_gurobi_model(model)
        model._full_constraint_validation=report
        info['full_constraint_validation']=report
        info['passed']=bool(report['passed']) and bool(info['passed'])
        if not info['passed']:raise ValueError('Complete coded-constraint validation failed: '+str(report.get('failed')))
    CHECKS.append(info)

def cli(solve):
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("input")
    parser.add_argument("--output")
    parser.add_argument("--time-limit", type=float)
    args = parser.parse_args()
    try:
        data = json.loads(Path(args.input).read_text("utf-8-sig"))
        if args.time_limit is not None:
            data["time_limit_seconds"] = args.time_limit
            for key in ("generation_time_limit", "route_generation_time_limit", "path_generation_time_limit"):
                data[key] = min(data.get(key, args.time_limit), args.time_limit)
        CHECKS.clear()
        result = solve(data)
        result.setdefault("verification", {})["model_checks"] = CHECKS.copy()
        result["input_file"] = str(Path(args.input).resolve())
    except KeyError as exc:
        result = {"status": "Error", "error": "Missing required input field or identifier: " + str(exc), "objective_value": None}
    except Exception as exc:
        result = {"status": "Error", "error": str(exc), "objective_value": None}
    text = json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False)
    if args.output:
        target = Path(args.output)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text+"\n", "utf-8")
    print(text)
    if result.get("status", "").lower() == "error":
        raise SystemExit(2)
