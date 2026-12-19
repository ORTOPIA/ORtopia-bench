import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)



def _read_json_object(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)


def _load_input_data():
    if len(sys.argv) > 1:
        return _read_json_object(sys.argv[1])
    return json.load(sys.stdin)


def _lookup(mapping, key, field_name):
    if key in mapping:
        return mapping[key]
    string_key = str(key)
    if string_key in mapping:
        return mapping[string_key]
    raise KeyError(f"Missing key {key!r} in {field_name}.")


def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value_obj


def _require_dict(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value_obj


def _status_name(status_code):
    statuses = {
        GRB.OPTIMAL: "optimal",
        GRB.INFEASIBLE: "infeasible",
        GRB.UNBOUNDED: "unbounded",
        GRB.INF_OR_UNBD: "inf_or_unbd",
        GRB.TIME_LIMIT: "time_limit",
        GRB.SUBOPTIMAL: "suboptimal",
    }
    return statuses.get(status_code, str(status_code))


def _new_model(name):
    try:
        model = gp.Model(name)
    except gp.GurobiError as exc:
        raise RuntimeError(
            "Failed to initialize Gurobi. Check the local license or WLS credentials in this environment."
        ) from exc
    model.Params.OutputFlag = 1
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model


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
    if data.get('encoding')=='pcg64_binary_rule_observations':
        from classification_model import solve_classifier
        return solve_classifier(data)
    start_time = time_module.time()

    N_1=data["N_1"];N_0=data["N_0"]
    if not isinstance(N_1,list) or not isinstance(N_0,list): raise ValueError("N_1/N_0 must be lists; either class may be empty")
    K = _require_list(data, "K")
    J = _require_list(data, "J")
    w_n = _require_dict(data, "w_n")
    X_nj = _require_dict(data, "X_nj")
    M = float(data["M"])
    if M < 0: raise ValueError("M must be nonnegative")

    overlap = set(N_1).intersection(N_0)
    if overlap:
        raise ValueError(f"N_1 and N_0 must be disjoint, overlap={sorted(overlap)!r}.")

    N = list(N_1) + list(N_0)
    clause_count = len(K)
    for n in N:
        if float(_lookup(w_n,n,'w_n'))<0:raise ValueError('Sample weights must be nonnegative')
        for j in J:
            if float(_lookup(_lookup(X_nj,n,'X_nj'),j,'X_nj')) not in (0.0,1.0):raise ValueError('X_nj must be binary')

    model = _new_model("DNF_Classifier")
    model.ModelSense = GRB.MAXIMIZE

    y_hat = {n: model.addVar(vtype=GRB.BINARY, name=f"y_hat_{n}") for n in N}
    s = {(k, j): model.addVar(vtype=GRB.BINARY, name=f"s_{k}_{j}") for k in K for j in J}
    t = {(n, k): model.addVar(vtype=GRB.BINARY, name=f"t_{n}_{k}") for n in N for k in K}

    model.setObjective(
        gp.quicksum(float(_lookup(w_n, n, "w_n")) * y_hat[n] for n in N_1)
        + gp.quicksum(float(_lookup(w_n, n, "w_n")) * (1.0 - y_hat[n]) for n in N_0)
    )

    for n in N_1:
        x_row = _lookup(X_nj, n, "X_nj")
        if not isinstance(x_row, dict):
            raise ValueError(f"X_nj[{n!r}] must be a dictionary.")
        for k in K:
            for j in J:
                x_value = float(_lookup(x_row, j, f"X_nj[{n!r}]"))
                model.addConstr(t[(n, k)] + (1.0 - x_value) * s[(k, j)] <= 1.0)

    for n in N_0:
        x_row = _lookup(X_nj, n, "X_nj")
        if not isinstance(x_row, dict):
            raise ValueError(f"X_nj[{n!r}] must be a dictionary.")
        for k in K:
            model.addConstr(
                t[(n, k)]
                + gp.quicksum(
                    (1.0 - float(_lookup(x_row, j, f"X_nj[{n!r}]"))) * s[(k, j)]
                    for j in J
                )
                >= 1.0
            )

    for n in N_1:
        model.addConstr(y_hat[n] - gp.quicksum(t[(n, k)] for k in K) <= 0.0)

    for n in N_0:
        model.addConstr(clause_count * y_hat[n] - gp.quicksum(t[(n, k)] for k in K) >= 0.0)

    for k in K:
        model.addConstr(gp.quicksum(s[(k, j)] for j in J) <= M)

    for n in N_0:
        x_row = _lookup(X_nj, n, "X_nj")
        if not isinstance(x_row, dict):
            raise ValueError(f"X_nj[{n!r}] must be a dictionary.")
        for k in K:
            model.addConstr(
                y_hat[n]
                >= 1.0
                - gp.quicksum(
                    (1.0 - float(_lookup(x_row, j, f"X_nj[{n!r}]"))) * s[(k, j)]
                    for j in J
                )
            )

    model.optimize()
    validation=_validation.audit_gurobi_model(model) if model.SolCount else None

    has_solution = model.SolCount > 0
    return {
        "validation": validation,
        "decision_values":{v.VarName:v.X for v in model.getVars()} if model.SolCount else {},
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE,GRB.UNBOUNDED,GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "status": "validation_failed" if validation is not None and not validation["passed"] else _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "ŷ_n": {str(n): (y_hat[n].X if has_solution else None) for n in N},
        "s_kj": {f"{k},{j}": (s[(k, j)].X if has_solution else None) for k in K for j in J},
        "t_nk": {f"{n},{k}": (t[(n, k)].X if has_solution else None) for n in N for k in K},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
