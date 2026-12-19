import json
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def require(data, key):
    if key not in data:
        raise KeyError(f"Missing required field: {key}")
    return data[key]


def as_str_list(values, key):
    if not isinstance(values, list):
        raise TypeError(f"Field {key} must be a list.")
    return [str(item) for item in values]


def as_float(value, key):
    try:
        return float(value)
    except Exception as exc:
        raise TypeError(f"Field {key} must be a number.") from exc


def nested_value(table, *indices):
    current = table
    for index in indices:
        if not isinstance(current, dict):
            raise KeyError(f"Missing indexed value for {indices}")
        current = current[str(index)]
    return current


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
    if 'recovery_routes' in data:
        from recovery_routes import solve_recovery
        return solve_recovery(data)
    start_time = time_module.time()

    F = as_str_list(require(data, "F"), "F")
    C = as_str_list(require(data, "C"), "C")
    L = as_str_list(require(data, "L"), "L")
    M = as_str_list(require(data, "M"), "M")
    S = as_str_list(require(data, "S"), "S")

    R_c = require(data, "R_c")
    alpha_f = require(data, "alpha_f")
    beta_c_l = require(data, "beta_c_l")
    delta_f_l = require(data, "delta_f_l")
    delta_m_l = require(data, "delta_m_l")
    delta_r_l = require(data, "delta_r_l")
    phi_s_l = require(data, "phi_s_l")
    u_s = require(data, "u_s")

    model = gp.Model("paper3_equations_1_8")
    model.Params.OutputFlag = 1
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600

    x_c_l = {
        (c, l): model.addVar(vtype=GRB.BINARY, name=f"x_{c}_{l}")
        for c in C
        for l in L
    }
    y_f = {f: model.addVar(vtype=GRB.BINARY, name=f"y_{f}") for f in F}

    model.setObjective(
        gp.quicksum(as_float(nested_value(alpha_f, f), f"alpha_f[{f}]") * y_f[f] for f in F)
        + gp.quicksum(
            as_float(nested_value(beta_c_l, c, l), f"beta_c_l[{c}][{l}]") * x_c_l[(c, l)]
            for c in C
            for l in L
        ),
        GRB.MINIMIZE,
    )

    for f in F:
        model.addConstr(
            gp.quicksum(
                as_float(nested_value(delta_f_l, f, l), f"delta_f_l[{f}][{l}]") * x_c_l[(c, l)]
                for c in C
                for l in L
            )
            + y_f[f]
            == 1,
            name=f"constraint_2_{f}",
        )

    for m in M:
        model.addConstr(
            gp.quicksum(
                as_float(nested_value(delta_m_l, m, l), f"delta_m_l[{m}][{l}]") * x_c_l[(c, l)]
                for c in C
                for l in L
            )
            <= 1,
            name=f"constraint_3_{m}",
        )

    for c in C:
        R_c_values = as_str_list(nested_value(R_c, c), f"R_c[{c}]")
        for r in R_c_values:
            model.addConstr(
                gp.quicksum(
                    as_float(nested_value(delta_r_l, r, l), f"delta_r_l[{r}][{l}]") * x_c_l[(c, l)]
                    for l in L
                )
                == 1,
                name=f"constraint_4_{c}_{r}",
            )

    for c in C:
        model.addConstr(
            gp.quicksum(x_c_l[(c, l)] for l in L) <= 1,
            name=f"constraint_5_{c}",
        )

    for s in S:
        model.addConstr(
            gp.quicksum(
                as_float(nested_value(phi_s_l, s, l), f"phi_s_l[{s}][{l}]") * x_c_l[(c, l)]
                for c in C
                for l in L
            )
            <= as_float(nested_value(u_s, s), f"u_s[{s}]"),
            name=f"constraint_6_{s}",
        )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    objective_value = model.ObjVal if has_solution else None

    return {
        "status": STATUS_NAMES.get(model.Status, str(model.Status)).lower(),
        "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if model.SolCount else {},
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE,GRB.UNBOUNDED,GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "objective_value": float(objective_value) if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "model_variant": "equations_1_to_8_single_milp",
        "x_c_l": [
            {"c": c, "l": l}
            for (c, l), var in x_c_l.items()
            if has_solution and var.X > 0.5
        ],
        "y_f": [f for f in F if has_solution and y_f[f].X > 0.5],
    }


def main():
    input_json_path = sys.argv[1] if len(sys.argv)>1 else os.environ.get("INPUT_JSON_PATH", "").strip()
    data = {}
    if input_json_path:
        with open(input_json_path, "r", encoding="utf-8") as file:
            data = json.load(file)

    if not input_json_path: data = json.load(sys.stdin)
    result = solve(data)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
