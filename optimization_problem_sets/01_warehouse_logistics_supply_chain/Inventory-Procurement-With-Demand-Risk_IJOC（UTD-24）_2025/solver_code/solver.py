import json
import math
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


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


def _optional_dict(data, field_name):
    value_obj = data.get(field_name, {})
    if value_obj is None:
        return {}
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary when provided.")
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
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model


def _scenario_lookup(mapping, sample, field_name):
    value = _lookup(mapping, sample, field_name)
    if not isinstance(value, list):
        raise ValueError(f"{field_name}[{sample!r}] must be a list.")
    return [float(entry) for entry in value]


def validate_common_norm(data):
    import collections
    dim = len(data['c']); norm = str(data.get('dual_norm','linf')).lower()
    if norm not in ('linf','l1'): raise ValueError('Unsupported dual norm')
    base_a = list(map(float,data['a_1_matrix'])); base_b = list(map(float,data.get('a_1_intercept',[0.0]*dim)))
    def signature(a,b):
        if len(a)!=dim or len(b)!=dim or not all(math.isfinite(v) for v in a+b): raise ValueError('Invalid affine norm function')
        if all(v==0 for v in a): return ('constant',max(map(abs,b)) if norm=='linf' else sum(map(abs,b)))
        terms=[]
        for h,(slope,offset) in enumerate(zip(a,b)):
            # Absolute values identify a component and its negative.
            row=[0.0]*dim+[offset];row[h]=slope
            sign=next((1 if v>0 else -1 for v in row if v!=0),1)
            terms.append(tuple(sign*v for v in row))
        return ('affine',sorted(terms))
    expected=signature(base_a,base_b)
    for i in data['I']:
        aa=list(map(float,_lookup(data['a_i_matrix'],i,'a_i_matrix')))
        offsets=data.get('a_i_intercept',{});bb=list(map(float,offsets.get(i,offsets.get(str(i),[0.0]*dim))))
        if signature(aa,bb)!=expected: raise ValueError('The common dual-norm assumption is not certified for constraint '+str(i))
    return {'passed':True,'all_functions':len(data['I'])}


def solve(data,time_limit=3600):
    if data.get("procurement_layout")=="joint-market-stock-f64-v1":
        from stock_model import solve_catalog
        return solve_catalog(data,time_limit)
    if data.get("matrix_layout") == "two_stock_inventory":
        from stock_model import solve_stock
        return solve_stock(data)
    validate_common_norm(data)
    start_time = time_module.time()

    N = int(data["N"])
    I = _require_list(data, "I")
    epsilon = float(data["epsilon"])
    theta = float(data["theta"])
    c = [float(value) for value in _require_list(data, "c")]
    D_matrix = _require_list(data, "D")
    d = [float(value) for value in _require_list(data, "d")]
    xi_hat = _require_dict(data, "xi_hat^j")
    a_i_matrix = _require_dict(data, "a_i_matrix")
    a_i_intercept = _optional_dict(data, "a_i_intercept")
    b_i_intercept = _require_dict(data, "b_i_intercept")
    b_i_linear = _require_dict(data, "b_i_linear")
    a_1_matrix = [float(value) for value in _require_list(data, "a_1_matrix")]
    a_1_intercept = [float(value) for value in data.get("a_1_intercept", [0.0] * len(a_1_matrix))]
    ell_1 = float(data["ell_1"])
    norm_type = str(data.get("dual_norm", "linf")).lower()

    nx = len(c)
    if len(a_1_matrix) != nx or len(a_1_intercept) != nx:
        raise ValueError("a_1_matrix and a_1_intercept must match the dimension of c.")
    if len(D_matrix) != nx:
        raise ValueError("D must have nx rows.")
    if any(len(row) != len(d) for row in D_matrix):
        raise ValueError("Each row of D must have the same number of columns as d.")

    if N <= 0 or not (0.0 <= epsilon <= 1.0) or theta < 0.0:
        raise ValueError("Require N > 0, 0 <= epsilon <= 1 and theta >= 0.")
    keys = {str(k) for k in xi_hat}
    if keys == {str(j) for j in range(1, N + 1)}:
        samples = list(range(1, N + 1))
    elif keys == {str(j) for j in range(N)}:
        samples = list(range(N))
    else:
        raise ValueError("xi_hat^j must contain exactly N consecutive sample indices.")
    input_warnings = []
    if "1" in {str(i) for i in I}:
        first = [float(v) for v in _lookup(a_i_matrix, "1", "a_i_matrix")]
        offset = [float(v) for v in a_i_intercept.get("1", [0.0] * nx)]
        if first != a_1_matrix or offset != a_1_intercept:
            message = "a_i_matrix[1] and a_1_matrix encode different a_1 functions; model assumption is not established."
            raise ValueError(message)

    model = _new_model("Wasserstein_DRCCP_BigM_Free")
    model.ModelSense = GRB.MINIMIZE

    x = {h: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"x_{h}") for h in range(nx)}
    bar_y = model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name="bar_y")
    gamma = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name="gamma")
    z = {j: model.addVar(vtype=GRB.BINARY, name=f"z_{j}") for j in samples}
    s = {j: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"s_{j}") for j in samples}
    y = {j: model.addVar(lb=-GRB.INFINITY, ub=0.0, vtype=GRB.CONTINUOUS, name=f"y_{j}") for j in samples}
    u = {(j, h): model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"u_{j}_{h}") for j in samples for h in range(nx)}
    w = {(j, h): model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"w_{j}_{h}") for j in samples for h in range(nx)}

    if norm_type == "linf":
        t_norm = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name="dual_norm")
        for h in range(nx):
            affine_component = a_1_intercept[h] + a_1_matrix[h] * x[h]
            model.addConstr(t_norm >= affine_component, name=f"norm_pos_{h}")
            model.addConstr(t_norm >= -affine_component, name=f"norm_neg_{h}")
        dual_norm_expr = t_norm
    elif norm_type == "l1":
        abs_vars = {h: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"abs_norm_{h}") for h in range(nx)}
        for h in range(nx):
            affine_component = a_1_intercept[h] + a_1_matrix[h] * x[h]
            model.addConstr(abs_vars[h] >= affine_component, name=f"abs_pos_{h}")
            model.addConstr(abs_vars[h] >= -affine_component, name=f"abs_neg_{h}")
        dual_norm_expr = gp.quicksum(abs_vars[h] for h in range(nx))
    else:
        raise ValueError("dual_norm must be either 'linf' or 'l1'.")

    model.setObjective(bar_y)

    for j in samples:
        model.addConstr(bar_y >= gp.quicksum(c[h] * u[(j, h)] for h in range(nx)) + ell_1 * (1.0 - z[j]), name=f"c11b_u_{j}")
        model.addConstr(bar_y >= gp.quicksum(c[h] * w[(j, h)] for h in range(nx)) + ell_1 * z[j], name=f"c11b_w_{j}")

        for col_idx in range(len(d)):
            model.addConstr(
                gp.quicksum(float(D_matrix[h][col_idx]) * u[(j, h)] for h in range(nx)) <= d[col_idx] * z[j],
                name=f"c11d_u_{j}_{col_idx}",
            )
            model.addConstr(
                gp.quicksum(float(D_matrix[h][col_idx]) * w[(j, h)] for h in range(nx)) <= d[col_idx] * (1.0 - z[j]),
                name=f"c11d_w_{j}_{col_idx}",
            )

        for h in range(nx):
            model.addConstr(x[h] == u[(j, h)] + w[(j, h)], name=f"c11e_{j}_{h}")

        xi_vector = _scenario_lookup(xi_hat, j, "xi_hat^j")
        if len(xi_vector) != nx:
            raise ValueError(f"xi_hat^j[{j!r}] must have dimension nx.")
        model.addConstr(y[j] + gamma <= s[j], name=f"c11f_aux_{j}")

        for i in I:
            a_coeff = [float(value) for value in _lookup(a_i_matrix, i, "a_i_matrix")]
            a_offset = [float(value) for value in _lookup(a_i_intercept, i, "a_i_intercept")] if i in a_i_intercept or str(i) in a_i_intercept else [0.0] * nx
            b_lin = [float(value) for value in _lookup(b_i_linear, i, "b_i_linear")]
            if len(a_coeff) != nx or len(a_offset) != nx or len(b_lin) != nx:
                raise ValueError("Each affine data vector in (11f) must have dimension nx.")
            lhs_affine = gp.quicksum(a_coeff[h] * xi_vector[h] * u[(j, h)] for h in range(nx)) + gp.quicksum(a_offset[h] * xi_vector[h] for h in range(nx)) * z[j]
            rhs_affine = float(_lookup(b_i_intercept, i, "b_i_intercept")) * z[j] + gp.quicksum(b_lin[h] * u[(j, h)] for h in range(nx))
            model.addConstr(lhs_affine + s[j] <= rhs_affine, name=f"c11f_main_{i}_{j}")

    model.addConstr(theta * dual_norm_expr - epsilon * gamma <= (1.0 / N) * gp.quicksum(y[j] for j in samples), name="c11c")
    model.addConstr(gp.quicksum(z[j] for j in samples) >= N - math.floor(N * epsilon) + (1 if theta > 0.0 else 0), name="c11g")

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "input_warnings": input_warnings,
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x": {str(h): (x[h].X if has_solution else None) for h in range(nx)},
        "bar_y": bar_y.X if has_solution else None,
        "gamma": gamma.X if has_solution else None,
        "z_j": {str(j): (z[j].X if has_solution else None) for j in samples},
        "s_j": {str(j): (s[j].X if has_solution else None) for j in samples},
        "y_j": {str(j): (y[j].X if has_solution else None) for j in samples},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
