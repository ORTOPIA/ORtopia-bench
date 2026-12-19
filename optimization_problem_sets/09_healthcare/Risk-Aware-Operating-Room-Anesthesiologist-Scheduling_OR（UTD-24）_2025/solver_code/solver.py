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
    if not isinstance(value_obj, list):
        raise ValueError(f"{field_name} must be a list.")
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


def _scenario_lookup(mapping, sample, item, field_name):
    try:
        sample_block = _lookup(mapping, sample, field_name)
        if isinstance(sample_block, dict):
            return _lookup(sample_block, item, field_name)
    except KeyError:
        pass
    item_block = _lookup(mapping, item, field_name)
    if isinstance(item_block, dict):
        return _lookup(item_block, sample, field_name)
    raise KeyError(f"Missing scenario value ({sample!r}, {item!r}) in {field_name}.")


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
    if data.get("theatre_duration_population"):
        from theatre_scenarios import solve_theatre_native
        return solve_theatre_native(data)
    start_time = time_module.time()

    I = _require_list(data, "I")
    A = _require_list(data, "A")
    R = _require_list(data, "R")
    A_i = _require_dict(data, "A_i")
    R_i = _require_dict(data, "R_i")
    I_a = _require_dict(data, "I_a")
    I_r = _require_dict(data, "I_r")
    f_r = _require_dict(data, "f_r")
    f_a = _require_dict(data, "f_a")
    c_a_g = _require_dict(data, "c_a^g")
    c_a_o = _require_dict(data, "c_a^o")
    c_r_g = _require_dict(data, "c_r^g")
    c_r_o = _require_dict(data, "c_r^o")
    c_i_w = _require_dict(data, "c_i^w")
    h_a_reg = _require_dict(data, "h_a^{reg}")
    h_a_call = _require_dict(data, "h_a^{call}")
    t_a_start = _require_dict(data, "t_a^{start}")
    t_a_end = _require_dict(data, "t_a^{end}")
    d_i_n = _require_dict(data, "d_i^n")

    gamma_cvar = float(data["gamma"])
    if not 0 <= gamma_cvar < 1: raise ValueError("gamma must be in [0,1)")
    T_end = float(data["T^{end}"])
    big_m = float(data["M"])
    big_m_seq = float(data["M_seq"])
    big_m_anes = float(data["M_{anes}"]) if "M_{anes}" in data else float(data["M_anes"])
    big_m_room = float(data["M_{room}"]) if "M_{room}" in data else float(data["M_room"])

    if "N" in data:
        sample_count = int(data["N"])
        scenarios = list(range(1, sample_count + 1))
    else:
        scenarios = _require_list(data, "scenarios")
        sample_count = len(scenarios)

    if sample_count < 1: raise ValueError("SAA needs at least one sample")
    common_a = {}
    common_r = {}
    ordered_pairs = []
    unordered_pairs = []
    index_of = {item: idx for idx, item in enumerate(I)}
    for i in I:
        for i_prime in I:
            if i == i_prime:
                continue
            ordered_pairs.append((i, i_prime))
            common_a[(i, i_prime)] = [a for a in _lookup(A_i, i, "A_i") if a in _lookup(A_i, i_prime, "A_i")]
            common_r[(i, i_prime)] = [r for r in _lookup(R_i, i, "R_i") if r in _lookup(R_i, i_prime, "R_i")]
    for i in I:
        for i_prime in I:
            if index_of[i] < index_of[i_prime]:
                unordered_pairs.append((i, i_prime))

    model = _new_model("SP_CVaR_SAA")
    model.ModelSense = GRB.MINIMIZE

    x = {(i, a): model.addVar(vtype=GRB.BINARY, name=f"x_{i}_{a}") for i in I for a in _lookup(A_i, i, "A_i")}
    z = {(i, r): model.addVar(vtype=GRB.BINARY, name=f"z_{i}_{r}") for i in I for r in _lookup(R_i, i, "R_i")}
    y = {a: model.addVar(vtype=GRB.BINARY, name=f"y_{a}") for a in A}
    v = {r: model.addVar(vtype=GRB.BINARY, name=f"v_{r}") for r in R}
    u = {(i, i_prime): model.addVar(vtype=GRB.BINARY, name=f"u_{i}_{i_prime}") for i, i_prime in ordered_pairs}
    alpha = {
        (i, i_prime, a): model.addVar(vtype=GRB.BINARY, name=f"alpha_{i}_{i_prime}_{a}")
        for i, i_prime in ordered_pairs
        for a in common_a[(i, i_prime)]
    }
    beta = {
        (i, i_prime, r): model.addVar(vtype=GRB.BINARY, name=f"beta_{i}_{i_prime}_{r}")
        for i, i_prime in ordered_pairs
        for r in common_r[(i, i_prime)]
    }
    s = {i: model.addVar(lb=0.0, ub=T_end, vtype=GRB.CONTINUOUS, name=f"s_{i}") for i in I}
    tau = model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name="tau")
    eta = {n: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"eta_{n}") for n in scenarios}
    q = {(i, n): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"q_{i}_{n}") for i in I for n in scenarios}
    o_a = {(a, n): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"o_a_{a}_{n}") for a in A for n in scenarios}
    o_r = {(r, n): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"o_r_{r}_{n}") for r in R for n in scenarios}
    w = {(i, n): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"w_{i}_{n}") for i in I for n in scenarios}
    g_a = {(a, n): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"g_a_{a}_{n}") for a in A for n in scenarios}
    g_r = {(r, n): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"g_r_{r}_{n}") for r in R for n in scenarios}

    model.setObjective(
        gp.quicksum(float(_lookup(f_r, r, "f_r")) * v[r] for r in R)
        + gp.quicksum(float(_lookup(f_a, a, "f_a")) * y[a] for a in A)
        + tau
        + (1.0 / (sample_count * (1.0 - gamma_cvar))) * gp.quicksum(eta[n] for n in scenarios)
    )

    for i in I:
        model.addConstr(gp.quicksum(x[(i, a)] for a in _lookup(A_i, i, "A_i")) == 1.0)
        model.addConstr(gp.quicksum(z[(i, r)] for r in _lookup(R_i, i, "R_i")) == 1.0)

    for i in I:
        for a in _lookup(A_i, i, "A_i"):
            model.addConstr(x[(i, a)] <= float(_lookup(h_a_reg, a, "h_a^{reg}")) + y[a])
            model.addConstr(s[i] >= float(_lookup(t_a_start, a, "t_a^{start}")) - big_m * (1.0 - x[(i, a)]))
        for r in _lookup(R_i, i, "R_i"):
            model.addConstr(z[(i, r)] <= v[r])

    for a in A:
        model.addConstr(y[a] <= float(_lookup(h_a_call, a, "h_a^{call}")))

    for i, i_prime in ordered_pairs:
        for a in common_a[(i, i_prime)]:
            model.addConstr(alpha[(i, i_prime, a)] <= u[(i, i_prime)])
        for r in common_r[(i, i_prime)]:
            model.addConstr(beta[(i, i_prime, r)] <= u[(i, i_prime)])

    for i, i_prime in unordered_pairs:
        model.addConstr(u[(i, i_prime)] + u[(i_prime, i)] <= 1.0)

    for i in I:
        for i_prime in I:
            for i_second in I:
                if len({i, i_prime, i_second}) == 3:
                    model.addConstr(u[(i, i_second)] >= u[(i, i_prime)] + u[(i_prime, i_second)] - 1.0)

    for i, i_prime in unordered_pairs:
        for a in common_a[(i, i_prime)]:
            model.addConstr(alpha[(i, i_prime, a)] + alpha[(i_prime, i, a)] <= x[(i, a)])
            model.addConstr(alpha[(i, i_prime, a)] + alpha[(i_prime, i, a)] <= x[(i_prime, a)])
            model.addConstr(alpha[(i, i_prime, a)] + alpha[(i_prime, i, a)] >= x[(i, a)] + x[(i_prime, a)] - 1.0)
        for r in common_r[(i, i_prime)]:
            model.addConstr(beta[(i, i_prime, r)] + beta[(i_prime, i, r)] <= z[(i, r)])
            model.addConstr(beta[(i, i_prime, r)] + beta[(i_prime, i, r)] <= z[(i_prime, r)])
            model.addConstr(beta[(i, i_prime, r)] + beta[(i_prime, i, r)] >= z[(i, r)] + z[(i_prime, r)] - 1.0)

    for i, i_prime in ordered_pairs:
        for a in common_a[(i, i_prime)]:
            for r in common_r[(i, i_prime)]:
                model.addConstr(alpha[(i, i_prime, a)] >= x[(i, a)] + x[(i_prime, a)] + beta[(i, i_prime, r)] - 2.0)
                model.addConstr(beta[(i, i_prime, r)] >= z[(i, r)] + z[(i_prime, r)] + alpha[(i, i_prime, a)] - 2.0)

    for n in scenarios:
        model.addConstr(
            eta[n]
            >= gp.quicksum(
                float(_lookup(c_a_g, a, "c_a^g")) * g_a[(a, n)] + float(_lookup(c_a_o, a, "c_a^o")) * o_a[(a, n)]
                for a in A
            )
            + gp.quicksum(
                float(_lookup(c_r_g, r, "c_r^g")) * g_r[(r, n)] + float(_lookup(c_r_o, r, "c_r^o")) * o_r[(r, n)]
                for r in R
            )
            + gp.quicksum(float(_lookup(c_i_w, i, "c_i^w")) * w[(i, n)] for i in I)
            - tau
        )

        for i, i_prime in ordered_pairs:
            model.addConstr(
                q[(i_prime, n)]
                >= q[(i, n)] + float(_scenario_lookup(d_i_n, n, i, "d_i^n")) - big_m_seq * (1.0 - u[(i, i_prime)])
            )

        for i in I:
            model.addConstr(q[(i, n)] >= s[i])
            model.addConstr(w[(i, n)] >= q[(i, n)] - s[i])

        for i in I:
            duration = float(_scenario_lookup(d_i_n, n, i, "d_i^n"))
            for a in _lookup(A_i, i, "A_i"):
                model.addConstr(
                    o_a[(a, n)]
                    >= q[(i, n)] + duration - float(_lookup(t_a_end, a, "t_a^{end}")) - big_m_anes * (1.0 - x[(i, a)] + y[a])
                )
            for r in _lookup(R_i, i, "R_i"):
                model.addConstr(
                    o_r[(r, n)]
                    >= q[(i, n)] + duration - T_end - big_m_room * (1.0 - z[(i, r)])
                )

        for a in A:
            model.addConstr(
                g_a[(a, n)]
                >= (float(_lookup(t_a_end, a, "t_a^{end}")) - float(_lookup(t_a_start, a, "t_a^{start}"))
                    - gp.quicksum(float(_scenario_lookup(d_i_n, n, i, "d_i^n")) * x[(i, a)] for i in _lookup(I_a, a, "I_a")))
                * float(_lookup(h_a_reg, a, "h_a^{reg}"))
                + o_a[(a, n)]
            )
        for r in R:
            model.addConstr(
                g_r[(r, n)]
                >= T_end * v[r]
                - gp.quicksum(float(_scenario_lookup(d_i_n, n, i, "d_i^n")) * z[(i, r)] for i in _lookup(I_r, r, "I_r"))
                + o_r[(r, n)]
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
        "x_i_a": {f"{i},{a}": (x[(i, a)].X if has_solution else None) for i in I for a in _lookup(A_i, i, "A_i")},
        "z_i_r": {f"{i},{r}": (z[(i, r)].X if has_solution else None) for i in I for r in _lookup(R_i, i, "R_i")},
        "y_a": {str(a): (y[a].X if has_solution else None) for a in A},
        "v_r": {str(r): (v[r].X if has_solution else None) for r in R},
        "s_i": {str(i): (s[i].X if has_solution else None) for i in I},
        "tau": tau.X if has_solution else None,
        "eta_n": {str(n): (eta[n].X if has_solution else None) for n in scenarios},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
