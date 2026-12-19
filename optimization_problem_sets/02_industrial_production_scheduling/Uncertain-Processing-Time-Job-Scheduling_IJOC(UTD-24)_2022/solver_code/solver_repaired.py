import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB

# Load the problem-specific TeX checker without depending on the caller's sys.path.
from pathlib import Path as _CheckerPath
import importlib.util as _checker_import
_checker_spec=_checker_import.spec_from_file_location(__name__+'_tex_checker',_CheckerPath(__file__).with_name('model_constraints.py'))
_checker=_checker_import.module_from_spec(_checker_spec)
_checker_spec.loader.exec_module(_checker)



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


def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current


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
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model


def _solve_one(data):
    start_time = time_module.time()

    I = _require_list(data, "I")
    J = _require_list(data, "J")
    T = _require_list(data, "T")
    Omega = _require_list(data, "Omega")
    pi_omega = _require_dict(data, "pi_omega")
    p_ij_omega = _require_dict(data, "p_ij^omega")
    c_ij = _require_dict(data, "c_ij")
    K_i = _require_dict(data, "K_i")
    r_j = _require_dict(data, "r_j")
    # Occupancy is defined by the current TeX, independently of supplied cached intervals.

    model = _new_model("Minimum_Makespan_DE")
    model.ModelSense = GRB.MINIMIZE

    x = {(i, j): model.addVar(vtype=GRB.BINARY, name=f"x_{i}_{j}") for i in I for j in J}
    beta = {omega: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"beta_{omega}") for omega in Omega}
    beta_iomega = {(i, omega): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"beta_{i}_{omega}") for i in I for omega in Omega}
    z = {
        (i, j, t, omega): model.addVar(vtype=GRB.BINARY, name=f"z_{i}_{j}_{t}_{omega}")
        for i in I
        for j in J
        for t in T
        for omega in Omega
    }

    model.setObjective(gp.quicksum(float(_lookup(pi_omega, omega, "pi_omega")) * beta[omega] for omega in Omega))

    for j in J:
        model.addConstr(gp.quicksum(x[(i, j)] for i in I) == 1.0)

    for omega in Omega:
        for i in I:
            model.addConstr(beta[omega] >= beta_iomega[(i, omega)])
            for j in J:
                model.addConstr(
                    beta[omega]
                    >= gp.quicksum((float(t) + float(_dig(p_ij_omega, [i, j, omega], "p_ij^omega"))) * z[(i, j, t, omega)] for t in T)
                )
                for t in T:
                    model.addConstr(z[(i, j, t, omega)] <= x[(i, j)])
                    if float(t) < float(_lookup(r_j, j, "r_j")):
                        model.addConstr(z[(i, j, t, omega)] == 0.0)

        for j in J:
            model.addConstr(gp.quicksum(z[(i, j, t, omega)] for i in I for t in T) == 1.0)

        for i in I:
            for t in T:
                overlap = {}
                for j in J:
                    duration=float(_dig(p_ij_omega,[i,j,omega],"p_ij^omega"))
                    overlap[j]=[tp for tp in T if float(tp)<=float(t)<float(tp)+duration]
                    if not isinstance(overlap[j], list) or any(tp not in T for tp in overlap[j]):
                        raise ValueError("Each T_tij^omega[t][i][j][omega] must be a subset of T.")
                model.addConstr(
                    gp.quicksum(float(_dig(c_ij, [i, j], "c_ij")) * z[(i, j, tp, omega)]
                                for j in J for tp in overlap[j]) <= float(_lookup(K_i, i, "K_i"))
                )

    model.optimize()

    has_solution = model.SolCount > 0
    values={v.VarName:v.X for v in model.getVars()} if has_solution else {}
    validation=_checker.check_solution(data,values,model.ObjVal) if has_solution else None
    return {
        'decision_values':values,'validation':validation,
        "status": "validation_failed" if validation is not None and not validation["passed"] else _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_ij": {f"{i},{j}": (x[(i, j)].X if has_solution else None) for i in I for j in J},
        "beta_omega": {str(omega): (beta[omega].X if has_solution else None) for omega in Omega},
        "beta_iomega": {f"{i},{omega}": (beta_iomega[(i, omega)].X if has_solution else None) for i in I for omega in Omega},
    }


def solve(data):
    if data.get("job_scenario_population"):
        from job_scenarios import solve_job_native
        return solve_job_native(data)
    result=_solve_one(data)
    result['interpretation']='active_processing_interval'
    return result


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
