import json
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
    model.Params.TimeLimit = 3600
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    return model


def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current


def _trip_key(pair_trip, i, j):
    if pair_trip:
        return _lookup(pair_trip, f"{i},{j}", "pair_trip")
    return f"{i},{j},{i}"


def _route_length(route_length, trip, route):
    try:
        trip_block = _lookup(route_length, trip, "l_r")
        if isinstance(trip_block, dict):
            return float(_lookup(trip_block, route, "l_r"))
    except KeyError:
        pass
    return float(_lookup(route_length, route, "l_r"))


def solve(data):
    if "hydrogen_network" in data:
        from hydrogen_network import solve_hydrogen_network
        return solve_hydrogen_network(data)
    start_time = time_module.time()

    I = _require_list(data, "I")
    N = _require_list(data, "N")
    T = _require_list(data, "T")
    L = _require_list(data, "L")
    R_t = _require_dict(data, "R_t")
    S_tr = _require_dict(data, "S_tr")
    o_t = _require_dict(data, "o(t)")
    pair_trip = _optional_dict(data, "pair_trip")

    c_i_r = _require_dict(data, "c_i^r")
    c_m_p = _require_dict(data, "c_m^p")
    c_mn_u = _require_dict(data, "c_mn^u")
    c_m_h = _require_dict(data, "c_m^h")
    c_m_i = _require_dict(data, "c_m^i")
    c_mi_t = _require_dict(data, "c_mi^t")
    mu_ij = _require_dict(data, "mu_ij")
    b_i = _require_dict(data, "b_i")
    d_ij = _require_dict(data, "d_ij")
    sigma_cov = _require_dict(data, "sigma_(ij1)(ij2)")
    Sigma_i_sqrt = _require_dict(data, "Sigma_i_sqrt")
    Y_i = _require_dict(data, "Y_i")
    N_t_weight = _require_dict(data, "N_t")
    eta_rk = _require_dict(data, "eta_rk")
    route_length = _require_dict(data, "l_r")
    bar_l_t = _require_dict(data, "bar_l_t")
    s_t = _require_dict(data, "s_t")
    b_mn = _require_dict(data, "b_mn")
    g_m_h = _require_dict(data, "g_m^h")
    M_big = float(data["M"])
    gamma = float(data["gamma"])
    Gamma = float(data["Gamma"])
    xi = float(data["xi"])
    tau = float(data["tau"])
    rho = float(data["rho"])

    arcs = []
    for arc in L:
        if not isinstance(arc, (list, tuple)) or len(arc) != 2:
            raise ValueError("Each element of L must be an arc (m,n).")
        arcs.append((arc[0], arc[1]))

    trips_by_origin = {i: [] for i in I}
    for t in T:
        origin = _lookup(o_t, t, "o(t)")
        if origin not in I:
            raise ValueError(f"Trip {t} has origin outside I")
        trips_by_origin[origin].append(t)
    trips_for_product = data.get("T_i",trips_by_origin)
    for i in I:
        if any(t not in T for t in _lookup(trips_for_product,i,"T_i")):
            raise ValueError("T_i contains unknown trips")

    import math
    for i in I:
        rows = _lookup(Sigma_i_sqrt,i,"Sigma_i_sqrt")
        for j1 in I:
            for j2 in I:
                product=sum(float(_lookup(row,j1,"Sigma_i_sqrt"))*float(_lookup(row,j2,"Sigma_i_sqrt")) for row in rows.values())
                target=float(_dig(sigma_cov,[i,j1,j2],"sigma_(ij1)(ij2)"))
                if not math.isclose(product,target,rel_tol=1e-8,abs_tol=1e-10):
                    raise ValueError("Sigma_i_sqrt transpose-product differs from covariance")
    model = _new_model("Single_Level_MISOCP")
    model.ModelSense = GRB.MINIMIZE

    x = {i: model.addVar(vtype=GRB.BINARY, name=f"x_{i}") for i in I}
    q = {i: model.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"q_{i}") for i in I}
    y = {i: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"y_{i}") for i in I}
    D = {i: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"D_{i}") for i in I}
    phi = {(i, j): model.addVar(vtype=GRB.BINARY, name=f"phi_{i}_{j}") for i in I for j in I}
    u_cover = {i: model.addVar(vtype=GRB.BINARY, name=f"ucover_{i}") for i in I}
    v_link = {i: model.addVar(vtype=GRB.BINARY, name=f"v_{i}") for i in I}
    alpha = {i: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"alpha_{i}") for i in I}
    beta = {i: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"beta_{i}") for i in I}
    delta = {(i, j1, j2): model.addVar(vtype=GRB.BINARY, name=f"delta_{i}_{j1}_{j2}") for i in I for j1 in I for j2 in I}
    epsilon = {(i, j1, j2): model.addVar(vtype=GRB.BINARY, name=f"epsilon_{i}_{j1}_{j2}") for i in I for j1 in I for j2 in I}
    z = {m: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"z_{m}") for m in N}
    p_c = {m: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_c_{m}") for m in N}
    p_h = {m: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_h_{m}") for m in N}
    p_i_var = {m: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_i_{m}") for m in N}
    theta = {m: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"theta_{m}") for m in N}
    u_line = {(m, n): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"uline_{m}_{n}") for (m, n) in arcs}
    p_line = {(m, n): model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"p_{m}_{n}") for (m, n) in arcs}
    f = {(m, i): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"f_{m}_{i}") for m in N for i in I}
    w_route = {(t, r): model.addVar(vtype=GRB.BINARY, name=f"w_{t}_{r}") for t in T for r in _lookup(R_t, t, "R_t")}
    w_zero = {t: model.addVar(vtype=GRB.BINARY, name=f"w_{t}_0") for t in T}
    kappa = {(t, r): model.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"kappa_{t}_{r}") for t in T for r in _lookup(R_t, t, "R_t")}
    lambda_t = {t: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"lambda_{t}") for t in T}
    # The fixed model indexes pi and psi by (r,k), not by (t,r,k).
    route_facilities = {(r,k) for t in T for r in _lookup(R_t,t,"R_t")
                        for k in _dig(S_tr,[t,r],"S_tr")}
    pi_shared = {(r,k):model.addVar(lb=0.0,name=f"pi_{r}_{k}") for r,k in route_facilities}
    psi_shared = {(r,k):model.addVar(lb=0.0,name=f"psi_{r}_{k}") for r,k in route_facilities}
    pi_var = {(t,r,k):pi_shared[r,k] for t in T for r in _lookup(R_t,t,"R_t")
              for k in _dig(S_tr,[t,r],"S_tr")}
    psi = {(t,r,k):psi_shared[r,k] for t in T for r in _lookup(R_t,t,"R_t")
           for k in _dig(S_tr,[t,r],"S_tr")}

    model.setObjective(
        gp.quicksum(float(_lookup(c_i_r, i, "c_i^r")) * y[i] for i in I)
        + gp.quicksum(float(_lookup(c_m_p, m, "c_m^p")) * z[m] for m in N)
        + gp.quicksum(float(_dig(c_mn_u, [m, n], "c_mn^u")) * u_line[(m, n)] for (m, n) in arcs)
        + xi * tau * gp.quicksum(float(_lookup(c_m_h, m, "c_m^h")) * p_h[m] + float(_lookup(c_m_i, m, "c_m^i")) * p_i_var[m] for m in N)
        + xi * gp.quicksum(float(_dig(c_mi_t, [m, i], "c_mi^t")) * f[(m, i)] for m in N for i in I)
    )

    for i in I:
        model.addConstr(q[i] <= x[i])

    for i in I:
        for j in I:
            if i == j:
                model.addConstr(phi[(i, i)] == x[i])
                continue
            trip = _trip_key(pair_trip, i, j)
            routes = _lookup(R_t, trip, "R_t")
            lhs = gp.quicksum(_route_length(route_length, trip, r) * w_route[(trip, r)] for r in routes)
            bar_l_value = float(_lookup(bar_l_t, trip, "bar_l_t"))
            model.addConstr(lhs + bar_l_value * (w_zero[trip] + phi[(i, j)] - 1.0) <= (1.0 + gamma) * float(_dig(d_ij, [i, j], "d_ij")))
            model.addConstr((1.0 + gamma) * float(_dig(d_ij, [i, j], "d_ij")) <= lhs + bar_l_value * (w_zero[trip] + phi[(i, j)]))

    for i in I:
        served_expr = gp.quicksum(float(_dig(mu_ij, [i, j], "mu_ij")) * phi[(i, j)] for j in I)
        mu_sum = sum(float(_dig(mu_ij, [i, j], "mu_ij")) for j in I)
        model.addConstr(float(_lookup(b_i, i, "b_i")) * u_cover[i] <= served_expr)
        model.addConstr(served_expr <= mu_sum * u_cover[i] + float(_lookup(b_i, i, "b_i")))

        model.addQConstr((q[i] + beta[i]) * (q[i] + beta[i]) >= (q[i] - beta[i]) * (q[i] - beta[i]) + 4.0 * alpha[i] * alpha[i])

        soc_tail = gp.QuadExpr()
        sigma_rows = _lookup(Sigma_i_sqrt, i, "Sigma_i_sqrt")
        for row_key, row_vals in sigma_rows.items():
            if not isinstance(row_vals, dict):
                raise ValueError("Each Sigma_i_sqrt[i][row] must be a dictionary over j.")
            comp = gp.quicksum(float(_lookup(row_vals, j, "Sigma_i_sqrt")) * phi[(i, j)] for j in I)
            soc_tail += 4.0 * comp * comp
        model.addQConstr((1.0 - q[i] + beta[i]) * (1.0 - q[i] + beta[i]) >= (1.0 - q[i] - beta[i]) * (1.0 - q[i] - beta[i]) + soc_tail)

        model.addConstr(
            alpha[i] == gp.quicksum(float(_dig(mu_ij, [i, j], "mu_ij")) * epsilon[(i, j, j)] for j in I) - float(_lookup(b_i, i, "b_i")) * v_link[i]
        )
        model.addConstr(
            beta[i]
            == gp.quicksum(float(_dig(sigma_cov, [i, j1, j2], "sigma_(ij1)(ij2)")) * delta[(i, j1, j2)] for j1 in I for j2 in I)
            + gp.quicksum(
                float(_dig(mu_ij, [i, j1], "mu_ij")) * float(_dig(mu_ij, [i, j2], "mu_ij")) * epsilon[(i, j1, j2)]
                for j1 in I
                for j2 in I
            )
            + float(_lookup(b_i, i, "b_i")) * float(_lookup(b_i, i, "b_i")) * v_link[i]
            - 2.0 * float(_lookup(b_i, i, "b_i")) * gp.quicksum(float(_dig(mu_ij, [i, j], "mu_ij")) * epsilon[(i, j, j)] for j in I)
        )

        model.addConstr(v_link[i] <= x[i])
        model.addConstr(v_link[i] <= u_cover[i])
        model.addConstr(v_link[i] >= x[i] + u_cover[i] - 1.0)

        model.addConstr(D[i] <= y[i])
        model.addConstr(y[i] <= float(_lookup(Y_i, i, "Y_i")) * x[i])

    for i in I:
        for j1 in I:
            for j2 in I:
                model.addConstr(delta[(i, j1, j2)] <= phi[(i, j1)])
                model.addConstr(delta[(i, j1, j2)] <= phi[(i, j2)])
                model.addConstr(delta[(i, j1, j2)] >= phi[(i, j1)] + phi[(i, j2)] - 1.0)

                model.addConstr(epsilon[(i, j1, j2)] <= v_link[i])
                model.addConstr(epsilon[(i, j1, j2)] <= phi[(i, j1)])
                model.addConstr(epsilon[(i, j1, j2)] <= phi[(i, j2)])
                model.addConstr(epsilon[(i, j1, j2)] >= v_link[i] + phi[(i, j1)] + phi[(i, j2)] - 2.0)

    for i in I:
        model.addConstr(
            D[i]
            == gp.quicksum(
                float(_lookup(N_t_weight, t, "N_t")) * float(_dig(eta_rk, [t, r, i], "eta_rk")) * kappa[(t, r)]
                for t in T
                for r in _lookup(R_t, t, "R_t")
            )
        )

    for i in I:
        for t in _lookup(trips_for_product,i,"T_i"):
            for r in _lookup(R_t, t, "R_t"):
                model.addConstr(kappa[(t, r)] >= 0.0)
                model.addConstr(kappa[(t, r)] <= q[i])
                model.addConstr(kappa[(t, r)] <= w_route[(t, r)])
                model.addConstr(kappa[(t, r)] >= q[i] + w_route[(t, r)] - 1.0)

    lhs_fair = (1.0 - Gamma) * gp.quicksum(
        float(_lookup(N_t_weight, t, "N_t"))
        * gp.quicksum(_route_length(route_length, t, r) * kappa[(t, r)] for r in _lookup(R_t, t, "R_t"))
        for i in I
        for t in trips_by_origin[i]
    )
    rhs_fair = Gamma * gp.quicksum(
        (1.0 - q[i]) * gp.quicksum(float(_lookup(s_t, t, "s_t")) * float(_lookup(N_t_weight, t, "N_t")) for t in trips_by_origin[i])
        for i in I
    )
    model.addConstr(lhs_fair >= rhs_fair)

    for (m, n) in arcs:
        model.addConstr(p_line[(m, n)] == float(_dig(b_mn, [m, n], "b_mn")) * (theta[m] - theta[n]))
        model.addConstr(-u_line[(m, n)] <= p_line[(m, n)])
        model.addConstr(p_line[(m, n)] <= u_line[(m, n)])

    for m in N:
        model.addConstr(
            gp.quicksum(p_line[(mm, nn)] for (mm, nn) in arcs if mm == m) + p_c[m]
            == gp.quicksum(p_line[(mm, nn)] for (mm, nn) in arcs if nn == m) + p_h[m] + p_i_var[m]
        )
        model.addConstr(p_c[m] <= z[m])
        model.addConstr(p_h[m] <= float(_lookup(g_m_h, m, "g_m^h")))
        model.addConstr(tau * p_c[m] == rho * gp.quicksum(f[(m, i)] for i in I))

    for i in I:
        model.addConstr(D[i] == gp.quicksum(f[(m, i)] for m in N))

    for t in T:
        routes = _lookup(R_t, t, "R_t")
        model.addConstr(gp.quicksum(w_route[(t, r)] for r in routes) + w_zero[t] == 1.0)
        for r in routes:
            reachable = _lookup(_lookup(S_tr, t, "S_tr"), r, "S_tr")
            for k in reachable:
                model.addConstr(w_route[(t, r)] <= x[k])
                model.addConstr(psi[(t, r, k)] <= pi_var[(t, r, k)])
                model.addConstr(psi[(t, r, k)] <= M_big * x[k])
                model.addConstr(psi[(t, r, k)] >= pi_var[(t, r, k)] - M_big * (1.0 - x[k]))
            model.addConstr(_route_length(route_length, t, r) >= lambda_t[t] - gp.quicksum(pi_var[(t, r, k)] for k in reachable))
        model.addConstr(float(_lookup(bar_l_t, t, "bar_l_t")) >= lambda_t[t])
        model.addConstr(
            gp.quicksum(_route_length(route_length, t, r) * w_route[(t, r)] for r in routes) + float(_lookup(bar_l_t, t, "bar_l_t")) * w_zero[t]
            <= lambda_t[t] - gp.quicksum(psi[(t, r, k)] for r in routes for k in _lookup(_lookup(S_tr, t, "S_tr"), r, "S_tr"))
        )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_i": {str(i): (x[i].X if has_solution else None) for i in I},
        "q_i": {str(i): (q[i].X if has_solution else None) for i in I},
        "y_i": {str(i): (y[i].X if has_solution else None) for i in I},
        "z_m": {str(m): (z[m].X if has_solution else None) for m in N},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
