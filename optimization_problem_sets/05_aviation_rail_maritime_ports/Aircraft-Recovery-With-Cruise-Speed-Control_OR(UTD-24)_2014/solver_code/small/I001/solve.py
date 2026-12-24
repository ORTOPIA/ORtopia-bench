import gurobipy as gp
from gurobipy import GRB


def build_model(data):
    sets = data["sets"]
    L = list(sets["L"])
    F = list(sets["F"])
    P = list(sets.get("P", []))
    L_d = list(sets.get("L_d", []))
    S = sets.get("S", {})
    L_p = sets.get("L_p", {})

    mappings = data["mappings"]
    n = mappings["n"]
    f_orig = mappings["f_original"]
    l_o = mappings.get("l_o", {})

    dat = data["data"]
    d = dat["d"]
    r = dat["r"]
    tau = dat["a"]
    dist = dat["d_cr"]
    ell_u = dat["ell_u"]
    w = dat["w"]
    psg = dat["psg"]
    sp = dat["sp"]
    t_nc = dat["t_nc"]
    v_o = dat["v_o"]
    v_u = dat["v_u"]
    ccoef = dat["c"]
    h = dat["h"]
    b = dat["b"]
    p_fuel = dat["p_fuel"]
    p_CO2 = dat["p_CO2"]
    kappa = dat["kappa"]
    C_max = dat["C_max"]
    ell_bar = dat.get("ell_bar", {})

    B0 = data.get("derived", {}).get("B0")
    if B0 is None:
        B0 = 0.0
        for l in L:
            f = f_orig[l]
            v0 = v_o[l][f]
            c1, c2, c3, c4 = ccoef[l][f]
            B0 += dist[l] * (
                c1 * v0 * v0
                + c2 * v0
                + c3 / (v0 * v0)
                + c4 / (v0 * v0 * v0)
            )

    L_idx = {l: i for i, l in enumerate(L)}
    F_idx = {f: j for j, f in enumerate(F)}

    model = gp.Model("P0179_flight_disruption")
    try:
        model.Params.NonConvex = 2
    except Exception:
        pass

    z = {}
    ell = {}
    v = {}
    t = {}
    q = {}
    U = {}
    R = {}
    H = {}
    B = {}

    for l in L:
        for f in F:
            key = (l, f)
            idx = f"{L_idx[l]}_{F_idx[f]}"
            z[key] = model.addVar(vtype=GRB.BINARY, name=f"z_{idx}")
            ell[key] = model.addVar(lb=0.0, name=f"ell_{idx}")
            v[key] = model.addVar(lb=0.0, name=f"v_{idx}")
            t[key] = model.addVar(lb=0.0, name=f"t_{idx}")
            q[key] = model.addVar(lb=0.0, name=f"q_{idx}")
            U[key] = model.addVar(lb=0.0, name=f"U_{idx}")
            R[key] = model.addVar(lb=0.0, name=f"R_{idx}")
            H[key] = model.addVar(lb=0.0, name=f"H_{idx}")
            B[key] = model.addVar(lb=-GRB.INFINITY, name=f"B_{idx}")

    x = {}
    for l in L:
        for j in S.get(l, []):
            if j not in L_idx:
                continue
            idx = f"{L_idx[l]}_{L_idx[j]}"
            x[l, j] = model.addVar(vtype=GRB.BINARY, name=f"x_{idx}")

    A = {}
    D = {}
    s = {}
    for l in L:
        idx = L_idx[l]
        A[l] = model.addVar(lb=-GRB.INFINITY, name=f"A_{idx}")
        D[l] = model.addVar(lb=0.0, name=f"D_{idx}")
        s[l] = model.addVar(lb=0.0, name=f"s_{idx}")

    ell_given = {}
    for l in L_d:
        val = ell_bar.get(l, 0.0)
        idx = L_idx[l]
        ell_given[l] = model.addVar(lb=val, ub=val, name=f"ell_given_{idx}")

    for l in L:
        model.addConstr(
            gp.quicksum(z[l, f] for f in F) == 1,
            name=f"assign_{L_idx[l]}",
        )

    for p in P:
        if p in l_o:
            l0 = l_o[p]
            model.addConstr(
                z[l0, f_orig[l0]] == 1,
                name=f"first_type_{p}",
            )

    for l in L:
        for f in F:
            key = (l, f)
            idx = f"{L_idx[l]}_{F_idx[f]}"
            model.addConstr(
                ell[key] <= ell_u[l] * z[key],
                name=f"delay_ub_{idx}",
            )
            model.addConstr(
                v[key] >= v_o[l][f] * z[key],
                name=f"v_lb_{idx}",
            )
            model.addConstr(
                v[key] <= v_u[l][f] * z[key],
                name=f"v_ub_{idx}",
            )
            model.addConstr(
                v[key] * t[key] == dist[l] * z[key],
                name=f"v_t_{idx}",
            )
            model.addConstr(
                v[key] * q[key] == z[key],
                name=f"v_q_{idx}",
            )
            model.addConstr(
                q[key] <= (1.0 / v_o[l][f]) * z[key],
                name=f"q_ub_{idx}",
            )
            model.addConstr(
                U[key] == v[key] * v[key],
                name=f"U_def_{idx}",
            )
            model.addConstr(
                R[key] == q[key] * q[key],
                name=f"R_def_{idx}",
            )
            model.addConstr(
                H[key] == R[key] * q[key],
                name=f"H_def_{idx}",
            )
            c1, c2, c3, c4 = ccoef[l][f]
            model.addConstr(
                B[key]
                == dist[l]
                * (
                    c1 * U[key]
                    + c2 * v[key]
                    + c3 * R[key]
                    + c4 * H[key]
                ),
                name=f"B_def_{idx}",
            )

    for l in L:
        model.addConstr(
            A[l]
            == d[l]
            - r[l]
            + gp.quicksum(
                ell[l, f] + t[l, f] + t_nc[l][f] * z[l, f]
                for f in F
            ),
            name=f"A_def_{L_idx[l]}",
        )
        model.addConstr(
            D[l] >= A[l],
            name=f"D_ge_A_{L_idx[l]}",
        )
        model.addConstr(
            s[l] <= psg[l] - gp.quicksum(b[f] * z[l, f] for f in F),
            name=f"s_ub_{L_idx[l]}",
        )

    model.addConstr(
        (
            gp.quicksum(B[l, f] for l in L for f in F) - B0
        )
        * kappa
        <= C_max,
        name="emissions_cap",
    )

    for p in P:
        model.addConstr(
            gp.quicksum(
                x[l, j]
                for l in L_p.get(p, [])
                for j in S.get(l, [])
                if (l, j) in x
            )
            <= 1,
            name=f"chain_swap_{p}",
        )

    out_expr = {}
    for l in L:
        out_expr[l] = gp.quicksum(
            x[l, j] for j in S.get(l, []) if (l, j) in x
        )
        model.addConstr(
            out_expr[l] <= 1,
            name=f"flight_swap_{L_idx[l]}",
        )

    for l in L:
        for j in S.get(l, []):
            if (l, j) in x and (j, l) in x:
                model.addConstr(
                    x[l, j] == x[j, l],
                    name=f"recip_{L_idx[l]}_{L_idx[j]}",
                )

    for l in L:
        for f in F:
            model.addConstr(
                z[n[l], f] - z[l, f] <= out_expr[l],
                name=f"succ_diff1_{L_idx[l]}_{F_idx[f]}",
            )
            model.addConstr(
                z[l, f] - z[n[l], f] <= out_expr[l],
                name=f"succ_diff2_{L_idx[l]}_{F_idx[f]}",
            )

    for l in L:
        for j in S.get(l, []):
            if (l, j) in x:
                model.addConstr(
                    z[n[j], f_orig[l]] >= x[l, j],
                    name=f"swap_type1_{L_idx[l]}_{L_idx[j]}",
                )
                model.addConstr(
                    z[n[l], f_orig[j]] >= x[l, j],
                    name=f"swap_type2_{L_idx[l]}_{L_idx[j]}",
                )

    for i in L:
        ni = n[i]
        checks = [i] + list(S.get(i, []))
        for k in checks:
            g = f_orig[k]
            lhs = (
                d[ni] * z[ni, g]
                + ell[ni, g]
                + (r[k] + ell_u[k] + tau[k]) * (1 - z[ni, g])
            )
            rhs = (
                (d[k] + tau[k]) * z[k, g]
                + ell[k, g]
                + t[k, g]
                + t_nc[k][g] * z[k, g]
            )
            model.addConstr(
                lhs >= rhs,
                name=f"turn1_{L_idx[i]}_{L_idx[k]}",
            )

    for i in L:
        ni = n[i]
        for f in F:
            if f == f_orig[i]:
                continue
            lhs = d[ni] * z[ni, f] + ell[ni, f]
            rhs = (
                (d[i] + tau[i]) * z[i, f]
                + ell[i, f]
                + t[i, f]
                + t_nc[i][f] * z[i, f]
            )
            model.addConstr(
                lhs >= rhs,
                name=f"turn2_{L_idx[i]}_{F_idx[f]}",
            )

    fuel_rate = p_fuel + p_CO2 * kappa

    objective = (
        gp.quicksum(w[l] * D[l] for l in L)
        + fuel_rate
        * (gp.quicksum(B[l, f] for l in L for f in F) - B0)
        + gp.quicksum(h[l][j] * x[l, j] for (l, j) in x)
        + gp.quicksum(sp[l] * s[l] for l in L)
    )
    model.setObjective(objective, GRB.MINIMIZE)

    context = {
        "L": L,
        "F": F,
        "P": P,
        "L_d": L_d,
        "S": S,
        "L_p": L_p,
        "n": n,
        "f_orig": f_orig,
        "l_o": l_o,
        "z": z,
        "x": x,
        "ell": ell,
        "v": v,
        "t": t,
        "q": q,
        "U": U,
        "R": R,
        "H": H,
        "B": B,
        "A": A,
        "D": D,
        "s": s,
        "ell_given": ell_given,
        "B0": B0,
        "fuel_rate": fuel_rate,
    }
    return model, context


def extract_solution(model, context, data):
    L = context["L"]
    F = context["F"]
    L_d = context["L_d"]

    z = context["z"]
    x = context["x"]
    ell = context["ell"]
    v = context["v"]
    t = context["t"]
    q = context["q"]
    U = context["U"]
    R = context["R"]
    H = context["H"]
    B = context["B"]
    A = context["A"]
    D = context["D"]
    s = context["s"]
    ell_given = context["ell_given"]

    def fval(var):
        return float(var.X)

    def bval(var):
        return int(round(var.X))

    z_out = {l: {f: bval(z[l, f]) for f in F} for l in L}

    x_out = {l: {} for l in L}
    for (l, j), var in x.items():
        x_out[l][j] = bval(var)

    ell_out = {l: {f: fval(ell[l, f]) for f in F} for l in L}
    v_out = {l: {f: fval(v[l, f]) for f in F} for l in L}
    t_out = {l: {f: fval(t[l, f]) for f in F} for l in L}
    q_out = {l: {f: fval(q[l, f]) for f in F} for l in L}
    U_out = {l: {f: fval(U[l, f]) for f in F} for l in L}
    R_out = {l: {f: fval(R[l, f]) for f in F} for l in L}
    H_out = {l: {f: fval(H[l, f]) for f in F} for l in L}
    B_out = {l: {f: fval(B[l, f]) for f in F} for l in L}

    A_out = {l: fval(A[l]) for l in L}
    D_out = {l: fval(D[l]) for l in L}
    s_out = {l: fval(s[l]) for l in L}
    ell_given_out = {l: fval(ell_given[l]) for l in L_d if l in ell_given}

    return {
        "objective_value": float(model.ObjVal),
        "variables": {
            "z": z_out,
            "x": x_out,
            "ell": ell_out,
            "v": v_out,
            "t": t_out,
            "q": q_out,
            "U": U_out,
            "R": R_out,
            "H": H_out,
            "B": B_out,
            "A": A_out,
            "D": D_out,
            "s": s_out,
            "ell_given": ell_given_out,
        },
    }
