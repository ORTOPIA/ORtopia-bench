from solver_support import checked_optimize
"""
RHMILP electric-bus scheduling model from 02_mathematical_model.tex.
Implements the rolling-horizon MIP (service slots I_bhk, deviations G, charge phi).
No reinforcement-learning training loop.
"""
import json
import time as time_module
import gurobipy as gp
from gurobipy import GRB

GRB_STATUS = {
    1: "LOADED", 2: "OPTIMAL", 3: "INFEASIBLE", 4: "INF_OR_UNBD",
    5: "UNBOUNDED", 6: "CUTOFF", 7: "ITERATION_LIMIT", 8: "NODE_LIMIT",
    9: "TIME_LIMIT", 10: "SOLUTION_LIMIT", 11: "INTERRUPTED", 12: "NUMERIC",
    13: "SUBOPTIMAL", 14: "INPROGRESS", 15: "USER_OBJ_LIMIT",
}


def _time_limit(data):
    name = str(data.get("_instance_file", "")).lower()
    meta = data.get("_metadata") or {}
    scale = str(data.get("size") or data.get("scale") or meta.get("scale") or "").lower()
    blob = name + " " + scale
    if "small" in blob:
        return 120
    if "medium" in blob or "large" in blob or "sample" in blob:
        return 60
    return 120


def solve(data):
    start = time_module.time()
    try:
        sets = data["sets"]
        params = data["parameters"]
        buses = list(sets["B"])
        routes = list(sets["K"])
        headway_slots = list(sets["Q"])
        formations = list(params.get("N", list(range(1, len(headway_slots) + 1))))
        piles = list(sets.get("Psi", []))
        # Charging-opportunity index set Y^I. One window per pile, or an explicit list.
        if "YI" in sets:
            YI = list(sets["YI"])
        elif "YI" in params:
            YI = list(params["YI"])
        else:
            YI = list(piles) if piles else ["Y0"]

        penalties = params["penalty_coefficients"]
        Cs = float(penalties["Cs"])
        Cd = float(penalties["Cd"])
        rho1 = float(penalties["rho1"])
        rho2 = float(penalties["rho2"])
        big_M = float(params["M"])
        v = float(params.get("v", 10.0))
        zeta = float(params["zeta"])
        W = float(params["W"])
        tau = float(params.get("tau", params.get("tau_ratio", 0.1)))
        S_k = params["S_k"]
        a_k = params["a_k"]
        mu_s = params.get("mu_s") or {k: float(params.get("mu_s_default", 8.0)) for k in routes}
        mu_d = params.get("mu_d") or {k: float(params.get("mu_d_default", 4.0)) for k in routes}
        n_slots = len(headway_slots)
        slot_pos = {h: idx + 1 for idx, h in enumerate(headway_slots)}

        model = gp.Model("EB_RHMILP")
        model.Params.OutputFlag = 0
        model.Params.TimeLimit = 3600

        I = model.addVars(buses, headway_slots, routes, vtype=GRB.BINARY, name="I")
        kappa = model.addVars(headway_slots, routes, vtype=GRB.BINARY, name="kappa")
        Nvar = model.addVars(formations, routes, vtype=GRB.BINARY, name="N")
        nu = model.addVars(buses, YI, vtype=GRB.BINARY, name="nu")

        Gs = model.addVars(routes, lb=0.0, name="Gs")
        Gd = model.addVars(routes, lb=0.0, name="Gd")
        Gb = model.addVar(lb=0.0, name="Gb")
        phi = model.addVars(buses, lb=0.0, ub=100.0, name="phi")
        beta = {b: float(params["beta_b"][b]) for b in buses}
        Nk = model.addVars(routes, lb=0.0, name="Nk")
        Pk = model.addVars(routes, lb=0.0, name="Pk")
        gammaH = model.addVars(headway_slots, routes, lb=0.0, name="gammaH")
        gammaB = model.addVars(buses, lb=0.0, name="gammaB")
        lamB = {b: float(params["lambda_b"][b]) for b in buses}
        gammaC = {i: j*v/len(YI) for j,i in enumerate(YI)}
        lamC = {i: (j+1)*v/len(YI) for j,i in enumerate(YI)}
        model.update()

        # Objective: C^s G^s + C^d G^d - rho1 sum phi + rho2 G^b
        model.setObjective(
            gp.quicksum(Cs * Gs[k] for k in routes)
            + gp.quicksum(Cd * Gd[k] for k in routes)
            - rho1 * gp.quicksum(phi[b] for b in buses)
            + rho2 * Gb,
            GRB.MINIMIZE,
        )

        for k in routes:
            served = gp.quicksum(kappa[h, k] for h in headway_slots)
            assigned = gp.quicksum(I[b, h, k] for b in buses for h in headway_slots)
            sk = float(S_k[k])
            ak = float(a_k[k])
            model.addConstr(sk - served <= Gs[k], name=f"Gs_hi_{k}")
            model.addConstr(served - sk <= Gs[k], name=f"Gs_lo_{k}")
            dead = assigned - served
            model.addConstr(ak - dead <= Gd[k], name=f"Gd_hi_{k}")
            model.addConstr(dead - ak <= Gd[k], name=f"Gd_lo_{k}")

            # (100 - phi - beta) - M[1 - (I_bhk - 2 kappa)] <= G^b
            for b in buses:
                for h in headway_slots:
                    indicator_gap = 1 - (I[b, h, k] - 2 * kappa[h, k])
                    model.addConstr(
                        (100 - phi[b] - beta[b]) - big_M * indicator_gap <= Gb,
                        name=f"Gb_{b}_{h}_{k}",
                    )

        for b in buses:
            model.addConstr(
                gp.quicksum(I[b, h, k] for h in headway_slots for k in routes) <= 1,
                name=f"one_slot_{b}",
            )

        for k in routes:
            for idx, h in enumerate(headway_slots):
                used = gp.quicksum(I[b, h, k] for b in buses)
                model.addConstr(used <= 1, name=f"slot_cap_{h}_{k}")
                if idx + 1 < n_slots:
                    h2 = headway_slots[idx + 1]
                    nxt = gp.quicksum(I[b, h2, k] for b in buses)
                    model.addConstr(nxt <= used, name=f"prefix_{h}_{k}")

            assigned = gp.quicksum(I[b, h, k] for b in buses for h in headway_slots)
            model.addConstr(
                assigned == gp.quicksum(n * Nvar[n, k] for n in formations),
                name=f"fleet_count_{k}",
            )
            model.addConstr(Nk[k] == assigned, name=f"Nk_{k}")
            model.addConstr(
                gp.quicksum(Nvar[n, k] for n in formations) <= 1,
                name=f"one_form_{k}",
            )
            model.addConstr(
                Pk[k] == gp.quicksum((v / float(n)) * Nvar[n, k] for n in formations),
                name=f"headway_{k}",
            )

            for h in headway_slots:
                used = gp.quicksum(I[b, h, k] for b in buses)
                hp = float(slot_pos[h])
                # gamma = P*(h-0.5) if the slot is used, else gamma = v
                model.addConstr(
                    v * (1 - used) - big_M * used <= gammaH[h, k],
                    name=f"gH_lo1_{h}_{k}",
                )
                model.addConstr(
                    gammaH[h, k] <= Pk[k] * (hp - 0.5) + big_M * (1 - used),
                    name=f"gH_hi1_{h}_{k}",
                )
                model.addConstr(
                    Pk[k] * (hp - 0.5) - big_M * (1 - used) <= gammaH[h, k],
                    name=f"gH_lo2_{h}_{k}",
                )
                model.addConstr(
                    gammaH[h, k] <= v * (1 - used) + big_M * used,
                    name=f"gH_hi2_{h}_{k}",
                )
                for b in buses:
                    model.addConstr(
                        gammaH[h, k] - big_M * (1 - I[b, h, k]) <= gammaB[b],
                        name=f"gB_lo_{b}_{h}_{k}",
                    )
                    model.addConstr(
                        gammaB[b] <= gammaH[h, k] + big_M * (1 - I[b, h, k]),
                        name=f"gB_hi_{b}_{h}_{k}",
                    )
                    model.addConstr(
                        lamB[b] - big_M * (1 - I[b, h, k]) <= gammaH[h, k],
                        name=f"lam_{b}_{h}_{k}",
                    )
                    # energy: zeta*((1+tau)*mu_s*kappa + mu_d*(1-kappa)) <= beta+phi <= 100
                    cons = zeta * (
                        (1.0 + tau) * float(mu_s[k]) * kappa[h, k]
                        + float(mu_d[k]) * (1 - kappa[h, k])
                    )
                    model.addConstr(
                        cons - big_M * (1 - I[b, h, k]) <= beta[b] + phi[b],
                        name=f"energy_{b}_{h}_{k}",
                    )
            model.addConstr(
                gp.quicksum(kappa[h, k] for h in headway_slots) <= assigned,
                name=f"kappa_le_I_{k}",
            )
            for h in headway_slots:
                model.addConstr(
                    -big_M * (1 - kappa[h, k]) + float(slot_pos[h])
                    <= gp.quicksum(I[b, h1, k] for b in buses for h1 in headway_slots),
                    name=f"kappa_rank_{h}_{k}",
                )

        for b in buses:
            model.addConstr(beta[b] + phi[b] <= 100, name=f"soc_cap_{b}")

        for b in buses:
            used_b = gp.quicksum(I[b, h, k] for h in headway_slots for k in routes)
            model.addConstr(
                v * (1 - used_b) - big_M * used_b <= gammaB[b],
                name=f"gB_idle_lo_{b}",
            )
            model.addConstr(
                gammaB[b] <= v * (1 - used_b) + big_M * used_b,
                name=f"gB_idle_hi_{b}",
            )

        nY = max(len(YI), 1)
        for i in YI:
            model.addConstr(gp.quicksum(nu[b, i] for b in buses) <= len(piles),
                            name=f"pile_cap_{i}")
            for b in buses:
                # nu <= max{0, gammaC - lambda_b} and nu <= max{0, -lambdaC + gammaB}
                model.addConstr(
                    gammaC[i] - lamB[b] >= nu[b, i] - big_M * (1 - nu[b, i]),
                    name=f"nu_win1_{b}_{i}",
                )
                model.addConstr(
                    -lamC[i] + gammaB[b] >= nu[b, i] - big_M * (1 - nu[b, i]),
                    name=f"nu_win2_{b}_{i}",
                )
        for b in buses:
            model.addConstr(
                phi[b] <= (v * W / nY) * gp.quicksum(nu[b, i] for i in YI),
                name=f"phi_cap_{b}",
            )

        checked_optimize(model, data)
        solve_time = time_module.time() - start
        status = GRB_STATUS.get(model.Status, str(model.Status))
        if model.SolCount > 0:
            gap = 0.0 if model.Status == GRB.OPTIMAL else float(model.MIPGap)
            assignments = []
            for b in buses:
                for h in headway_slots:
                    for k in routes:
                        if I[b, h, k].X > 0.5:
                            assignments.append({"bus": b, "slot": h, "route": k,
                                                "deadhead": int(kappa[h, k].X < 0.5)})
            solution = {
                "assignments": assignments,
                "G_s": {k: Gs[k].X for k in routes},
                "G_d": {k: Gd[k].X for k in routes},
                "G_b": Gb.X,
                "phi": {b: phi[b].X for b in buses},
                "beta": dict(beta),
                "formation": {
                    k: next((int(n) for n in formations if Nvar[n, k].X > 0.5), None)
                    for k in routes
                },
            }
            return {
                "status": "Optimal" if model.Status == GRB.OPTIMAL else status,
                "objective": model.ObjVal,
                "solve_time": solve_time,
                "gap": gap,
                "solution": solution,
                'validation':getattr(model,'_full_constraint_validation',None),
                'decision_values':{v.VarName:v.X for v in model.getVars()},
            }
        return {
            "status": status,
            "objective": None,
            "solve_time": solve_time,
            "gap": None,
            "solution": None,
        }
    except Exception as exc:
        import traceback
        return {
            "status": "Error",
            "objective": None,
            "solve_time": time_module.time() - start,
            "gap": None,
            "solution": None,
            "error": str(exc),
            "traceback": traceback.format_exc(),
        }


