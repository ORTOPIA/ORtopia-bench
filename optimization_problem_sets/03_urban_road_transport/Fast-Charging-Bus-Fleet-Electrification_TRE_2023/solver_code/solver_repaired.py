"""
Electric Bus Network Design -- Gurobi ILP Solver
=================================================
Partial common-constraint corrections; public solve blocks missing fixed-model definitions.
Original draft claimed to implement (2-66) from the paper
"1-s2.0-S1366554523000534-main" for electric bus fleet assignment,
charging infrastructure siting, and power station planning.

Decision variables:
    n_brbc, y_rbc, y_r, y_s_rbc, y_bc, y_jrbc, y_s_jrbc, ns_j,
    alpha_jc, nc_jc, np_jc, beta_t, gamma_tj, Z_r, nv_rb, y_rb,
    nc_ct_jrc, nc_b_jrc, nc_jrc, eta_jrc1, eta_jrc2, xi_jrc, xi_jrbc
"""

import json
import time
import math
import os

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)



def _solve_budget(data, budget_index, deadline=None, budget_hook=None) -> dict:
    """Solve the Electric Bus Network Design ILP using Gurobi.

    Parameters
    ----------
    instance_path : str
        Path to the JSON instance file.

    Returns
    -------
    dict
        Dictionary with status, objective_value, solve_time, and key
        variable values.
    """
    wall_start = time.time()
    if deadline is None:deadline=time.monotonic()+3600
    if time.monotonic()>=deadline:
        return {'status':'TIME_LIMIT_NO_SOLUTION','objective_value':None,'budget_index':budget_index,'validation':{'passed':False,'reason':'Shared input deadline exhausted before budget branch'}}

    # ==================================================================
    # 1. LOAD INSTANCE
    # ==================================================================

    routes_data = data["routes"]
    bus_types_data = data["bus_types"]
    charger_types_data = data["charger_types"]
    stops_data = data["stops"]
    substations_data = data["substations"]
    fcs = data["feasible_charging_scenarios"]
    cost_limits_data = data["cost_limits"]
    existing_trad = data["existing_traditional_buses"]
    trad_caps = data["traditional_bus_capacities"]
    conn_costs = data["connection_costs"]
    cost_params = data["cost_parameters"]
    op_hours = data["operational_hours_per_day"]
    days_year = data["days_per_year"]

    # Use the most generous cost‑limit set
    cc_limit = cost_limits_data[budget_index]["cc"]
    uoc_limit = cost_limits_data[budget_index]["uoc"]

    # ==================================================================
    # 2. INDEX SETS
    # ==================================================================

    # --- Routes -------------------------------------------------------
    R = [r["route_id"] for r in routes_data]
    rinfo = {}
    for rd in routes_data:
        rid = rd["route_id"]
        rinfo[rid] = {
            "origin": rd["origin"],
            "lt": rd["lt_r_ut_r"][0],                  # min headway (min)
            "ut": rd["lt_r_ut_r"][1],                  # max headway (min)
            "ev": rd["existing_vehicles"],
            "stops": rd["stop_sequence"],
            "dists": rd["interstop_distances_km"],
            "len_km": sum(rd["interstop_distances_km"]),
        }

    # --- Electric bus types -------------------------------------------
    B = [b["type_id"] for b in bus_types_data]
    binfo = {}
    for bd in bus_types_data:
        bid = bd["type_id"]
        binfo[bid] = {
            "cap": bd["cap_b"],
            "range": bd["max_range_km"],
            "ct_hr": bd["ct_b"],
            "ccost": bd["cbus_b"],
            "opcost": bd["vc_b"],
        }

    # --- Charger types ------------------------------------------------
    C = [c["type_id"] for c in charger_types_data]
    cinfo = {}
    for cd in charger_types_data:
        cid = cd["type_id"]
        cinfo[cid] = {
            "power": cd["p_c"],
            "plug_cc": cd["ccp_c"],
            "plug_oc": cd["vcp_c"],
        }

    # --- Traditional (non‑battery) bus types --------------------------
    V_types = list(trad_caps.keys())

    V_r: dict[int, list] = {}          # V_r[r] = trad types on route r
    nv0: dict[tuple, int] = {}         # nv0[r,v]
    for r in R:
        V_r[r] = []
        for v in V_types:
            cnt = existing_trad[v]["count_per_route"].get(f"route_{r}", 0)
            nv0[r, v] = cnt
            if cnt > 0:
                V_r[r].append(v)

    # cap_b for ALL bus types (electric + traditional)
    cap_b: dict = {b: binfo[b]["cap"] for b in B}
    cap_b.update({v: trad_caps[v] for v in V_types})

    # --- Stops --------------------------------------------------------
    sinfo: dict = {}
    for s in stops_data:
        sid = s["stop_id"]
        sinfo[sid] = {
            "depot": s["is_depot"],
            "ecp": s["n_opj"],
            "mcp": s["u_pj"],
        }

    # Collect all stops referenced by scenarios
    all_scenario_stops: set = set()
    for _rk, rval in fcs.items():
        for _bk, bval in rval.items():
            for _ck, cval in bval.items():
                for sc in cval:
                    for st in sc["required_charging_stops"]:
                        all_scenario_stops.add(st)
    for st in all_scenario_stops:
        if st not in sinfo:
            raise ValueError('Scenario references absent stop data: '+str(st))

    N = list(sinfo.keys())
    D = [j for j in N if sinfo[j]["depot"]]
    ND = [j for j in N if not sinfo[j]["depot"]]   # non‑depot

    # --- Substations --------------------------------------------------
    T_all = [s["substation_id"] for s in substations_data]
    tinfo: dict = {}
    for sd in substations_data:
        tinfo[sd["substation_id"]] = {
            "pmax": sd["p_t"],
            "ccost": sd["ccpst"],
        }

    # ==================================================================
    # 3. PARSE FEASIBLE CHARGING SCENARIOS
    # ==================================================================
    B_r: dict[int, list] = {r: [] for r in R}
    C_b: dict[str, list] = {b: [] for b in B}
    B_rc: dict[tuple, list] = {}
    scenarios_data_parsed: dict[tuple, list] = {}
    n_rbc: dict[tuple, int] = {}
    S_rbc_s: dict[tuple, set] = {}
    l_rbc_s: dict[tuple, int] = {}

    for rkey, rval in fcs.items():
        r_id = int(rkey.split("_")[1])
        for bkey, bval in rval.items():
            b_id = bkey.replace("bus_", "")
            if b_id not in B_r[r_id]:
                B_r[r_id].append(b_id)
            for ckey, cval in bval.items():
                c_id = int(ckey.replace("charger_", ""))
                if c_id not in C_b[b_id]:
                    C_b[b_id].append(c_id)
                B_rc.setdefault((r_id, c_id), [])
                if b_id not in B_rc[r_id, c_id]:
                    B_rc[r_id, c_id].append(b_id)
                sc_list = []
                for sc in cval:
                    sid = sc["scenario_id"]
                    stops_sc = sc["required_charging_stops"]
                    sc_list.append((sid, stops_sc))
                    S_rbc_s[r_id, b_id, c_id, sid] = set(stops_sc)
                    l_rbc_s[r_id, b_id, c_id, sid] = len(stops_sc)
                scenarios_data_parsed[r_id, b_id, c_id] = sc_list
                n_rbc[r_id, b_id, c_id] = len(cval)

    # pi_r: non‑depot charging stops on route r (from scenarios)
    pi_r: dict[int, list] = {r: [] for r in R}
    for (r_id, _b, _c, _s), stops_set in S_rbc_s.items():
        for st in stops_set:
            if st not in pi_r[r_id]:
                pi_r[r_id].append(st)

    # R_jc (non‑depot): routes through stop j that use charger c
    R_jc_nd: dict[tuple, list] = {}
    for j in ND:
        for c in C:
            R_jc_nd[j, c] = []
    for r in R:
        for j in pi_r[r]:
            for b in B_r[r]:
                for c in C_b[b]:
                    R_jc_nd.setdefault((j, c), [])
                    if r not in R_jc_nd[j, c]:
                        R_jc_nd[j, c].append(r)

    # R_jc (depot): routes originating from depot j using charger c
    R_jc_d: dict[tuple, list] = {}
    for j in D:
        for c in C:
            R_jc_d[j, c] = []
            for r in R:
                if rinfo[r]["origin"] == j:
                    for b in B_r[r]:
                        if c in C_b[b]:
                            R_jc_d[j, c].append(r)
                            break

    # Valid (j,r,c) tuples for non‑depot linearisation variables
    valid_jrc: set = set()
    for j in ND:
        for c in C:
            for r in R_jc_nd.get((j, c), []):
                valid_jrc.add((j, r, c))

    # ==================================================================
    # 4. DERIVED PARAMETERS
    # ==================================================================
    p = data['completed_parameters']
    N_O={j for j in N if sinfo[j]['ecp']>0}; T_O=set(p['old_substations']); T_new=[t for t in T_all if t not in T_O];N_new=[j for j in N if j not in N_O]
    T_j={j:p['feasible_station_spots'][str(j)] for j in N};T_Oj={j:p['old_station_links'].get(str(j),[]) for j in N}
    u_pj={j:sinfo[j]['mcp'] for j in N}; U_CC=1;u_cc={c:1 for c in C}
    dem_r={r:p['demand_capacity'][str(r)] for r in R}
    u_brb={(r,b):math.ceil(dem_r[r]/cap_b[b]) for r in R for b in B_r[r]}
    if any(rd['existing_vehicles'].get(b,0) for rd in routes_data for b in B):
        raise ValueError('Old electric bus inputs require explicit old charger/route parameters; do not silently drop them')
    n_obrb={(r,b):0 for r in R for b in B};n_obrbc={(r,b,c):0 for r in R for b in B for c in C};B_O=set()
    n_odjc={(j,c):sinfo[j]['ecp'] if c==1 else 0 for j in N for c in C};n_opjc=dict(n_odjc)
    p_c={c:cinfo[c]['power'] for c in C};u_t={t:1 for t in T_all};p_t={t:tinfo[t]['pmax'] for t in T_all}
    csta={j:p['station_capital'][str(j)] for j in N};vcc={j:p['station_operating'][str(j)] for j in N}
    ccp={c:cinfo[c]['plug_cc'] for c in C};vcp={c:cinfo[c]['plug_oc'] for c in C};cbus={b:binfo[b]['ccost'] for b in B}
    ccpst=cost_params['substation_capital_cost'];cl={(t,j):0 if t in T_O and j in N_O else conn_costs['per_connection'] for t in T_all for j in N}
    L_r={r:p['cycle_minutes'][str(r)] for r in R}
    vc_brb={(r,b):p['bus_annual_cost'][str(r)][b] for r in R for b in B_r[r]}
    ctr={(j,b,c):p['charging_minutes'][str(j)][b][str(c)] for r in R for j in pi_r[r] for b in B_r[r] for c in C_b[b]}
    nc_max={(j,r,c):max([ctr.get((j,b,c),0)/rinfo[r]['lt'] for b in B_rc.get((r,c),[])]+[0]) for j,r,c in valid_jrc}
    noc_ct={(j,r,c):0 for j,r,c in valid_jrc}

    # ==================================================================
    # 5. CREATE GUROBI MODEL
    # ==================================================================
    model = gp.Model("ElectricBusNetworkDesign")
    model.Params.TimeLimit = 3600
    model.Params.Threads = 2
    model.Params.OutputFlag = 1
    model.Params.MIPGap = 0.0001

    # ==================================================================
    # 6. DECISION VARIABLES
    # ==================================================================

    # ---- n_brbc  (Eq 50) -------------------------------------------
    n_brbc = {}
    for r in R:
        for b in B_r[r]:
            for c in C_b[b]:
                n_brbc[r, b, c] = model.addVar(
                    lb=0, ub=u_brb[r, b], vtype=GRB.INTEGER,
                    name=f"n_{r}_{b}_{c}")

    # ---- y_rbc  (Eq 59) ---------------------------------------------
    y_rbc = {}
    for r in R:
        for b in B_r[r]:
            for c in C_b[b]:
                y_rbc[r, b, c] = model.addVar(
                    vtype=GRB.BINARY, name=f"yrbc_{r}_{b}_{c}")

    # ---- y_r  (Eq 52) -----------------------------------------------
    y_r = {}
    for r in R:
        y_r[r] = model.addVar(vtype=GRB.BINARY, name=f"yr_{r}")

    # ---- y_s_rbc  (Eq 66) -------------------------------------------
    ys_rbc = {}
    for (r, b, c), n_sc in n_rbc.items():
        for s in range(1, n_sc + 1):
            ys_rbc[r, b, c, s] = model.addVar(
                vtype=GRB.BINARY, name=f"ysrbc_{r}_{b}_{c}_{s}")

    # ---- y_bc  (b not in B_O) ----------------------------------------
    y_bc = {}
    for b in B:
        if b not in B_O:
            for c in C_b.get(b, []):
                y_bc[b, c] = model.addVar(
                    vtype=GRB.BINARY, name=f"ybc_{b}_{c}")

    # ---- y_jrbc ------------------------------------------------------
    y_jrbc = {}
    for r in R:
        for j in pi_r[r]:
            for b in B_r[r]:
                for c in C_b[b]:
                    y_jrbc[j, r, b, c] = model.addVar(
                        vtype=GRB.BINARY, name=f"yjrbc_{j}_{r}_{b}_{c}")

    # ---- y_s_jrbc  (Eq 64, 65) – only valid (j in S^s) --------------
    ys_jrbc = {}
    for r in R:
        for b in B_r[r]:
            for c in C_b[b]:
                if (r, b, c) in n_rbc:
                    for s in range(1, n_rbc[r, b, c] + 1):
                        req = S_rbc_s.get((r, b, c, s), set())
                        for j in req:
                            ys_jrbc[j, r, b, c, s] = model.addVar(
                                vtype=GRB.BINARY,
                                name=f"ysjrbc_{j}_{r}_{b}_{c}_{s}")

    # ---- ns_j  (Eq 57) ----------------------------------------------
    ns = {}
    for j in N:
        if j in N_O:
            ns[j] = model.addVar(lb=0, ub=0, vtype=GRB.BINARY,
                                 name=f"ns_{j}")
        else:
            ns[j] = model.addVar(vtype=GRB.BINARY, name=f"ns_{j}")

    # ---- alpha_jc  (Eq 60) ------------------------------------------
    alpha = {}
    for j in D:
        for c in C:
            if j in N_O:
                alpha[j, c] = model.addVar(lb=0, ub=0, vtype=GRB.BINARY,
                                           name=f"alpha_{j}_{c}")
            else:
                alpha[j, c] = model.addVar(vtype=GRB.BINARY,
                                           name=f"alpha_{j}_{c}")

    # ---- nc_jc  (Eq 53 / 55) ----------------------------------------
    # Preserve integer infrastructure domains; infeasibility is not a reason to relax them.
    nc_jc = {}
    for j in N:
        for c in C:
            if j in D and j in N_O:
                ub_nc = 0
                vt = GRB.INTEGER
            elif j in D:
                ub_nc = max(0, u_cc[c] - n_odjc[j, c])
                vt = GRB.INTEGER
            else:
                ub_nc = max(0, u_pj[j] * u_cc[c] - n_odjc[j, c])
                vt = GRB.INTEGER            # fixed decision-domain declaration
            nc_jc[j, c] = model.addVar(
                lb=0, ub=ub_nc, vtype=vt,
                name=f"ncjc_{j}_{c}")

    # ---- np_jc  (Eq 54 / 56) ----------------------------------------
    np_jc = {}
    for j in N:
        for c in C:
            if j in D and j in N_O:
                np_jc[j, c] = model.addVar(lb=0, ub=0, vtype=GRB.BINARY,
                                           name=f"npjc_{j}_{c}")
            elif j in D:
                np_jc[j, c] = model.addVar(vtype=GRB.BINARY,
                                           name=f"npjc_{j}_{c}")
            else:
                ub_np = max(0, u_pj[j] - n_opjc[j, c])
                np_jc[j, c] = model.addVar(
                    lb=0, ub=ub_np, vtype=GRB.INTEGER,
                    name=f"npjc_{j}_{c}")

    # ---- beta_t  (Eq 45 / 47) ---------------------------------------
    beta = {}
    for t in T_all:
        if t in T_O:
            beta[t] = model.addVar(lb=1, ub=1, vtype=GRB.BINARY,
                                   name=f"beta_{t}")
        else:
            beta[t] = model.addVar(vtype=GRB.BINARY, name=f"beta_{t}")

    # ---- gamma_tj  (Eq 46 / 48) -------------------------------------
    gamma = {}
    for t in T_all:
        for j in N:
            if j in T_Oj and t in T_Oj[j]:
                gamma[t, j] = model.addVar(lb=1, ub=1, vtype=GRB.BINARY,
                                           name=f"gamma_{t}_{j}")
            else:
                gamma[t, j] = model.addVar(vtype=GRB.BINARY,
                                           name=f"gamma_{t}_{j}")

    # ---- Z_r  (Eq 49) -----------------------------------------------
    Z = {}
    for r in R:
        Z[r] = model.addVar(lb=0, ub=dem_r[r], vtype=GRB.CONTINUOUS,
                            name=f"Z_{r}")

    # ---- nv_rb  (Eq 51) ---------------------------------------------
    nv = {}
    for r in R:
        for v in V_r[r]:
            nv[r, v] = model.addVar(lb=0, ub=nv0[r, v], vtype=GRB.INTEGER,
                                    name=f"nv_{r}_{v}")

    # ---- y_rb  (Eq 58) ----------------------------------------------
    y_rb = {}
    for r in R:
        for b in B_r[r]:
            y_rb[r, b] = model.addVar(vtype=GRB.BINARY,
                                      name=f"yrb_{r}_{b}")

    # ---- nc_ct_jrc  (Eq 61) -----------------------------------------
    nc_ct = {}
    for (j, r, c) in valid_jrc:
        nc_ct[j, r, c] = model.addVar(
            lb=0, ub=nc_max.get((j, r, c), 100), vtype=GRB.INTEGER,
            name=f"ncct_{j}_{r}_{c}")

    # ---- nc_b_jrc  (Eq 62) ------------------------------------------
    nc_b = {}
    for (j, r, c) in valid_jrc:
        ub_val = sum(u_brb.get((r, b), 0) + n_obrb.get((r, b), 0)
                     for b in B_r[r])
        nc_b[j, r, c] = model.addVar(
            lb=0, ub=ub_val, vtype=GRB.INTEGER,
            name=f"ncb_{j}_{r}_{c}")

    # ---- nc_jrc  (Eq 63) --------------------------------------------
    nc_jrc = {}
    for (j, r, c) in valid_jrc:
        ub1 = u_pj.get(j, 4) * u_cc[c]
        ub2 = nc_max.get((j, r, c), ub1)
        nc_jrc[j, r, c] = model.addVar(
            lb=0, ub=min(ub1, ub2), vtype=GRB.INTEGER,
            name=f"ncjrc_{j}_{r}_{c}")

    # ---- eta_jrc1 / eta_jrc2  (Eq 37) --------------------------------
    eta1 = {}
    eta2 = {}
    for key in valid_jrc:
        eta1[key] = model.addVar(vtype=GRB.BINARY, name=f"eta1_{key[0]}_{key[1]}_{key[2]}")
        eta2[key] = model.addVar(vtype=GRB.BINARY, name=f"eta2_{key[0]}_{key[1]}_{key[2]}")

    # ---- xi_jrc / xi_jrbc  (Eq 42) ----------------------------------
    xi = {}
    xi_b = {}
    for (j, r, c) in valid_jrc:
        xi[j, r, c] = model.addVar(vtype=GRB.BINARY,
                                   name=f"xi_{j}_{r}_{c}")
        for b in B_rc.get((r, c), []):
            xi_b[j, r, b, c] = model.addVar(
                vtype=GRB.BINARY, name=f"xib_{j}_{r}_{b}_{c}")

    model.update()

    # ==================================================================
    # 7. OBJECTIVE  (maximise)
    # ==================================================================
    obj = gp.LinExpr()

    # Term 1: sum_r [ Z_r  -  sum_{v in V_r} nv_rv * cap_v / dem_r ]
    for r in R:
        obj += Z[r]
        for v in V_r[r]:
            obj -= nv[r, v] * cap_b[v] / dem_r[r]

    # Term 2:  - sum_{j,c} nc_jc / (|N| * sum_c u_cc)
    denom2 = len(N) * sum(u_cc[c] for c in C)
    if denom2 > 0:
        for j in N:
            for c in C:
                obj -= nc_jc[j, c] / denom2

    # Term 3:  - sum_{j,c} np_jc / sum_j u_pj
    denom3 = sum(u_pj[j] for j in N)
    if denom3 > 0:
        for j in N:
            for c in C:
                obj -= np_jc[j, c] / denom3

    # Term 4:  - sum_{t in T\T_O} beta_t / |T|
    denom4 = max(len(T_all), 1)
    for t in T_new:
        obj -= beta[t] / denom4

    # Term 5:  - sum_{j in N\N_O, t in T_j} gamma_tj / (|N|*|T|)
    denom5 = max(len(N) * len(T_all), 1)
    for j in N_new:
        for t in T_j[j]:
            obj -= gamma[t, j] / denom5

    model.setObjective(obj, GRB.MAXIMIZE)

    # ==================================================================
    # 8. CONSTRAINTS
    # ==================================================================

    # ---- Eq 2: Capital cost ------------------------------------------
    cap_e = gp.LinExpr()
    for j in N:
        cap_e += csta[j] * ns[j]
    for j in N:
        for c in C:
            cap_e += ccp[c] * np_jc[j, c]
    for r in R:
        for b in B_r[r]:
            for c in C_b[b]:
                cap_e += cbus[b] * n_brbc[r, b, c]
    for t in T_new:
        cap_e += ccpst * beta[t]
    for t in T_new:
        for j in N_new:
            cap_e += cl[t, j] * gamma[t, j]
    model.addConstr(cap_e <= cc_limit, "Eq2")

    # ---- Eq 3: Operational cost --------------------------------------
    var_e = gp.LinExpr()
    for j in N:
        var_e += vcc[j] * ns[j]
        for c in C:
            var_e += vcp[c] * np_jc[j, c]
    for r in R:
        for b in B_r[r]:
            cost_per_bus = vc_brb.get((r, b), 0)
            var_e += cost_per_bus  # fixed (3) uses vc_brb as a parameter term
    model.addConstr(var_e <= uoc_limit, "Eq3")

    # ---- Eq 4: Power demand at each stop -----------------------------
    for j in N:
        lhs = gp.quicksum(
            (nc_jc[j, c] + n_odjc[j, c]) * p_c[c] for c in C)
        rhs = gp.quicksum(
            u_t[t] * p_t[t] * beta[t] for t in T_j[j])
        model.addConstr(lhs <= rhs, f"Eq4_{j}")

    # Eq5 is equality, not a multiple-stop activation relaxation.
    for t in T_all:
        model.addConstr(beta[t] == gp.quicksum(gamma[t,j] for j in N), f"Eq5_{t}")

    # ---- Eq 6: Old electric bus charging consistency (B_O empty) -----
    # No old electric buses in this instance – no constraints generated.

    # ---- Eq 7  -------------------------------------------------------
    for b in B:
        if b not in B_O:
            for c in C_b.get(b, []):
                if (b, c) in y_bc:
                    s = gp.quicksum(y_rbc[r, b, c] for r in R
                                    if (r, b, c) in y_rbc)
                    model.addConstr(y_bc[b, c] <= s, f"Eq7_{b}_{c}")

    # ---- Eq 8  -------------------------------------------------------
    for b in B:
        if b not in B_O:
            for c in C_b.get(b, []):
                if (b, c) in y_bc:
                    s = gp.quicksum(y_rbc[r, b, c] for r in R
                                    if (r, b, c) in y_rbc)
                    model.addConstr(len(R) * y_bc[b, c] >= s,
                                    f"Eq8_{b}_{c}")

    # ---- Eq 9  -------------------------------------------------------
    for b in B:
        if b not in B_O and C_b.get(b, []):
            model.addConstr(
                gp.quicksum(y_bc[b, c] for c in C_b[b]
                            if (b, c) in y_bc) <= 1,
                f"Eq9_{b}")

    # ---- Eq 10: Charging‑point capacity at ALL stops -----------------
    for j in N:
        model.addConstr(
            gp.quicksum(np_jc[j, c] + n_opjc[j, c] for c in C) <= u_pj[j],
            f"Eq10_{j}")

    # ---- Eq 11: Depot charging‑point activation (D \ N_O) -----------
    for j in D:
        if j not in N_O:
            for c in C:
                if (j, c) in alpha:
                    model.addConstr(alpha[j, c] <= np_jc[j, c],
                                    f"Eq11_{j}_{c}")

    # ---- Eq 12: Passenger capacity requirement -----------------------
    for r in R:
        elec = gp.quicksum(cap_b[b] * n_brbc[r, b, c]
                           for b in B_r[r] for c in C_b[b])
        trad = gp.quicksum(cap_b[v] * nv[r, v] for v in V_r[r])
        model.addConstr(elec + trad >= dem_r[r] * y_r[r], f"Eq12_{r}")

    # ---- Eq 13: Traditional vehicle upper bound ----------------------
    for r in R:
        for v in V_r[r]:
            model.addConstr(nv[r, v] <= nv0[r, v], f"Eq13_{r}_{v}")

    # ---- Eq 14: Scenario selection -----------------------------------
    for (r, b, c), n_sc in n_rbc.items():
        if (r, b, c) in y_rbc:
            model.addConstr(
                y_rbc[r, b, c] <= gp.quicksum(
                    ys_rbc[r, b, c, s] for s in range(1, n_sc + 1)),
                f"Eq14_{r}_{b}_{c}")

    # ---- Eq 15: Z_r <= electric capacity on route r ------------------
    for r in R:
        model.addConstr(
            Z[r] <= gp.quicksum(cap_b[b] * n_brbc[r, b, c]
                                for b in B_r[r] for c in C_b[b]),
            f"Eq15_{r}")

    # ---- Eq 16: Z_r <= dem_r * y_r -----------------------------------
    for r in R:
        model.addConstr(Z[r] <= dem_r[r] * y_r[r], f"Eq16_{r}")

    # ---- Eq 17: n_brbc >= y_rbc --------------------------------------
    for r in R:
        for b in B_r[r]:
            for c in C_b[b]:
                model.addConstr(n_brbc[r, b, c] >= y_rbc[r, b, c],
                                f"Eq17_{r}_{b}_{c}")

    # ---- Eq 18: n_brbc <= u_brb * y_rbc ------------------------------
    for r in R:
        for b in B_r[r]:
            for c in C_b[b]:
                model.addConstr(
                    n_brbc[r, b, c] <= u_brb[r, b] * y_rbc[r, b, c],
                    f"Eq18_{r}_{b}_{c}")

    # ---- Eq 19: y_rb = sum_c y_rbc -----------------------------------
    for r in R:
        for b in B_r[r]:
            model.addConstr(
                y_rb[r, b] == gp.quicksum(
                    y_rbc[r, b, c] for c in C_b[b]),
                f"Eq19_{r}_{b}")

    # ---- Eq 20 (N \ N_O): ns_j <= sum(np + n_op) --------------------
    for j in N:
        if j not in N_O:
            model.addConstr(
                ns[j] <= gp.quicksum(
                    np_jc[j, c] + n_opjc[j, c] for c in C),
                f"Eq20_{j}")

    # ---- Eq 21 (N \ N_O): u_pj * ns_j >= sum(np + n_op) -------------
    for j in N:
        if j not in N_O:
            model.addConstr(
                u_pj[j] * ns[j] >= gp.quicksum(
                    np_jc[j, c] + n_opjc[j, c] for c in C),
                f"Eq21_{j}")

    # ---- Eq 22 (N \ D): np >= (nc + n_od) / u_cc - n_op -------------
    for j in ND:
        for c in C:
            model.addConstr(
                np_jc[j, c] >= (nc_jc[j, c] + n_odjc[j, c])
                / u_cc[c] - n_opjc[j, c],
                f"Eq22_{j}_{c}")

    # ---- Eq 23 (N \ D): sum(np + n_op) <= u_pj ----------------------
    for j in ND:
        model.addConstr(
            gp.quicksum(np_jc[j, c] + n_opjc[j, c] for c in C) <= u_pj[j],
            f"Eq23_{j}")

    # ---- Eq 24: y_r <= sum_{b,c} y_rbc -------------------------------
    for r in R:
        model.addConstr(
            y_r[r] <= gp.quicksum(
                y_rbc[r, b, c] for b in B_r[r] for c in C_b[b]),
            f"Eq24_{r}")

    # ---- Eq 25: Br_count * y_r >= sum_{b,c} y_rbc --------------------
    for r in R:
        total_bc = sum(len(C_b[b]) for b in B_r[r])
        bound = len(B_r[r])
        model.addConstr(
            bound * y_r[r] >= gp.quicksum(
                y_rbc[r, b, c] for b in B_r[r] for c in C_b[b]),
            f"Eq25_{r}")

    # ---- Eq 26 (D \ N_O): alpha <= sum_{r in R_jc} y_r ---------------
    for j in D:
        if j not in N_O:
            for c in C:
                rts = R_jc_d.get((j, c), [])
                if (j, c) in alpha:
                    model.addConstr(
                        alpha[j, c] <= gp.quicksum(y_r[r] for r in rts),
                        f"Eq26_{j}_{c}")

    # ---- Eq 27 (D \ N_O): |R_jc| alpha >= sum y_r -------------------
    for j in D:
        if j not in N_O:
            for c in C:
                rts = R_jc_d.get((j, c), [])
                if (j, c) in alpha:
                    model.addConstr(
                        len(rts) * alpha[j, c] >= gp.quicksum(
                            y_r[r] for r in rts),
                        f"Eq27_{j}_{c}")

    # ---- Eq 28: L_r y_r <= ut * total_buses --------------------------
    for r in R:
        tot = gp.LinExpr()
        for b in B_r[r]:
            for c in C_b[b]:
                tot += n_brbc[r, b, c]
            tot += n_obrb.get((r, b), 0)
        for v in V_r[r]:
            tot += nv[r, v]
        model.addConstr(L_r[r] * y_r[r] <= rinfo[r]["ut"] * tot,
                        f"Eq28_{r}")

    # ---- Eq 29: L_r y_r >= lt * total_buses --------------------------
    for r in R:
        tot = gp.LinExpr()
        for b in B_r[r]:
            for c in C_b[b]:
                tot += n_brbc[r, b, c]
            tot += n_obrb.get((r, b), 0)
        for v in V_r[r]:
            tot += nv[r, v]
        model.addConstr(L_r[r] * y_r[r] >= rinfo[r]["lt"] * tot,
                        f"Eq29_{r}")

    # ---- Eq 30 (D \ N_O): u_cc alpha >= nc_jc -----------------------
    for j in D:
        if j not in N_O:
            for c in C:
                if (j, c) in alpha:
                    model.addConstr(
                        u_cc[c] * alpha[j, c] <= nc_jc[j, c],
                        f"Eq30_{j}_{c}")

    # ==================================================================
    # NON‑DEPOT LINEARISATION (Eq 31‑42)
    # ==================================================================

    # ---- Eq 31: nc_jc = sum_r nc_jrc - n_odjc -----------------------
    for j in ND:
        for c in C:
            routes_jc = R_jc_nd.get((j, c), [])
            rhs_sum = gp.quicksum(nc_jrc[j, r, c] for r in routes_jc
                                  if (j, r, c) in nc_jrc)
            deficit=model.addVar(lb=-GRB.INFINITY,name=f"plug_deficit_{j}_{c}")
            model.addConstr(deficit==rhs_sum-n_odjc[j,c])
            model.addGenConstrMax(nc_jc[j,c],[deficit],constant=0,name=f"Eq31_nonnegative_new_{j}_{c}")

    # ---- Eq 32: nc_b_jrc = sum_{b in B_rc} (n_brbc + n_obrbc) -------
    for (j, r, c) in valid_jrc:
        brc = B_rc.get((r, c), [])
        model.addConstr(
            nc_b[j, r, c] == gp.quicksum(
                n_brbc[r, b, c] + n_obrbc.get((r, b, c), 0)
                for b in brc if (r, b, c) in n_brbc),
            f"Eq32_{j}_{r}_{c}")

    # ---- Eq 33: nc_jrc <= nc_ct --------------------------------------
    for key in valid_jrc:
        if key in nc_jrc and key in nc_ct:
            model.addConstr(nc_jrc[key] <= nc_ct[key],
                            f"Eq33_{key[0]}_{key[1]}_{key[2]}")

    # ---- Eq 34: nc_jrc <= nc_b ---------------------------------------
    for key in valid_jrc:
        if key in nc_jrc and key in nc_b:
            model.addConstr(nc_jrc[key] <= nc_b[key],
                            f"Eq34_{key[0]}_{key[1]}_{key[2]}")

    # ---- Eq 35: nc_jrc >= nc_ct - M(1 - eta1) -----------------------
    for (j, r, c) in valid_jrc:
        if (j, r, c) in nc_jrc and (j, r, c) in nc_ct and (j, r, c) in eta1:
            M = u_pj.get(j, 4) * u_cc[c]
            model.addConstr(
                nc_jrc[j, r, c] >= nc_ct[j, r, c] - M * (1 - eta1[j, r, c]),
                f"Eq35_{j}_{r}_{c}")

    # ---- Eq 36: nc_jrc >= nc_b - M(1 - eta2) ------------------------
    for (j, r, c) in valid_jrc:
        if (j, r, c) in nc_jrc and (j, r, c) in nc_b and (j, r, c) in eta2:
            M = u_pj.get(j, 4) * u_cc[c]
            model.addConstr(
                nc_jrc[j, r, c] >= nc_b[j, r, c] - M * (1 - eta2[j, r, c]),
                f"Eq36_{j}_{r}_{c}")

    # ---- Eq 37: eta1 + eta2 = 1 -------------------------------------
    for key in valid_jrc:
        if key in eta1 and key in eta2:
            model.addConstr(eta1[key] + eta2[key] == 1,
                            f"Eq37_{key[0]}_{key[1]}_{key[2]}")

    # ---- Eq 38: nc_ct >= ctr * y_jrbc / lt --------------------------
    for (j, r, c) in valid_jrc:
        if (j, r, c) not in nc_ct:
            continue
        lt = rinfo[r]["lt"]
        for b in B_rc.get((r, c), []):
            if (j, r, b, c) in y_jrbc and (j, b, c) in ctr and lt > 0:
                val = ctr[j, b, c] / lt
                model.addConstr(
                    nc_ct[j, r, c] >= val * y_jrbc[j, r, b, c],
                    f"Eq38_{j}_{r}_{c}_{b}")

    # ---- Eq 39: nc_ct <= ctr*y/lt + M(1 - xi_b) ---------------------
    for (j, r, c) in valid_jrc:
        if (j, r, c) not in nc_ct:
            continue
        lt = rinfo[r]["lt"]
        M = nc_max.get((j, r, c), 100)
        for b in B_rc.get((r, c), []):
            if ((j, r, b, c) in y_jrbc and (j, r, b, c) in xi_b
                    and (j, b, c) in ctr and lt > 0):
                val = ctr[j, b, c] / lt
                model.addConstr(
                    nc_ct[j, r, c] <= val * y_jrbc[j, r, b, c]
                    + M * (1 - xi_b[j, r, b, c]),
                    f"Eq39_{j}_{r}_{c}_{b}")

    # ---- Eq 40: nc_ct >= noc_ct --------------------------------------
    for (j, r, c) in valid_jrc:
        if (j, r, c) in nc_ct:
            model.addConstr(
                nc_ct[j, r, c] >= noc_ct.get((j, r, c), 0),
                f"Eq40_{j}_{r}_{c}")

    # ---- Eq 41: nc_ct <= noc_ct + M(1 - xi) -------------------------
    for (j, r, c) in valid_jrc:
        if (j, r, c) in nc_ct and (j, r, c) in xi:
            M = nc_max.get((j, r, c), 100)
            model.addConstr(
                nc_ct[j, r, c] <= noc_ct.get((j, r, c), 0)
                + M * (1 - xi[j, r, c]),
                f"Eq41_{j}_{r}_{c}")

    # ---- Eq 42: xi + sum_b xi_b = 1 ---------------------------------
    for (j, r, c) in valid_jrc:
        if (j, r, c) in xi:
            brc = B_rc.get((r, c), [])
            valid_bs = [b for b in brc if (j, r, b, c) in xi_b]
            terms = [xi[j, r, c]] + [xi_b[j, r, b, c] for b in valid_bs]
            if terms:
                model.addConstr(gp.quicksum(terms) == 1,
                                f"Eq42_{j}_{r}_{c}")

    # ==================================================================
    # SCENARIO CONSTRAINTS (Eq 43‑44, with 65 handled at creation)
    # ==================================================================

    # ---- Eq 43: y_jrbc = sum_s ys_jrbc ------------------------------
    for r in R:
        for j in pi_r[r]:
            for b in B_r[r]:
                for c in C_b[b]:
                    if (j, r, b, c) in y_jrbc and (r, b, c) in n_rbc:
                        sc_sum = gp.quicksum(
                            ys_jrbc[j, r, b, c, s]
                            for s in range(1, n_rbc[r, b, c] + 1)
                            if (j, r, b, c, s) in ys_jrbc)
                        model.addConstr(y_jrbc[j, r, b, c] == sc_sum,
                                        f"Eq43_{j}_{r}_{b}_{c}")

    # ---- Eq 44: sum_{j in S^s} ys_jrbc = l^s * ys_rbc ---------------
    for (r, b, c), n_sc in n_rbc.items():
        for s in range(1, n_sc + 1):
            req = S_rbc_s.get((r, b, c, s), set())
            lhs = gp.quicksum(
                ys_jrbc[j, r, b, c, s]
                for j in req if (j, r, b, c, s) in ys_jrbc)
            l_s = l_rbc_s.get((r, b, c, s), 0)
            if (r, b, c, s) in ys_rbc:
                model.addConstr(
                    lhs == l_s * ys_rbc[r, b, c, s],
                    f"Eq44_{r}_{b}_{c}_{s}")

    # Eq 45‑48, 49‑66  →  handled via variable bounds at creation

    # ==================================================================
    # 9. OPTIMISE
    # ==================================================================
    for t,j in gamma:
        if t not in T_j[j]:gamma[t,j].UB=0
    if budget_hook is not None:
        try:
            return budget_hook(model,ys_rbc,y_rbc,cap_e,var_e)
        finally:
            model.dispose()
    model.Params.FeasibilityTol=1e-8;model.Params.IntFeasTol=1e-9
    remaining=deadline-time.monotonic()
    if remaining<=0:
        model.dispose()
        return {'status':'TIME_LIMIT_NO_SOLUTION','objective_value':None,'budget_index':budget_index,'validation':{'passed':False,'reason':'Shared input deadline exhausted during construction'}}
    model.Params.TimeLimit=remaining
    model.optimize()

    solve_time = time.time() - wall_start

    # ==================================================================
    # 10. EXTRACT RESULTS
    # ==================================================================
    _STATUS = {
        GRB.OPTIMAL: "OPTIMAL",
        GRB.INFEASIBLE: "INFEASIBLE",
        GRB.INF_OR_UNBD: "INF_OR_UNBD",
        GRB.UNBOUNDED: "UNBOUNDED",
        GRB.TIME_LIMIT: "TIME_LIMIT",
        GRB.SUBOPTIMAL: "SUBOPTIMAL",
        GRB.LOADED: "LOADED",
        GRB.CUTOFF: "CUTOFF",
        GRB.ITERATION_LIMIT: "ITERATION_LIMIT",
        GRB.NODE_LIMIT: "NODE_LIMIT",
        GRB.SOLUTION_LIMIT: "SOLUTION_LIMIT",
        GRB.INTERRUPTED: "INTERRUPTED",
        GRB.NUMERIC: "NUMERIC",
        GRB.INPROGRESS: "INPROGRESS",
        GRB.USER_OBJ_LIMIT: "USER_OBJ_LIMIT",
    }

    status = _STATUS.get(model.Status, f"UNKNOWN_{model.Status}")

    result: dict = {
        "status": status,
        "objective_value": None,
        "solve_time": solve_time,
        "variables": {},
    }

    if model.SolCount == 0:
        if model.Status==GRB.INFEASIBLE and deadline-time.monotonic()>0.5:
            model.Params.TimeLimit=min(0.5,deadline-time.monotonic())
            model.computeIIS();result["iis"]=[c.ConstrName for c in model.getConstrs() if c.IISConstr]
        model.dispose()
        return result

    result["objective_value"] = model.ObjVal
    result["best_bound"]=model.ObjBound;result["mip_gap"]=model.MIPGap
    result["budget_index"]=budget_index;result["budget"]=cost_limits_data[budget_index]
    result["validation"]=_validate(model,locals())
    result['validation']['coded_model']=_validation.audit_gurobi_model(model)
    result['validation']['passed']=result['validation']['passed'] and result['validation']['coded_model']['passed']
    if not result['validation']['passed']:result['status']='validation_failed' 
    result["decisions"]={v.VarName:v.X for v in model.getVars()}

    # -- key variable values --
    bus_assign: dict = {}
    for r in R:
        for b in B_r[r]:
            for c in C_b[b]:
                val = n_brbc[r, b, c].X
                if val > 0.5:
                    bus_assign[f"n_brbc_{r}_{b}_{c}"] = int(round(val))
    result["variables"]["n_brbc"] = bus_assign

    yrbc_vals: dict = {}
    for k, v in y_rbc.items():
        if v.X > 0.5:
            yrbc_vals[f"y_rbc_{k[0]}_{k[1]}_{k[2]}"] = 1
    result["variables"]["y_rbc"] = yrbc_vals

    yr_vals: dict = {}
    for r in R:
        yr_vals[f"y_r_{r}"] = int(round(y_r[r].X))
    result["variables"]["y_r"] = yr_vals

    ys_vals: dict = {}
    for k, v in ys_rbc.items():
        if v.X > 0.5:
            ys_vals[f"y_s_rbc_{k[0]}_{k[1]}_{k[2]}_{k[3]}"] = 1
    result["variables"]["y_s_rbc"] = ys_vals

    ybc_vals: dict = {}
    for k, v in y_bc.items():
        if v.X > 0.5:
            ybc_vals[f"y_bc_{k[0]}_{k[1]}"] = 1
    result["variables"]["y_bc"] = ybc_vals

    yjrbc_vals: dict = {}
    for k, v in y_jrbc.items():
        if v.X > 0.5:
            yjrbc_vals[f"y_jrbc_{k[0]}_{k[1]}_{k[2]}_{k[3]}"] = 1
    result["variables"]["y_jrbc"] = yjrbc_vals

    ysjrbc_vals: dict = {}
    for k, v in ys_jrbc.items():
        if v.X > 0.5:
            ysjrbc_vals[f"y_s_jrbc_{'_'.join(str(x) for x in k)}"] = 1
    result["variables"]["y_s_jrbc"] = ysjrbc_vals

    ns_vals: dict = {}
    for j in N:
        if ns[j].X > 0.5:
            ns_vals[f"ns_{j}"] = 1
    result["variables"]["ns_j"] = ns_vals

    alpha_vals: dict = {}
    for k, v in alpha.items():
        if v.X > 0.5:
            alpha_vals[f"alpha_{k[0]}_{k[1]}"] = 1
    result["variables"]["alpha_jc"] = alpha_vals

    ncjc_vals: dict = {}
    for k, v in nc_jc.items():
        if v.X > 0.01:
            ncjc_vals[f"nc_jc_{k[0]}_{k[1]}"] = round(v.X, 4)
    result["variables"]["nc_jc"] = ncjc_vals

    npjc_vals: dict = {}
    for k, v in np_jc.items():
        if v.X > 0.5:
            npjc_vals[f"np_jc_{k[0]}_{k[1]}"] = int(round(v.X))
    result["variables"]["np_jc"] = npjc_vals

    beta_vals: dict = {}
    for t in T_all:
        if beta[t].X > 0.5:
            beta_vals[f"beta_{t}"] = 1
    result["variables"]["beta_t"] = beta_vals

    gamma_vals: dict = {}
    for k, v in gamma.items():
        if v.X > 0.5:
            gamma_vals[f"gamma_{k[0]}_{k[1]}"] = 1
    result["variables"]["gamma_tj"] = gamma_vals

    zr_vals: dict = {}
    for r in R:
        zr_vals[f"Z_{r}"] = round(Z[r].X, 4)
    result["variables"]["Z_r"] = zr_vals

    nv_vals: dict = {}
    for k, v in nv.items():
        if v.X > 0.5:
            nv_vals[f"nv_{k[0]}_{k[1]}"] = int(round(v.X))
    result["variables"]["nv_rb"] = nv_vals

    yrb_vals: dict = {}
    for k, v in y_rb.items():
        if v.X > 0.5:
            yrb_vals[f"y_rb_{k[0]}_{k[1]}"] = 1
    result["variables"]["y_rb"] = yrb_vals

    ncct_vals: dict = {}
    for k, v in nc_ct.items():
        if v.X > 0.01:
            ncct_vals[f"nc_ct_{k[0]}_{k[1]}_{k[2]}"] = round(v.X, 4)
    result["variables"]["nc_ct_jrc"] = ncct_vals

    ncb_vals: dict = {}
    for k, v in nc_b.items():
        if v.X > 0.01:
            ncb_vals[f"nc_b_{k[0]}_{k[1]}_{k[2]}"] = round(v.X, 4)
    result["variables"]["nc_b_jrc"] = ncb_vals

    ncjrc_vals: dict = {}
    for k, v in nc_jrc.items():
        if v.X > 0.01:
            ncjrc_vals[f"nc_jrc_{k[0]}_{k[1]}_{k[2]}"] = round(v.X, 4)
    result["variables"]["nc_jrc"] = ncjrc_vals

    eta_vals: dict = {}
    for k, v in eta1.items():
        eta_vals[f"eta1_{k[0]}_{k[1]}_{k[2]}"] = int(round(v.X))
    for k, v in eta2.items():
        eta_vals[f"eta2_{k[0]}_{k[1]}_{k[2]}"] = int(round(v.X))
    result["variables"]["eta_jrc"] = eta_vals

    xi_vals: dict = {}
    for k, v in xi.items():
        if v.X > 0.5:
            xi_vals[f"xi_{k[0]}_{k[1]}_{k[2]}"] = 1
    for k, v in xi_b.items():
        if v.X > 0.5:
            xi_vals[f"xi_b_{k[0]}_{k[1]}_{k[2]}_{k[3]}"] = 1
    result["variables"]["xi_jrc_jrbc"] = xi_vals

    return result


# ======================================================================
# CLI entry point
# ======================================================================
def _validate(m,scope):
    errors=[];peak=0
    for row in m.getConstrs():
        val=m.getRow(row).getValue();rhs=row.RHS
        res=abs(val-rhs) if row.Sense=='=' else max(0,val-rhs) if row.Sense=='<' else max(0,rhs-val)
        peak=max(peak,res)
        if res>1e-5:errors.append([row.ConstrName,res])
    for v in m.getVars():
        res=max(0,v.LB-v.X,v.X-v.UB,abs(v.X-round(v.X)) if v.VType!='C' else 0);peak=max(peak,res)
        if res>1e-5:errors.append([v.VarName,res])
    s=scope;bus=s['n_brbc'];nv=s['nv'];cap=s['cap_b'];nc=s['nc_jc'];np=s['np_jc'];old=s['n_odjc'];y=s['y_r'];business=[]
    for r in s['R']:
        e=sum(cap[b]*bus[r,b,c].X for b in s['B_r'][r] for c in s['C_b'][b]);tr=sum(cap[v]*nv[r,v].X for v in s['V_r'][r]);n=sum(bus[r,b,c].X for b in s['B_r'][r] for c in s['C_b'][b])+sum(nv[r,v].X for v in s['V_r'][r])
        if e+tr+1e-5<s['dem_r'][r]*y[r].X:business.append(['passenger_capacity',r])
        if n>1e-6 and not s['rinfo'][r]['lt']-1e-5<=s['L_r'][r]/n<=s['rinfo'][r]['ut']+1e-5:business.append(['headway',r])
    for j in s['N']:
        load=sum((nc[j,c].X+old[j,c])*s['p_c'][c] for c in s['C']);supply=sum(s['p_t'][t]*s['gamma'][t,j].X for t in s['T_j'][j])
        if load>supply+1e-5:business.append(['physical_power',str(j),load,supply])
    for j in s['ND']:
        for c in s['C']:
            required=sum(s['nc_jrc'][j,r,c].X for r in s['R_jc_nd'].get((j,c),[]));expected=max(0,required-old[j,c])
            if abs(nc[j,c].X-expected)>1e-5:business.append(['new_plugs_max',str(j),c])
    for j,r,c in s['valid_jrc']:
        maxratio=max([s['ctr'].get((j,b,c),0)/s['rinfo'][r]['lt']*s['y_jrbc'][j,r,b,c].X for b in s['B_rc'].get((r,c),[])]+[0]);nb=sum(bus[r,b,c].X for b in s['B_rc'].get((r,c),[]))
        if abs(s['nc_jrc'][j,r,c].X-min(nb,maxratio))>1e-5:business.append(['nonlinear_plug_count',str(j),r,c])
    obj=sum(s['Z'][r].X-sum(nv[r,v].X*cap[v] for v in s['V_r'][r])/s['dem_r'][r] for r in s['R'])-sum(v.X for v in nc.values())/s['denom2']-sum(v.X for v in np.values())/s['denom3']-sum(s['beta'][t].X for t in s['T_new'])/s['denom4']-sum(s['gamma'][t,j].X for j in s['N_new'] for t in s['T_j'][j])/s['denom5']
    return {'passed':not errors and not business and abs(obj-m.ObjVal)<1e-5,'max_residual':peak,'row_errors':errors[:20],'business_errors':business,'independent_objective':obj,'objective_error':abs(obj-m.ObjVal),'capital_spend':s['cap_e'].getValue(),'operating_spend_printed_equation_3':s['var_e'].getValue()}

def solve(data):
    deadline=time.monotonic()+3600
    results=[_solve_budget(data,i,deadline) for i in range(len(data['cost_limits']))]
    out=dict(results[0]);out['budget_branches']=results;out['primary_budget_index']=0
    out['validation']={'passed':all(x.get('validation',{}).get('passed',False) for x in results),'branches':[x.get('validation') for x in results]}
    if not out['validation']['passed']:out['status']='validation_failed'
    return out
