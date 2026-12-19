"""
Solver for the Multi-visit Drone Routing Problem with Pickup and Delivery (MDRP-PD).
MILP formulation using Gurobi (gurobipy), source-repaired formulation of the mathematical model
from the paper (1-s2.0-S1366554522003672-main).

Decision variables:
    x0k[i,j] : truck-with-drone arc (i,j) for vehicle k
    x1k[i,j] : truck-alone arc (i,j) for vehicle k
    x2k[i,j] : drone arc (i,j) for vehicle k
    z1k[i]   : customer i served by truck of vehicle k
    z2k[i]   : customer i served by drone of vehicle k
    s1k[i], s1pk[i] : truck arrival / departure time at node i
    s2k[i], s2pk[i] : drone arrival / departure time at node i
    earc[k,i,j] : drone energy consumption on arc (i,j)
    enode[k,i]  : accumulated drone energy at node i
    thov[k,i]   : drone hovering time at customer i
    tind[k,i]   : binary hovering indicator
    wpay[k,i]   : drone total payload at node i
    wdpay[k,i]  : drone delivery-only payload at node i
    vload[k,i]  : truck load at node i
    lmtz[k,i]   : MTZ subtour-elimination order variable
"""

import json
import time as time_module
import math
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def solve(data):
    if data.get("ground_consignments"):
        from ground_consignments import consign_solve
        return consign_solve(data)
    """
    Solve the MDRP-PD instance and return a results dict.
    """
    wall_start = time_module.time()

    inst = data["instance_data"]
    vspec = data["vehicle_and_drone_specifications"]
    d_spec = vspec["drone"]
    t_spec = vspec["truck"]
    tp = vspec["time_parameters"]

    # ================================================================
    # 2. EXTRACT PARAMETERS
    # ================================================================
    # -- Truck --
    Q = t_spec["Q"]["value"]                       # 90 kg  – truck capacity
    vT = t_spec["v_T"]["value"]                     # 30 km/h
    cT = t_spec["c_T"]["value"]                     # 0.78 $/km
    c0 = t_spec["c_0"]["value"]                     # 22 $   – fixed cost / pair

    # -- Drone --
    w0 = d_spec["w_0"]["value"]                              # 6 kg
    W = d_spec["W"]["value"]                                  # 3 kg
    alpha = d_spec["alpha"]["value"]                           # 3.5 Wh/(km·kg)
    E = d_spec["E"]["value"]                                  # 504 Wh
    P = d_spec["P"]["value"]                                  # 1008 W
    cF = d_spec["c_F"]["value"]                               # 0.00248 $/Wh
    vD = d_spec["speed_full"]["value"]                        # 32 km/h (full-load)

    # -- Time --
    BR = tp["BR"]["value"]                                   # 0.01667 h
    u_t_d = tp["u_i_delivery"]["value"]                       # 0.03333 h
    u_t_p = tp["u_i_pickup"]["value"]                         # 0.05    h
    u_d_d = tp["u_prime_i_delivery"]["value"]                 # 0.01667 h
    u_d_p = tp["u_prime_i_pickup"]["value"]                   # 0.03333 h

    # ================================================================
    # 3. BUILD NODE / ARC SETS
    # ================================================================
    depot = inst["depot"]
    customers = inst["customers"]
    n = len(customers)  # number of customers

    # Number of vehicle pairs K – derive from instance name
    iname = inst["instance_name"]
    K = inst['num_vehicle_pairs']
    Kset = list(range(K))

    # Node index sets (0 = depot-start, 1..n = customers, n+1 = depot-end)
    N = list(range(n + 2))
    N_o = list(range(n + 1))       # origin nodes  {0, 1, …, n}
    N_e = list(range(1, n + 2))    # end nodes      {1, 2, …, n+1}
    N_c = list(range(1, n + 1))    # customer nodes {1, …, n}
    N_c_set = set(N_c)

    # Customer data  (indices 1..n)
    dd = {0: 0.0, n + 1: 0.0}     # delivery demand
    pp = {0: 0.0, n + 1: 0.0}     # pickup  demand
    u_serv = {0: 0.0, n + 1: 0.0}  # truck service time
    u_prim = {0: 0.0, n + 1: 0.0}  # drone service time

    N_d = []    # drone-eligible customers
    N_nd = []   # truck-only customers

    for idx, c in enumerate(customers):
        i = idx + 1
        if c["truck_only"]:
            dd[i] = c["d_i_truck_only"]
            pp[i] = 0.0
            N_nd.append(i)
        else:
            dd[i] = c["d_i"]
            pp[i] = c["p_i"]
            if dd[i] <= W and pp[i] <= W:
                N_d.append(i)
            else:
                N_nd.append(i)
        u_serv[i] = (u_t_d if dd[i] > 0 else 0.0) + (u_t_p if pp[i] > 0 else 0.0)
        u_prim[i] = (u_d_d if dd[i] > 0 else 0.0) + (u_d_p if pp[i] > 0 else 0.0)

    N_d_set = set(N_d)

    # ================================================================
    # 4. DISTANCES  (Euclidean from coordinates)
    # ================================================================
    cx = {0: depot["x_coordinate"], n + 1: depot["x_coordinate"]}
    cy = {0: depot["y_coordinate"], n + 1: depot["y_coordinate"]}
    for idx, c in enumerate(customers):
        cx[idx + 1] = c["x_coordinate"]
        cy[idx + 1] = c["y_coordinate"]

    dist = {}
    for i in N:
        for j in N:
            if i != j:
                dist[i, j] = math.hypot(cx[i] - cx[j], cy[i] - cy[j])

    # Arc set  A = { (i,j) : i in N_o, j in N_e, i != j }
    A = [(i, j) for i in N_o for j in N_e if i != j]
    A_set = set(A)

    # Drone travel-time parameter  t_{ij} = r'_{ij} / v_D
    truckdist={(i,j):abs(cx[i]-cx[j])+abs(cy[i]-cy[j]) for i,j in A}

    # Tight Big-M constants (computed from instance data)
    max_dist = max(dist[i, j] for (i, j) in A)
    max_tt = max_dist / min(vT, vD)
    max_serv_t = max((u_serv[i] for i in N_c), default=0)
    max_serv_d = max((u_prim[i] for i in N_d), default=0)
    T_max = (n + 1) * max_tt + n * max(max_serv_t, max_serv_d, BR)
    M_big=M_energy_prop=M_energy_cap=M_payload=M_truck_load=data['common_M']
    if not all(math.isfinite(float(v)) and v > 0 for v in (M_big, P, vT, Q, W, E)):
        raise ValueError('Finite positive common M, power, speed and capacities are required')
    M_energy=max(alpha*(w0+W)*dist[i,j] for i,j in A)

    # ================================================================
    # 5. GUROBI MODEL
    # ================================================================
    mdl = gp.Model("MDRP_PD")
    mdl.setParam('TimeLimit',3600);mdl.Params.Threads=2;mdl.Params.FeasibilityTol=1e-8;mdl.Params.IntFeasTol=1e-9
    mdl.setParam("MIPGap", 1e-4)
    mdl.setParam("Presolve", 2)       # aggressive presolve

    # ================================================================
    # 6. DECISION VARIABLES
    # ================================================================
    akeys = [(k, i, j) for k in Kset for (i, j) in A]
    ckeys = [(k, i) for k in Kset for i in N_c]
    nkeys = [(k, i) for k in Kset for i in N]

    x0 = mdl.addVars(akeys, vtype=GRB.BINARY, name="x0")    # truck-alone
    x1 = mdl.addVars(akeys, vtype=GRB.BINARY, name="x1")    # truck+drone
    x2 = mdl.addVars(akeys, vtype=GRB.BINARY, name="x2")    # drone

    z1 = mdl.addVars(ckeys, vtype=GRB.BINARY, name="z1")    # truck serves
    z2 = mdl.addVars(ckeys, vtype=GRB.BINARY, name="z2")    # drone serves

    s1 = mdl.addVars(nkeys, lb=0.0, name="s1")     # truck arrival
    s1p = mdl.addVars(nkeys, lb=0.0, name="s1p")   # truck departure
    s2 = mdl.addVars(nkeys, lb=0.0, name="s2")     # drone arrival
    s2p = mdl.addVars(nkeys, lb=0.0, name="s2p")   # drone departure

    earc = mdl.addVars(akeys, lb=0.0, name="earc")               # arc energy
    enode = mdl.addVars(nkeys, lb=0.0, ub=E, name="enode")       # cumul energy

    thov = mdl.addVars(ckeys, lb=0.0, name="thov")               # hovering time
    tind = mdl.addVars(ckeys, vtype=GRB.BINARY, name="tind")     # hovering ind.

    wpay = mdl.addVars(nkeys, lb=0.0, ub=W, name="wpay")         # drone payload
    wdpay = mdl.addVars(nkeys, lb=0.0, ub=W, name="wdpay")       # drone deliv wt
    vload = mdl.addVars(nkeys, lb=0.0, ub=Q, name="vload")       # truck load

    lmtz = mdl.addVars(ckeys, lb=1.0, ub=n, name="lmtz")        # MTZ order

    # Linearisation auxiliary:  thz1[k,j] = thov[k,j] * z1[k,j]
    thz1 = mdl.addVars(ckeys, lb=0.0, name="thz1")

    flight_time=mdl.addVars(akeys,lb=0,ub=E/P,name='flight_time')
    for k,i,j in akeys:mdl.addConstr(flight_time[k,i,j]==earc[k,i,j]/P,name=f'source_flight_time_{k}_{i}_{j}')

    # ================================================================
    # 7. OBJECTIVE  (Eq. from paper)
    # ================================================================
    # Term 1 – truck travel cost  (exclude arc 0 -> n+1)
    obj_truck = cT * gp.quicksum(
        truckdist[i, j] * (x0[k, i, j] + x1[k, i, j])
        for k in Kset for (i, j) in A
        if not (i == 0 and j == n + 1)
    )
    # Term 2a – drone arc energy cost
    obj_earc = cF * gp.quicksum(earc[k, i, j] for k in Kset for (i, j) in A)
    # Term 2b – drone service energy   P · u'_i  for drone-served customers
    obj_eserv = cF * P * gp.quicksum(
        z2[k, i] * u_prim[i] for k in Kset for i in N_d
    )
    # Term 2c – drone hovering energy  P · t_{h,i}
    obj_ehov = cF * P * gp.quicksum(thov[k, i] for k in Kset for i in N_c)
    # Term 3 – fixed cost per used vehicle pair
    obj_fix = c0 * gp.quicksum(1 - x0[k, 0, n + 1] for k in Kset)

    mdl.setObjective(obj_truck + obj_earc + obj_eserv + obj_ehov + obj_fix,
                     GRB.MINIMIZE)

    # ================================================================
    # 8. CONSTRAINTS
    # ================================================================

    # ---- (2a) Truck departs from / returns to depot ----
    for k in Kset:
        mdl.addConstr(
            gp.quicksum(x0[k, 0, j] + x1[k, 0, j]
                        for j in N_e if (0, j) in A_set) == 1,
            f"c2a_dep_{k}")
        mdl.addConstr(
            gp.quicksum(x0[k, i, n + 1] + x1[k, i, n + 1]
                        for i in N_o if (i, n + 1) in A_set) == 1,
            f"c2a_ret_{k}")

    # ---- (2b) Combined truck/drone departs / returns ----
    for k in Kset:
        mdl.addConstr(
            gp.quicksum(x0[k, 0, j] + x2[k, 0, j]
                        for j in N_e if (0, j) in A_set) == 1,
            f"c2b_dep_{k}")
        mdl.addConstr(
            gp.quicksum(x0[k, i, n + 1] + x2[k, i, n + 1]
                        for i in N_o if (i, n + 1) in A_set) == 1,
            f"c2b_ret_{k}")

    # ---- (3) Arc exclusivity (each arc used at most once, excl. depot→depot) ----
    for (i, j) in A:
        if not (i == 0 and j == n + 1):
            mdl.addConstr(
                gp.quicksum(x0[k, i, j] + x1[k, i, j] + x2[k, i, j]
                            for k in Kset) <= 1,
                f"c3_{i}_{j}")

    # ---- (4a) Truck flow balance at customers ----
    for j in N_c:
        for k in Kset:
            mdl.addConstr(
                gp.quicksum(x0[k, i, j] + x1[k, i, j]
                            for i in N_o if i != j and (i, j) in A_set)
                == z1[k, j], f"c4a_in_{j}_{k}")
            mdl.addConstr(
                gp.quicksum(x0[k, j, i] + x1[k, j, i]
                            for i in N_e if i != j and (j, i) in A_set)
                == z1[k, j], f"c4a_out_{j}_{k}")

    # ---- (4b) Combined (x0+x2) flow balance at customers ----
    for j in N_c:
        for k in Kset:
            mdl.addConstr(
                gp.quicksum(x0[k, i, j] + x2[k, i, j]
                            for i in N_o if i != j and (i, j) in A_set)
                == gp.quicksum(x0[k, j, i] + x2[k, j, i]
                               for i in N_e if i != j and (j, i) in A_set),
                f"c4b_{j}_{k}")

    # ---- (5a) Drone service ⇒ in+out drone flow ≥ 2 ----
    for j in N_d:
        for k in Kset:
            mdl.addConstr(
                2 * z2[k, j]
                <= gp.quicksum(x2[k, i, j]
                               for i in N_o if i != j and (i, j) in A_set)
                + gp.quicksum(x2[k, j, i]
                              for i in N_e if i != j and (j, i) in A_set),
                f"c5a_{j}_{k}")

    # ---- (5b) Each customer served exactly once ----
    for j in N_c:
        mdl.addConstr(
            gp.quicksum(z1[k, j] + z2[k, j] for k in Kset) == 1,
            f"c5b_{j}")

    # ---- (5c) Truck-only customers ----
    for j in N_nd:
        mdl.addConstr(gp.quicksum(z1[k, j] for k in Kset) == 1, f"c5c_{j}")
        for k in Kset:
            mdl.addConstr(z2[k, j] == 0, f"c5c_z2_{j}_{k}")

    # ---- (5d) ----
    for i in N_c:
        for k in Kset:
            mdl.addConstr(
                z1[k, i]
                >= gp.quicksum(x2[k, i, j]
                               for j in N_e if j != i and (i, j) in A_set)
                - z2[k, i], f"c5d_{i}_{k}")

    # ---- (5e) ----
    for i in N_c:
        for k in Kset:
            mdl.addConstr(
                z1[k, i]
                >= gp.quicksum(x2[k, j, i]
                               for j in N_o if j != i and (j, i) in A_set)
                - z2[k, i], f"c5e_{i}_{k}")

    # ---- (5f) ----
    for i in N_o:
        for j in N_c:
            if (i, j) in A_set:
                for k in Kset:
                    mdl.addConstr(
                        z2[k, j]
                        >= x2[k, i, j]
                        + gp.quicksum(x0[k, i, jp]
                                      for jp in N_e if jp != i and (i, jp) in A_set)
                        + gp.quicksum(x1[k, i, jp]
                                      for jp in N_e if jp != i and (i, jp) in A_set)
                        - 1, f"c5f_{i}_{j}_{k}")

    # ---- (6a) Outgoing drone arc per customer ≤ 1 ----
    for i in N_c:
        mdl.addConstr(
            gp.quicksum(x2[k, i, j]
                        for k in Kset
                        for j in N_e if j != i and (i, j) in A_set) <= 1,
            f"c6a_{i}")

    # ---- (6b) Incoming drone arc per customer ≤ 1 ----
    for i in N_c:
        mdl.addConstr(
            gp.quicksum(x2[k, j, i]
                        for k in Kset
                        for j in N_o if j != i and (j, i) in A_set) <= 1,
            f"c6b_{i}")

    # ---- (7a) Truck timing propagation ----
    for k in Kset:
        for (i, j) in A:
            tt = truckdist[i, j] / vT
            mdl.addConstr(
                s1[k, j] >= s1p[k, i] + tt
                - M_big * (1 - x0[k, i, j] - x1[k, i, j]),
                f"c7aL_{k}_{i}_{j}")
            mdl.addConstr(
                s1[k, j] <= s1p[k, i] + tt
                + M_big * (1 - x0[k, i, j] - x1[k, i, j]),
                f"c7aU_{k}_{i}_{j}")

    # ---- (7b) Truck departure at customers ----
    for i in N_c:
        for k in Kset:
            mdl.addConstr(
                s1p[k, i]
                >= s1[k, i] + u_serv[i] * z1[k, i]
                + BR * gp.quicksum(x2[k, j, i]
                                   for j in N_d if j != i and (j, i) in A_set),
                f"c7b_{i}_{k}")

    # ---- (7c) Drone timing propagation ----
    for k in Kset:
        for (i, j) in A:
            mdl.addConstr(
                s2[k, j] >= s2p[k, i] + flight_time[k,i,j]
                - M_big * (1 - x2[k, i, j]),
                f"c7cL_{k}_{i}_{j}")
            mdl.addConstr(
                s2[k, j] <= s2p[k, i] + flight_time[k,i,j]
                + M_big * (1 - x2[k, i, j]),
                f"c7cU_{k}_{i}_{j}")

    # ---- (7d) Drone service time at drone-served customers ----
    for i in N_d:
        for k in Kset:
            mdl.addConstr(
                s2p[k, i] >= s2[k, i] + u_prim[i] - M_big * (1 - z2[k, i]),
                f"c7dL_{i}_{k}")
            mdl.addConstr(
                s2p[k, i] <= s2[k, i] + u_prim[i] + M_big * (1 - z2[k, i]),
                f"c7dU_{i}_{k}")

    # ---- (7e) Battery-replacement time at transit ----
    for i in N_c:
        for k in Kset:
            mdl.addConstr(
                s2p[k, i] >= s2[k, i] + BR - M_big * (3
                    - gp.quicksum(x1[k, j, i]
                                  for j in N_o if j != i and (j, i) in A_set)
                    - gp.quicksum(x2[k, j, i]
                                  for j in N_d if j != i and (j, i) in A_set)
                    - gp.quicksum(x2[k, i, j]
                                  for j in N_d if j != i and (i, j) in A_set)),
                f"c7e_{i}_{k}")

    # ---- (7f) ----
    for i in N_c:
        for k in Kset:
            mdl.addConstr(
                s2[k, i] >= s2p[k, i] - M_big * (3
                    - gp.quicksum(x0[k, j, i]
                                  for j in N_o if j != i and (j, i) in A_set)
                    - gp.quicksum(x2[k, i, j]
                                  for j in N_d if j != i and (i, j) in A_set)
                    - gp.quicksum(x2[k, j, i]
                                  for j in N_d if j != i and (j, i) in A_set)),
                f"c7f_{i}_{k}")

    # ---- (7g) Truck–drone sync at launch point ----
    for i in N_o:
        for k in Kset:
            mdl.addConstr(
                s1p[k, i] >= s2p[k, i] - M_big * (2
                    - gp.quicksum(x0[k, i, j]
                                  for j in N_e if j != i and (i, j) in A_set)
                    - gp.quicksum(x1[k, i, j]
                                  for j in N_e if j != i and (i, j) in A_set)
                    - gp.quicksum(x2[k, i, j]
                                  for j in N_d if j != i and (i, j) in A_set)),
                f"c7g_{i}_{k}")

    # ---- (7h) ----
    for i in N_c:
        for k in Kset:
            mdl.addConstr(
                s2p[k, i]
                >= s1[k, i]
                + BR * gp.quicksum(x2[k, j, i]
                                   for j in N_d if j != i and (j, i) in A_set)
                - M_big * (2 - z1[k, i]
                           - gp.quicksum(x2[k, i, j]
                                         for j in N_d if j != i
                                         and (i, j) in A_set)),
                f"c7h_{i}_{k}")

    # ---- (7i) Truck waits for drone recovery ----
    for i in N_c:
        for k in Kset:
            mdl.addConstr(
                s1p[k, i] >= s2[k, i] + BR
                - M_big * (2
                           - gp.quicksum(x2[k, j, i]
                                         for j in N_d if j != i
                                         and (j, i) in A_set)
                           - z1[k, i]),
                f"c7i_{i}_{k}")

    # ---- (8a) Drone arc energy upper bound ----
    for k in Kset:
        for (i, j) in A:
            mdl.addConstr(earc[k, i, j] <= E * x2[k, i, j],
                          f"c8a_{k}_{i}_{j}")

    # ---- (8b) Drone arc energy = α·(w0+w)·r' when active ----
    for k in Kset:
        for (i, j) in A:
            ev = alpha * w0 * dist[i, j]       # constant part
            ec = alpha * dist[i, j]             # coefficient of wpay
            # Lower bound (active when x2=1)
            mdl.addConstr(
                earc[k, i, j] >= ev + ec * wpay[k, i]
                - M_energy * (1 - x2[k, i, j]),
                f"c8bL_{k}_{i}_{j}")
            # Upper bound (always valid; 0 ≤ α(w0+w)r')
            mdl.addConstr(
                earc[k, i, j] <= ev + ec * wpay[k, i],
                f"c8bU_{k}_{i}_{j}")

    # ---- (9a) Hovering time bound ----
    hov_ub = E / P   # max hovering duration (0.5 h)
    for j in N_c:
        for k in Kset:
            mdl.addConstr(thov[k, j] <= hov_ub * tind[k, j],
                          f"c9a_{j}_{k}")

    # ---- (9b) Hovering indicator logic ----
    for j in N_c:
        for k in Kset:
            mdl.addConstr(s1[k, j] >= s2[k, j] - M_big * (1 - tind[k, j]),
                          f"c9b1_{j}_{k}")
            mdl.addConstr(s1[k, j] <= s2[k, j] + M_big * tind[k, j],
                          f"c9b2_{j}_{k}")

    # ---- (9c) Hovering time = s1 − s2 when indicator on ----
    for j in N_c:
        for k in Kset:
            mdl.addConstr(
                thov[k, j] >= s1[k, j] - s2[k, j]
                - M_big * (1 - tind[k, j]),
                f"c9cL_{j}_{k}")
            mdl.addConstr(
                thov[k, j] <= s1[k, j] - s2[k, j]
                + M_big * (1 - tind[k, j]),
                f"c9cU_{j}_{k}")

    # ---- Linearisation  thz1 = thov · z1  (McCormick) ----
    for j in N_c:
        for k in Kset:
            mdl.addConstr(thz1[k, j] <= hov_ub * z1[k, j], f"lz1_{j}_{k}")
            mdl.addConstr(thz1[k, j] <= thov[k, j],         f"lz2_{j}_{k}")
            mdl.addConstr(thz1[k, j] >= thov[k, j]
                          - hov_ub * (1 - z1[k, j]),         f"lz3_{j}_{k}")

    # ---- (10) Energy-accumulation bound at launch ----
    for i in N_o:
        for k in Kset:
            mdl.addConstr(
                enode[k, i] <= E * (2
                    - gp.quicksum(x0[k, i, j]
                                  for j in N_e if j != i and (i, j) in A_set)
                    - gp.quicksum(x1[k, i, j]
                                  for j in N_e if j != i and (i, j) in A_set)
                    - gp.quicksum(x2[k, i, j]
                                  for j in N_d if j != i and (i, j) in A_set)),
                f"c10_{i}_{k}")

    # ---- (11) Energy propagation at drone-served nodes ----
    for i in N_o:
        for j in N_d:
            if i != j and (i, j) in A_set:
                for k in Kset:
                    mdl.addConstr(
                        enode[k, j]
                        >= enode[k, i] + earc[k, i, j] + P * u_prim[j]
                        - M_energy_prop * (2 - x2[k, i, j] - z2[k, j]),
                        f"c11_{i}_{j}_{k}")

    # ---- (12) Energy capacity at drone return ----
    for i_d in N_d:
        for j in N_e:
            if i_d != j and (i_d, j) in A_set:
                for k in Kset:
                    ti = gp.quicksum(
                        x0[k, ip, j] + x1[k, ip, j]
                        for ip in N_o if ip != j and (ip, j) in A_set)
                    # hovering energy (linearised product for j ∈ N_c)
                    ht = P * thz1[k, j] if j in N_c_set else 0
                    mdl.addConstr(
                        enode[k, i_d] + earc[k, i_d, j] + ht
                        <= E + M_energy_cap * (2 - x2[k, i_d, j] - ti),
                        f"c12_{i_d}_{j}_{k}")

    # ---- (13a) Drone payload at launch ----
    for i in N_o:
        for k in Kset:
            le = (gp.quicksum(x0[k, i, j]
                              for j in N_e if j != i and (i, j) in A_set)
                  + gp.quicksum(x1[k, i, j]
                                for j in N_e if j != i and (i, j) in A_set)
                  + gp.quicksum(x2[k, i, j]
                                for j in N_d if j != i and (i, j) in A_set))
            mdl.addConstr(wpay[k, i] >= wdpay[k, i] - W * (2 - le),
                          f"c13aL_{i}_{k}")
            mdl.addConstr(wpay[k, i] <= wdpay[k, i] + W * (2 - le),
                          f"c13aU_{i}_{k}")

    # ---- (13b) Drone delivery weight bound at return ----
    for i_d in N_d:
        for j in N_e:
            if i_d != j and (i_d, j) in A_set:
                for k in Kset:
                    ti = gp.quicksum(
                        x0[k, ip, j] + x1[k, ip, j]
                        for ip in N_o if ip != j and (ip, j) in A_set)
                    mdl.addConstr(
                        wdpay[k, i_d] <= W * (2 - x2[k, i_d, j] - ti),
                        f"c13b_{i_d}_{j}_{k}")

    # ---- (13c) Drone delivery-weight propagation ----
    for i in N_o:
        for j in N_d:
            if i != j and (i, j) in A_set:
                for k in Kset:
                    mdl.addConstr(
                        wdpay[k, j] >= wdpay[k, i] - dd[j]
                        - M_payload * (2 - x2[k, i, j] - z2[k, j]),
                        f"c13cL_{i}_{j}_{k}")
                    mdl.addConstr(
                        wdpay[k, j] <= wdpay[k, i] - dd[j]
                        + M_payload * (2 - x2[k, i, j] - z2[k, j]),
                        f"c13cU_{i}_{j}_{k}")

    # ---- (13d) Drone total-weight propagation ----
    for i in N_o:
        for j in N_d:
            if i != j and (i, j) in A_set:
                for k in Kset:
                    mdl.addConstr(
                        wpay[k, j] >= wpay[k, i] - dd[j] + pp[j]
                        - M_payload * (2 - x2[k, i, j] - z2[k, j]),
                        f"c13dL_{i}_{j}_{k}")
                    mdl.addConstr(
                        wpay[k, j] <= wpay[k, i] - dd[j] + pp[j]
                        + M_payload * (2 - x2[k, i, j] - z2[k, j]),
                        f"c13dU_{i}_{j}_{k}")

    # ---- (14a) Truck initial load at depot ----
    for k in Kset:
        # Upper bound
        mdl.addConstr(
            vload[k, 0]
            <= Q * gp.quicksum(x0[k, 0, j] + x1[k, 0, j]
                               for j in N_c if (0, j) in A_set),
            f"c14a_ub_{k}")
        # Lower bound: Σ z1k_i·d_i + Σ z2k_i·d_i - wk_0·Σx2k_{0i}
        mdl.addConstr(
            vload[k, 0]
            >= gp.quicksum(dd[i] * z1[k, i] for i in N_c)
            + gp.quicksum(dd[i] * z2[k, i] for i in N_d)
            - wpay[k, 0] * gp.quicksum(x2[k, 0, i]
                                        for i in N_d if (0, i) in A_set),
            f"c14a_lb_{k}")

    # ---- (14b) Truck load propagation: no drone interaction ----
    for k in Kset:
        for i in N_o:
            for j in N_c:
                if i != j and (i, j) in A_set:
                    drone_in_j = gp.quicksum(x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)
                    drone_out_j = gp.quicksum(x2[k, jj, j] for jj in N_d if jj != j and (jj, j) in A_set)
                    mdl.addConstr(
                        vload[k, j] >= vload[k, i] + pp[j] - dd[j]
                        - M_truck_load * (1 + drone_out_j + drone_in_j
                                          - x0[k, i, j] - x1[k, i, j]),
                        f"c14bL_{k}_{i}_{j}")
                    mdl.addConstr(
                        vload[k, j] <= vload[k, i] + pp[j] - dd[j]
                        + M_truck_load * (1 + drone_out_j + drone_in_j
                                          - x0[k, i, j] - x1[k, i, j]),
                        f"c14bU_{k}_{i}_{j}")

    # ---- (14c) Truck load propagation: drone drops off at j ----
    for k in Kset:
        for i in N_o:
            for j in N_c:
                if i != j and (i, j) in A_set:
                    drone_in_j = gp.quicksum(x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)
                    drone_out_j = gp.quicksum(x2[k, jj, j] for jj in N_d if jj != j and (jj, j) in A_set)
                    mdl.addConstr(
                        vload[k, j] >= vload[k, i] + pp[j] - dd[j] - wpay[k, j]
                        - M_truck_load * (2 + drone_out_j
                                          - drone_in_j - x0[k, i, j]),
                        f"c14cL_{k}_{i}_{j}")
                    mdl.addConstr(
                        vload[k, j] <= vload[k, i] + pp[j] - dd[j] - wpay[k, j]
                        + M_truck_load * (2 + drone_out_j
                                          - drone_in_j - x0[k, i, j]),
                        f"c14cU_{k}_{i}_{j}")

    # ---- (14d) Truck load propagation: drone picks up at i' then truck goes i->j ----
    for k in Kset:
        for ip in N_d:
            for i in N_o:
                for j in N_c:
                    if i != j and (i, j) in A_set and ip != j and (ip, j) in A_set:
                        drone_out_j = gp.quicksum(x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)
                        mdl.addConstr(
                            vload[k, j] >= vload[k, i] + pp[j] - dd[j] + wpay[k, ip]
                            - M_truck_load * (2 + drone_out_j
                                              - x2[k, ip, j] - x1[k, i, j]),
                            f"c14dL_{k}_{ip}_{i}_{j}")
                        mdl.addConstr(
                            vload[k, j] <= vload[k, i] + pp[j] - dd[j] + wpay[k, ip]
                            + M_truck_load * (2 + drone_out_j
                                              - x2[k, ip, j] - x1[k, i, j]),
                            f"c14dU_{k}_{ip}_{i}_{j}")

    # ---- (14e) Truck load propagation: drone drops and picks at j ----
    for k in Kset:
        for ip in N_d:
            for i in N_o:
                for j in N_c:
                    if i != j and (i, j) in A_set and ip != j and (ip, j) in A_set:
                        drone_out_j = gp.quicksum(x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)
                        mdl.addConstr(
                            vload[k, j] >= vload[k, i] + pp[j] - dd[j] + wpay[k, ip] - wpay[k, j]
                            - M_truck_load * (3 - x2[k, ip, j] - drone_out_j
                                              - x0[k, i, j] - x1[k, i, j]),
                            f"c14eL_{k}_{ip}_{i}_{j}")
                        mdl.addConstr(
                            vload[k, j] <= vload[k, i] + pp[j] - dd[j] + wpay[k, ip] - wpay[k, j]
                            + M_truck_load * (3 - x2[k, ip, j] - drone_out_j
                                              - x0[k, i, j] - x1[k, i, j]),
                            f"c14eU_{k}_{ip}_{i}_{j}")

    # ---- (20a) Empty vehicle ⇒ no truck service ----
    for j in N_c:
        for k in Kset:
            mdl.addConstr(x0[k, 0, n + 1] + z1[k, j] <= 1,
                          f"c20a_{j}_{k}")

    # ---- (20b) Empty vehicle ⇒ no drone service ----
    for j in N_d:
        for k in Kset:
            mdl.addConstr(x0[k, 0, n + 1] + z2[k, j] <= 1,
                          f"c20b_{j}_{k}")

    # ---- MTZ subtour elimination (truck) ----
    for k in Kset:
        for (i, j) in A:
            if i in N_c_set and j in N_c_set:
                mdl.addConstr(
                    lmtz[k, j] >= lmtz[k, i] + 1
                    - (n + 1) * (1 - x0[k, i, j] - x1[k, i, j]),
                    f"mtz_{k}_{i}_{j}")

    # ---- Symmetry breaking (order unused vehicles) ----
    for k in range(K - 1):
        mdl.addConstr(x0[k, 0, n + 1] <= x0[k + 1, 0, n + 1],
                      f"sym_{k}")

    _warm41(mdl,locals())
    checked_optimize(mdl)
    solve_time = time_module.time() - wall_start

    # ================================================================
    # 10. EXTRACT RESULTS
    # ================================================================
    status_map = {
        GRB.OPTIMAL: "Optimal",
        GRB.INFEASIBLE: "Infeasible",
        GRB.INF_OR_UNBD: "InfOrUnbounded",
        GRB.UNBOUNDED: "Unbounded",
        GRB.TIME_LIMIT: "TimeLimit",
        GRB.NODE_LIMIT: "NodeLimit",
        GRB.SOLUTION_LIMIT: "SolutionLimit",
        GRB.INTERRUPTED: "Interrupted",
        GRB.SUBOPTIMAL: "SubOptimal",
    }
    result = {
        "status": status_map.get(mdl.status, f"GurobiStatus_{mdl.status}"),
        "objective_value": None,
        "solve_time": solve_time,
        "variables": {},
    }

    if mdl.SolCount > 0:
        result["objective_value"] = mdl.ObjVal
        result["best_bound"]=mdl.ObjBound;result["mip_gap"]=mdl.MIPGap
        result["validation"] = mdl._full_constraint_validation
        result["retained_business_audit"] = _check41(mdl,locals())
        result["decisions"]={v.VarName:v.X for v in mdl.getVars()}

        # -- Build readable routes --
        truck_routes = {}
        drone_routes = {}
        assignments = {}

        for k in Kset:
            # Truck adjacency
            adj_t = {}
            for (i, j) in A:
                if x0[k, i, j].X > 0.5 or x1[k, i, j].X > 0.5:
                    adj_t[i] = j
            if adj_t:
                route = [0]
                cur = 0
                while cur in adj_t and len(route) <= n + 2:
                    cur = adj_t[cur]
                    route.append(cur)
                # Keep only non-trivial routes
                if not (len(route) == 2 and route == [0, n + 1]):
                    truck_routes[k] = route

            # Drone adjacency
            adj_d = {}
            for (i, j) in A:
                if x2[k, i, j].X > 0.5:
                    adj_d[i] = j
            if adj_d:
                d_route = [0]
                cur = 0
                while cur in adj_d and len(d_route) <= n + 2:
                    cur = adj_d[cur]
                    d_route.append(cur)
                if not (len(d_route) == 2 and d_route == [0, n + 1]):
                    drone_routes[k] = d_route

            # Assignments
            a = {}
            for i in N_c:
                if z1[k, i].X > 0.5:
                    a[i] = "truck"
                elif z2[k, i].X > 0.5:
                    a[i] = "drone"
            if a:
                assignments[k] = a

        result["variables"] = {
            "truck_routes": {str(k): v for k, v in truck_routes.items()},
            "drone_routes": {str(k): v for k, v in drone_routes.items()},
            "customer_assignments": {
                str(k): {str(i): t for i, t in a.items()}
                for k, a in assignments.items()
            },
            "num_vehicles_used": sum(
                1 for k in Kset if x0[k, 0, n + 1].X < 0.5
            ),
        }

    return result



def _warm41(m,s):
    n=s['n'];K=s['Kset'];Nc=s['N_c'];dd=s['dd'];pp=s['pp'];Q=s['Q'];dist=s['truckdist'];x0=s['x0'];s1=s['s1'];s1p=s['s1p'];s2=s['s2'];s2p=s['s2p'];z1=s['z1'];v=s['vload'];l=s['lmtz'];bins=[[] for k in K];loads=[0]*len(K)
    for i in sorted(Nc,key=lambda q:-max(dd[q],pp[q])):
        feasible=[k for k in K if loads[k]+max(dd[i],pp[i])<=Q+1e-9]
        if not feasible:print('warm capacity failed',flush=True);return
        k=min(feasible,key=lambda q:loads[q] if loads[q] else 1e6);bins[k].append(i);loads[k]+=max(dd[i],pp[i])
    bins.sort(key=lambda b:not b)
    m.update()
    for q in m.getVars():q.Start=0
    for k in K:
        for i in Nc:l[k,i].Start=1
        for i,j in s['A']:s['flight_time'][k,i,j].Start=s['alpha']*s['w0']*s['dist'][i,j]/s['P']
        remaining=set(bins[k]);route=[0]
        while remaining:j=min(remaining,key=lambda q:dist[route[-1],q]);route.append(j);remaining.remove(j)
        route.append(n+1);load=sum(dd[i] for i in bins[k]);v[k,0].Start=load;time=0
        for order,(i,j) in enumerate(zip(route,route[1:]),1):
            x0[k,i,j].Start=1;time+=dist[i,j]/s['vT'];s1[k,j].Start=time;s2[k,j].Start=time
            if j in Nc:z1[k,j].Start=1;load+=pp[j]-dd[j];v[k,j].Start=load;l[k,j].Start=order;time+=s['u_serv'][j]
            s1p[k,j].Start=time;s2p[k,j].Start=time
    bad=[]
    for row in m.getConstrs():
        e=m.getRow(row);vv=sum(e.getCoeff(q)*e.getVar(q).Start for q in range(e.size()));res=abs(vv-row.RHS) if row.Sense=='=' else max(0,vv-row.RHS) if row.Sense=='<' else max(0,row.RHS-vv)
        if res>1e-5:bad.append([row.ConstrName,res])
    print('Warm41 linear violations',sorted(bad,key=lambda q:-q[1])[:12],flush=True)

def _check41(m,s):
    errs=[];peak=0;biz=[]
    for row in m.getConstrs():
        value=m.getRow(row).getValue();res=abs(value-row.RHS) if row.Sense=='=' else max(0,value-row.RHS) if row.Sense=='<' else max(0,row.RHS-value);peak=max(peak,res)
        if res>1e-5:errs.append([row.ConstrName,res])
    for row in m.getQConstrs():
        value=m.getQCRow(row).getValue();res=abs(value-row.QCRHS) if row.QCSense=='=' else max(0,value-row.QCRHS) if row.QCSense=='<' else max(0,row.QCRHS-value);peak=max(peak,res)
        if res>1e-5:errs.append([row.QCName,res])
    for v in m.getVars():
        res=max(0,v.LB-v.X,v.X-v.UB,abs(v.X-round(v.X)) if v.VType!='C' else 0);peak=max(peak,res)
        if res>1e-5:errs.append([v.VarName,res])
    x0,x1,x2=s['x0'],s['x1'],s['x2'];z1,z2=s['z1'],s['z2'];flights=[]
    for i in s['N_c']:
        if abs(sum(z1[k,i].X+z2[k,i].X for k in s['Kset'])-1)>1e-5:biz.append(['serve_once',i])
    for k in s['Kset']:
        truck={(i,j) for i,j in s['A'] if x0[k,i,j].X+x1[k,i,j].X>.5};drone={(i,j) for i,j in s['A'] if x2[k,i,j].X>.5};route=[0]
        while route[-1]!=s['n']+1 and len(route)<=s['n']+2:
            nxt=[j for i,j in truck if i==route[-1]]
            if len(nxt)!=1:break
            route.append(nxt[0])
        if route[-1]!=s['n']+1 or len(truck)!=len(route)-1:biz.append(['truck_connectivity',k])
        for launch in [0]+[i for i in s['N_c'] if z1[k,i].X>.5]:
            cand=[j for i,j in drone if i==launch]
            if not cand:continue
            seq=[launch];energy=0;payload=s['wpay'][k,launch].X
            while len(seq)<=s['n']+2:
                cand=[j for i,j in drone if i==seq[-1]]
                if len(cand)!=1:biz.append(['drone_path',k,seq]);break
                i=seq[-1];j=cand[0];energy+=s['alpha']*(s['w0']+payload)*s['dist'][i,j];seq.append(j)
                if j==s['n']+1 or (j in s['N_c'] and z1[k,j].X>.5):
                    if j!=s['n']+1:energy+=s['P']*max(0,s['s1'][k,j].X-s['s2'][k,j].X)
                    break
                if z2[k,j].X<.5:biz.append(['drone_unserved_intermediate',k,j])
                energy+=s['P']*s['u_prim'][j];payload+=s['pp'][j]-s['dd'][j]
                if payload>s['W']+1e-5 or payload< -1e-5:biz.append(['drone_payload',k,j,payload])
            if energy>s['E']+1e-5:biz.append(['drone_energy',k,seq,energy])
            flights.append({'vehicle':k,'nodes':seq,'energy_Wh':energy})
    obj=s['cT']*sum((x0[k,i,j].X+x1[k,i,j].X)*s['truckdist'][i,j] for k in s['Kset'] for i,j in s['A'] if (i,j)!=(0,s['n']+1))+s['cF']*(sum(v.X for v in s['earc'].values())+s['P']*sum(z2[k,i].X*s['u_prim'][i] for k in s['Kset'] for i in s['N_d'])+s['P']*sum(v.X for v in s['thov'].values()))+s['c0']*sum(1-x0[k,0,s['n']+1].X for k in s['Kset'])
    return {'passed':not errs and not biz and abs(obj-m.ObjVal)<1e-5,'max_residual':peak,'row_errors':errs[:20],'business_errors':biz,'drone_flights':flights,'independent_objective':obj,'objective_error':abs(obj-m.ObjVal)}
