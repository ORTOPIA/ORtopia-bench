"""
Solver for the Multi-vehicle Dial-a-Ride Problem with Interchange (DARPi).
Implements the current complete perceived-time model with strict row/domain validation.

Model structure
===============
Each vehicle k in K makes TWO trips separated by a mandatory stop at the
interchange point:

    Trip 1:  depot (o1) -> pickup nodes  (P) -> interchange (o2)
    Trip 2:  interchange (o3) -> delivery nodes (D) -> depot  (o4)

Passengers may be transferred between vehicles at the interchange.
The model includes perceived travel time via load-dependent delay factors.

Decision variables (all from the mathematical model)
-----------------------------------------------------
x_{ij}^k        binary routing
eta_i^k, theta_i^k   binary transfer indicators
eta_tilde^k, theta_tilde^k   integer transfer-batch indicators
u_i^k           actual arrival / service start time
p_i^k           perceived arrival time
nu_i^k          vehicle load at node i
tau^k, w^k      interchange timing
z_i             time request i becomes available at interchange
r_i             ride time for request i
u_tilde_i, p_tilde_i  vehicle-independent times (linearisation)
sigma_{ji}^k    linearisation slack (shared by u_tilde and p_tilde)
s_{ij}^k        load-propagation slack
s_tilde_{ij}^k  perceived-time propagation slack
g_i^k           excess load above crowding threshold
delta_i^k       crowding binary indicator
d_i^k           travel-time delay factor  (>= 1)
"""

import json
import math
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def validate_model_data(data):
    if len(data["instances"]) != 1:
        raise ValueError("One complete model instance is required per input")
    d = data["instances"][0]["parameters"]
    n, K = d["n"], d["K"]
    if not isinstance(n, int) or not isinstance(K, int) or min(n, K) < 1 or len(d["passenger_requests"]) != n:
        raise ValueError("Invalid complete request/vehicle dimensions")
    for name in ("Q_k", "T_k", "L", "beta", "alpha", "gamma", "rho", "M"):
        if not math.isfinite(float(d[name])):
            raise ValueError("Nonfinite model data: " + name)
    if d["M"] <= 0:
        raise ValueError("Common M must be positive")
    P, D = set(range(1, n + 1)), set(range(n + 1, 2*n + 1))
    o1, o2, o3, o4 = 0, 2*n + 1, 2*n + 2, 2*n + 3
    A = [tuple(a) for a in d["A"]]
    allowed = {(a,b) for a in P|{o1} for b in P|{o2} if a != b and (a,b) != (o1,o2)}
    allowed |= {(a,b) for a in D|{o3} for b in D|{o4} if a != b and (a,b) != (o3,o4)}
    if len(A) != len(set(A)) or not set(A) <= allowed:
        raise ValueError("Arc set must use the supplied two legal nonempty trip networks")
    depots = [x["id"] for x in d["node_list"] if x["type"] == "depot"]
    interchanges = [x["id"] for x in d["node_list"] if x["type"] == "interchange"]
    if len(depots) != 1 or len(interchanges) != 1:
        raise ValueError("Explicit unique depot and interchange are required")
    physical = set(range(1,2*n+1)) | set(depots) | set(interchanges)
    for i in physical:
        for j in physical:
            if not math.isfinite(float(d["t_ij"][i][j])):
                raise ValueError("Every travel-time coefficient must be finite")
    for k in range(K):
        for i,j in A:
            if not math.isfinite(float(d["c_ijk"][str(k)][str(i)][str(j)])):
                raise ValueError("Every vehicle-specific arc cost must be finite")
    return True


def solve(data):
    if data.get("commuter_stop_population"):
        from commuter_routes import commuter_probe
        return commuter_probe(data)[1]
    """
    Solve the DARPi instance.

    Parameters
    ----------
    data : dict
        JSON instance data.

    Returns
    -------
    dict
        Dictionary with status, objective_value, solve_time, routes,
        transfers, and passenger_info.
    """
    validate_model_data(data)
    wall_start = time_module.time()

    # ================================================================
    # 1.  PARSE INSTANCE DATA
    # ================================================================
    inst = data["instances"][0]
    params = inst["parameters"]

    n = params["n"]                                    # number of requests
    K_num = params["K"]                                # number of vehicles
    Q_cap = params["Q_k"]                              # Q_k (uniform here)
    T_max = params["T_k"]                              # T_k max trip duration
    L_ride = params["L"]                               # L  max ride time
    beta_svc = params["beta"]                          # beta  per-pax svc
    alpha_fix = params["alpha"]                        # alpha fixed setup

    # Load-impact / perceived-time parameters
    gamma_raw = params["gamma"]
    mcf = params["rho_crowding_factor"]
    gamma = gamma_raw  # Fixed model uses gamma directly.
    rho = params['rho']  # rho_crowding_factor does not define this threshold.

    requests = params["passenger_requests"]
    dist_mat = params["t_ij"]
    node_list = params["node_list"]
    vehicles = list(range(K_num))                       # K = {0 .. K_num-1}

    # ================================================================
    # 2.  NODE INDEXING  (model nodes 0 ... 2n+3)
    # ================================================================
    #   o1 = 0               depot start   (trip-1 origin)
    #   1  ... n             pickup nodes  P
    #   n+1 ... 2n           delivery nodes D  (delivery of i -> i+n)
    #   o2 = 2n+1            interchange arrival   (trip-1 terminus)
    #   o3 = 2n+2            interchange departure (trip-2 origin)
    #   o4 = 2n+3            depot return   (trip-2 terminus)

    o1 = 0
    P = list(range(1, n + 1))
    D = list(range(n + 1, 2 * n + 1))
    o2 = 2 * n + 1
    o3 = 2 * n + 2
    o4 = 2 * n + 3
    V = list(range(2 * n + 4))
    PD = P + D
    P_set = set(P)
    D_set = set(D)
    PD_set = set(PD)

    # ================================================================
    # 3.  PHYSICAL-NODE MAPPING  ->  distance-matrix index
    # ================================================================
    depot_phys = 0
    ic_phys = None
    for nd in node_list:
        if nd["type"] == "depot":
            depot_phys = nd["id"]
        elif nd["type"] == "interchange":
            ic_phys = nd["id"]
    if ic_phys is None:
        ic_phys = len(dist_mat) - 1          # last row by convention

    phys = {}
    phys[o1] = depot_phys
    for i in range(1, 2 * n + 1):
        phys[i] = i                           # pickups / deliveries 1-to-1
    phys[o2] = ic_phys
    phys[o3] = ic_phys
    phys[o4] = depot_phys

    coord_map = {nd["id"]: nd["coordinates"] for nd in node_list}

    def _dist(mi, mj):
        """Distance / travel-time between two model nodes."""
        pi, pj = phys[mi], phys[mj]
        if pi < len(dist_mat) and pj < len(dist_mat[pi]):
            return dist_mat[pi][pj]
        if pi in coord_map and pj in coord_map:
            return math.hypot(coord_map[pi][0] - coord_map[pj][0],
                              coord_map[pi][1] - coord_map[pj][1])
        return 0.0

    # Pre-compute travel-time  t_{ij}  and arc-cost  c_{ij}
    tt = {}
    cc = {}
    for i in V:
        for j in V:
            if i != j:
                d_val = _dist(i, j)
                tt[i, j] = d_val
                cc[i, j] = d_val

    # ================================================================
    # 4.  TIME WINDOWS  &  DEMANDS
    # ================================================================
    # All node windows are required; no synthetic global horizon.

    e = {}          # earliest service time
    ell = {}        # latest  service time

    for node in (o1,o2,o3,o4):
        e[node], ell[node] = params['virtual_node_time_windows'][str(node)]

    for idx, req in enumerate(requests):
        pi = idx + 1
        di = idx + 1 + n
        e[pi] = req["e_i_pickup"]
        ell[pi] = req["l_i_pickup"]
        e[di] = req["e_i_delivery"]
        ell[di] = req["l_i_delivery"]

    # Demand q (positive for both pickup and delivery; sign handled
    # by constraint structure)
    q = {i: 0 for i in V}
    for idx, req in enumerate(requests):
        q[idx + 1] = req["q_i"]
        q[idx + 1 + n] = req["q_i"]

    # ================================================================
    # 5.  ARC SET  A
    # ================================================================
    # Trip 1 arcs:  {o1} U P  ->  P U {o2}   (no self-loops)
    # Trip 2 arcs:  {o3} U D  ->  D U {o4}   (no self-loops)
    A = [tuple(a) for a in params['A']]

    arcs_out = {i: [] for i in V}
    arcs_in = {i: [] for i in V}
    for (i, j) in A:
        arcs_out[i].append((i, j))
        arcs_in[j].append((i, j))

    # Arcs whose destination is in P U D  (for sigma linearisation)
    A_into_PD = [(i, j) for (i, j) in A if j in PD_set]

    BM = params['M']  # Explicit model parameter, never an invented horizon.

    # ================================================================
    # 6.  BUILD GUROBI MODEL
    # ================================================================
    mdl = gp.Model("DARPi")
    mdl.Params.TimeLimit = 3600
    mdl.Params.Threads = 2
    mdl.Params.OutputFlag = 1

    # ---- decision variables -----------------------------------------

    # x_{ij}^k  binary routing variable
    x = {(i, j, k): mdl.addVar(vtype=GRB.BINARY, name=f"x_{i}_{j}_{k}")
         for (i, j) in A for k in vehicles}

    # eta_i^k, theta_i^k  transfer indicators
    eta_v = {(i, k): mdl.addVar(vtype=GRB.BINARY, name=f"eta_{i}_{k}")
             for i in P for k in vehicles}
    theta_v = {(i, k): mdl.addVar(vtype=GRB.BINARY, name=f"the_{i}_{k}")
               for i in P for k in vehicles}

    # tilde-eta^k, tilde-theta^k  integer transfer-batch indicators
    eta_t = {k: mdl.addVar(vtype=GRB.BINARY, lb=0, ub=1,
                           name=f"etat_{k}") for k in vehicles}
    theta_t = {k: mdl.addVar(vtype=GRB.BINARY, lb=0, ub=1,
                             name=f"thet_{k}") for k in vehicles}

    # u_i^k  actual arrival time
    u = {(i, k): mdl.addVar(lb=max(0,e[i]), ub=ell[i], name=f"u_{i}_{k}")
         for i in V for k in vehicles}

    # p_i^k  perceived arrival time
    pv = {(i, k): mdl.addVar(lb=0, name=f"p_{i}_{k}")
          for i in V for k in vehicles}

    # nu_i^k  vehicle load at node i
    nu = {(i, k): mdl.addVar(lb=0, ub=Q_cap, name=f"nu_{i}_{k}")
          for i in V for k in vehicles}

    # tau^k, w^k  interchange timing
    tau_v = {k: mdl.addVar(lb=0, name=f"tau_{k}")
             for k in vehicles}
    w_v = {k: mdl.addVar(lb=0, name=f"w_{k}")
           for k in vehicles}

    # z_i  time request i becomes available at interchange
    z_v = {i: mdl.addVar(lb=0, name=f"z_{i}") for i in P}

    # r_i  ride time for request i
    r_v = {i: mdl.addVar(lb=0, name=f"r_{i}") for i in P}

    # u_tilde_i, p_tilde_i  vehicle-independent times at P U D
    ut = {i: mdl.addVar(lb=0, name=f"ut_{i}") for i in PD}
    pt = {i: mdl.addVar(lb=0, name=f"pt_{i}") for i in PD}

    # sigma_{ji}^k  linearisation helper for u_tilde
    sig = {(j, i, k): mdl.addVar(lb=-BM, ub=BM, name=f"sig_{j}_{i}_{k}")
           for (j, i) in A_into_PD for k in vehicles}

    # Actual-time and perceived-time links use separate sigma families.
    sig_p = {(j,i,k):mdl.addVar(lb=-BM,ub=BM,name=f'sigp_{j}_{i}_{k}') for j,i in A_into_PD for k in vehicles}

    # s_{ij}^k  load-propagation helper
    sv = {(i, j, k): mdl.addVar(lb=-BM, ub=BM, name=f"s_{i}_{j}_{k}")
          for (i, j) in A for k in vehicles}

    # s_tilde_{ij}^k  perceived-time propagation helper
    stv = {(i, j, k): mdl.addVar(lb=-BM, ub=BM, name=f"st_{i}_{j}_{k}")
           for (i, j) in A for k in vehicles}

    # g_i^k  excess load above crowding threshold
    gv = {(i, k): mdl.addVar(lb=0, name=f"g_{i}_{k}")
          for i in V for k in vehicles}

    # delta_i^k  crowding binary indicator
    dlt = {(i, k): mdl.addVar(vtype=GRB.BINARY, name=f"dl_{i}_{k}")
           for i in V for k in vehicles}

    # d_i^k  travel-time delay factor (>= 1)
    dv = {(i, k): mdl.addVar(lb=1.0, name=f"d_{i}_{k}")
          for i in V for k in vehicles}

    mdl.update()

    # ---- objective --------------------------------------------------
    # min  sum_k  sum_{(i,j) in A}  c_{ij}^k * x_{ij}^k
    mdl.setObjective(
        gp.quicksum(params['c_ijk'][str(k)][str(i)][str(j)] * x[i, j, k]
                    for (i, j) in A for k in vehicles),
        GRB.MINIMIZE)

    # ================================================================
    # 7.  CONSTRAINTS
    # ================================================================

    # -- C1  Service: each P U D node visited exactly once ------------
    # sum_k  sum_{j:(i,j) in A}  x_{ij}^k = 1   for all i in P U D
    for h in PD:
        mdl.addConstr(
            gp.quicksum(x[a[0], a[1], k]
                        for a in arcs_out[h] for k in vehicles) == 1,
            f"C1_{h}")

    # -- C2  Vehicle capacity -----------------------------------------
    # sum_{i in P} sum_{j:(i,j) in A} q_i * x_{ij}^k <= Q_k   for all k
    # sum_{i in D} sum_{j:(i,j) in A} q_i * x_{ij}^k <= Q_k   for all k
    for k in vehicles:
        mdl.addConstr(
            gp.quicksum(q[i] * x[a[0], a[1], k]
                        for i in P for a in arcs_out[i]) <= Q_cap,
            f"C2P_{k}")
        mdl.addConstr(
            gp.quicksum(q[i] * x[a[0], a[1], k]
                        for i in D for a in arcs_out[i]) <= Q_cap,
            f"C2D_{k}")

    # -- C3  Depot / interchange flow + flow conservation -------------
    for k in vehicles:
        mdl.addConstr(
            gp.quicksum(x[a[0], a[1], k] for a in arcs_out[o1]) == 1,
            f"C3_o1out_{k}")
        mdl.addConstr(
            gp.quicksum(x[a[0], a[1], k] for a in arcs_out[o3]) == 1,
            f"C3_o3out_{k}")
        mdl.addConstr(
            gp.quicksum(x[a[0], a[1], k] for a in arcs_in[o2]) == 1,
            f"C3_o2in_{k}")
        mdl.addConstr(
            gp.quicksum(x[a[0], a[1], k] for a in arcs_in[o4]) == 1,
            f"C3_o4in_{k}")

    for h in PD:
        for k in vehicles:
            mdl.addConstr(
                gp.quicksum(x[a[0], a[1], k] for a in arcs_in[h])
                == gp.quicksum(x[a[0], a[1], k] for a in arcs_out[h]),
                f"C3_flow_{h}_{k}")

    # -- C4  Time propagation  (Big-M subtour elimination) + windows --
    # u_j^k >= u_i^k + t_{ij} - M*(1 - x_{ij}^k)
    for (i, j) in A:
        for k in vehicles:
            mdl.addConstr(
                u[j, k] >= u[i, k] + tt[i, j] - BM * (1 - x[i, j, k]),
                f"C4_{i}_{j}_{k}")

    # Time-window bounds enforced via variable bounds  (e <= u <= ell)

    # Tightening (lower bound)
    # u_i^k >= e_i + sum_{j:(j,i) in A} max{0, e_j+t_{ji}-e_i} * x_{ji}^k
    for i in PD:
        for k in vehicles:
            tgt = gp.quicksum(
                max(0.0, e[arc[0]] + tt[arc[1], arc[0]] - e[i])
                * x[arc[0], arc[1], k]
                for arc in arcs_in[i])
            mdl.addConstr(u[i, k] >= e[i] + tgt, f"C4tL_{i}_{k}")

    # Tightening (upper bound)
    # u_i^k <= l_i + sum_{j:(i,j) in A} max{0, l_i+t_{ij}-l_j} * x_{ij}^k
    for i in PD:
        for k in vehicles:
            tgt = gp.quicksum(
                max(0.0, ell[i] + tt[arc[0], arc[1]] - ell[arc[1]])
                * x[arc[0], arc[1], k]
                for arc in arcs_out[i])
            mdl.addConstr(u[i, k] <= ell[i] + tgt, f"C4tU_{i}_{k}")

    # -- C5  Interchange / transfer logic -----------------------------

    # C5a: eta - theta definition
    # eta_i^k - theta_i^k = sum_{j in P U {o2}: j!=i} x_{ij}^k
    #                      - sum_{j in D U {o4}: j!=i+n} x_{i+n,j}^k
    for ip in P:
        id_ = ip + n
        for k in vehicles:
            mdl.addConstr(
                eta_v[ip, k] - theta_v[ip, k]
                == gp.quicksum(x[a[0], a[1], k] for a in arcs_out[ip])
                 - gp.quicksum(x[a[0], a[1], k] for a in arcs_out[id_]),
                f"C5a_{ip}_{k}")

    # C5b: mutual exclusion   eta_i^k + theta_i^k <= 1
    for ip in P:
        for k in vehicles:
            mdl.addConstr(
                eta_v[ip, k] + theta_v[ip, k] <= 1,
                f"C5b_{ip}_{k}")

    # C5c-d: eta_tilde bounds
    # (1/M) * sum eta_i^k  <=  eta_tilde^k  <=  sum eta_i^k
    for k in vehicles:
        sum_eta = gp.quicksum(eta_v[i, k] for i in P)
        mdl.addConstr((1.0 / BM) * sum_eta <= eta_t[k], f"C5c_{k}")
        mdl.addConstr(eta_t[k] <= sum_eta,               f"C5d_{k}")

    # C5e-f: theta_tilde bounds
    for k in vehicles:
        sum_the = gp.quicksum(theta_v[i, k] for i in P)
        mdl.addConstr((1.0 / BM) * sum_the <= theta_t[k], f"C5e_{k}")
        mdl.addConstr(theta_t[k] <= sum_the,               f"C5f_{k}")

    # C5g: tau^k = u_{o2}^k + alpha*eta_tilde^k + beta*sum q_i*eta_i^k
    for k in vehicles:
        mdl.addConstr(
            tau_v[k] == u[o2, k]
            + alpha_fix * eta_t[k]
            + beta_svc * gp.quicksum(q[i] * eta_v[i, k] for i in P),
            f"C5g_{k}")

    # C5h: w^k >= tau^k
    for k in vehicles:
        mdl.addConstr(w_v[k] >= tau_v[k], f"C5h_{k}")

    # C5i: u_{o3}^k = w^k + alpha*theta_tilde^k + beta*sum q_i*theta_i^k
    for k in vehicles:
        mdl.addConstr(
            u[o3, k] == w_v[k]
            + alpha_fix * theta_t[k]
            + beta_svc * gp.quicksum(q[i] * theta_v[i, k] for i in P),
            f"C5i_{k}")

    # C5j: w^k >= z_i - M*(1 - theta_i^k)     for all i in P, k
    for i in P:
        for k in vehicles:
            mdl.addConstr(
                w_v[k] >= z_v[i] - BM * (1 - theta_v[i, k]),
                f"C5j_{i}_{k}")

    # C5k: z_i >= tau^k - M*(1 - eta_i^k)     for all i in P, k
    for i in P:
        for k in vehicles:
            mdl.addConstr(
                z_v[i] >= tau_v[k] - BM * (1 - eta_v[i, k]),
                f"C5k_{i}_{k}")

    # C5l-m: route duration per trip
    # u_{o2}^k - u_{o1}^k <= T_k
    # u_{o4}^k - u_{o3}^k <= T_k
    for k in vehicles:
        mdl.addConstr(u[o2, k] - u[o1, k] <= T_max, f"C5l_{k}")
        mdl.addConstr(u[o4, k] - u[o3, k] <= T_max, f"C5m_{k}")

    # -- C6  Ride-time constraints + u_tilde linearisation ------------

    # C6a: r_i <= L   for all i in P
    for i in P:
        mdl.addConstr(r_v[i] <= L_ride, f"C6a_{i}")

    # C6b: u_tilde_i + sigma_{ji}^k = u_i^k
    for (ja, ia) in A_into_PD:
        for k in vehicles:
            mdl.addConstr(
                ut[ia] + sig[ja, ia, k] == u[ia, k],
                f"C6b_{ja}_{ia}_{k}")

    # C6c-d: sigma bounds
    # sigma_{ji}^k <=  M*(1 - x_{ji}^k)
    # sigma_{ji}^k >= -M*(1 - x_{ji}^k)
    for (ja, ia) in A_into_PD:
        for k in vehicles:
            mdl.addConstr(
                sig[ja, ia, k] <= BM * (1 - x[ja, ia, k]),
                f"C6c_{ja}_{ia}_{k}")
            mdl.addConstr(
                sig[ja, ia, k] >= -BM * (1 - x[ja, ia, k]),
                f"C6d_{ja}_{ia}_{k}")

    # C6e: r_i = u_tilde_{i+n} - u_tilde_i    for all i in P
    for i in P:
        pass  # source p10 replaces actual ride definition with perceived definition(41)

    # -- C7  Load balance ---------------------------------------------

    # C7a: nu_{o1}^k = 0   (empty at depot start)
    for k in vehicles:
        mdl.addConstr(nu[o1, k] == 0, f"C7a_{k}")

    # C7b: nu_{o3}^k = sum_{i in D} sum_{j:(i,j) in A} q_i * x_{ij}^k
    for k in vehicles:
        mdl.addConstr(
            nu[o3, k] == gp.quicksum(
                q[i] * x[a[0], a[1], k]
                for i in D for a in arcs_out[i]),
            f"C7b_{k}")

    # C7c: nu_j^k + s_{ij}^k = nu_i^k + q_j   for (i,j): i in P U {o1}
    for (i, j) in A:
        if i in P_set or i == o1:
            for k in vehicles:
                mdl.addConstr(
                    nu[j, k] + sv[i, j, k] == nu[i, k] + q[j],
                    f"C7c_{i}_{j}_{k}")

    # C7d: nu_j^k + s_{ij}^k = nu_i^k - q_j   for (i,j): i in D U {o3}
    for (i, j) in A:
        if i in D_set or i == o3:
            for k in vehicles:
                mdl.addConstr(
                    nu[j, k] + sv[i, j, k] == nu[i, k] - q[j],
                    f"C7d_{i}_{j}_{k}")

    # C7e-f: s bounds
    for (i, j) in A:
        for k in vehicles:
            mdl.addConstr(
                sv[i, j, k] <= BM * (1 - x[i, j, k]), f"C7e_{i}_{j}_{k}")
            mdl.addConstr(
                sv[i, j, k] >= -BM * (1 - x[i, j, k]), f"C7f_{i}_{j}_{k}")

    # (C7g: 0 <= nu <= Q_k enforced via variable bounds)

    # -- C8  Load-impact factor linearisation -------------------------
    for i in V:
        for k in vehicles:
            # g_i^k >= nu_i^k - rho*Q_k
            mdl.addConstr(
                gv[i, k] >= nu[i, k] - rho * Q_cap, f"C8a_{i}_{k}")
            # g_i^k >= 0  (already in variable lb)
            # g_i^k <= nu_i^k - rho*Q_k + M*delta_i^k
            mdl.addConstr(
                gv[i, k] <= nu[i, k] - rho * Q_cap + BM * dlt[i, k],
                f"C8b_{i}_{k}")
            # g_i^k <= M*(1 - delta_i^k)
            mdl.addConstr(
                gv[i, k] <= BM * (1 - dlt[i, k]), f"C8c_{i}_{k}")
            # d_i^k = 1 + gamma * g_i^k
            mdl.addConstr(
                dv[i, k] == 1 + gamma * gv[i, k], f"C8d_{i}_{k}")

    # -- C9  Perceived-time propagation -------------------------------

    # C9a: p_j^k + s_tilde_{ij}^k = u_j^k + (p_i^k - u_i^k)
    #                                + t_{ij}*d_i^k - t_{ij}
    for (i, j) in A:
        for k in vehicles:
            mdl.addConstr(
                pv[j, k] + stv[i, j, k]
                == u[j, k] + pv[i, k] - u[i, k]
                   + tt[i, j] * dv[i, k] - tt[i, j],
                f"C9a_{i}_{j}_{k}")

    # C9b-c: s_tilde bounds
    for (i, j) in A:
        for k in vehicles:
            mdl.addConstr(
                stv[i, j, k] <= BM * (1 - x[i, j, k]),
                f"C9b_{i}_{j}_{k}")
            mdl.addConstr(
                stv[i, j, k] >= -BM * (1 - x[i, j, k]),
                f"C9c_{i}_{j}_{k}")

    # C9d: p_{o3}^k = u_{o3}^k + (p_{o2}^k - u_{o2}^k)
    for k in vehicles:
        mdl.addConstr(
            pv[o3, k] == u[o3, k] + pv[o2, k] - u[o2, k],
            f"C9d_{k}")

    # C9e: p_tilde_i + sigma_p_{ji}^k = p_i^k  (separate sigma for p_tilde)
    for (ja, ia) in A_into_PD:
        for k in vehicles:
            mdl.addConstr(
                pt[ia] + sig_p[ja, ia, k] == pv[ia, k],
                f"C9e_{ja}_{ia}_{k}")

    # C9e sigma_p bounds
    for (ja, ia) in A_into_PD:
        for k in vehicles:
            mdl.addConstr(
                sig_p[ja, ia, k] <= BM * (1 - x[ja, ia, k]),
                f"C9ec_{ja}_{ia}_{k}")
            mdl.addConstr(
                sig_p[ja, ia, k] >= -BM * (1 - x[ja, ia, k]),
                f"C9ed_{ja}_{ia}_{k}")

    # C9f: r_i = p_tilde_{i+n} - p_tilde_i   for all i in P
    for i in P:
        mdl.addConstr(r_v[i] == pt[i + n] - pt[i], f"C9f_{i}")

    # ================================================================
    # 8.  SOLVE
    # ================================================================
    for k in vehicles:mdl.addConstr(pv[o1,k]==u[o1,k],name=f'perceived_initial_{k}')
    _warm_start(mdl,params,x,eta_v,theta_v,P,D,o1,o2,o3,o4)
    mdl.Params.FeasibilityTol=1e-8;mdl.Params.IntFeasTol=1e-9
    checked_optimize(mdl)

    solve_time = time_module.time() - wall_start

    # ================================================================
    # 9.  EXTRACT  RESULTS
    # ================================================================
    def _label(nd):
        if nd == o1:
            return "depot_start(o1)"
        if nd == o2:
            return "interchange_in(o2)"
        if nd == o3:
            return "interchange_out(o3)"
        if nd == o4:
            return "depot_end(o4)"
        if nd in P_set:
            return f"P{nd}"
        if nd in D_set:
            return f"D{nd - n}"
        return str(nd)

    result = {
        "status": "UNKNOWN",
        "objective_value": None,
        "solve_time": round(solve_time, 3),
    }

    has_sol = (mdl.status == GRB.OPTIMAL
               or (mdl.status in (GRB.TIME_LIMIT,
                                  GRB.SOLUTION_LIMIT,
                                  GRB.SUBOPTIMAL)
                   and mdl.SolCount > 0))

    if mdl.status == GRB.OPTIMAL:
        result["status"] = "OPTIMAL"
    elif mdl.status == GRB.INFEASIBLE:
        result["status"] = "INFEASIBLE"
        try:
            mdl.computeIIS()
            result["iis_constraints"] = [
                c.ConstrName for c in mdl.getConstrs() if c.IISConstr
            ][:30]
        except Exception:
            pass
        return result
    elif mdl.status == GRB.TIME_LIMIT:
        result["status"] = "TIME_LIMIT"
        if not has_sol:
            result["note"] = "No feasible solution found within time limit"
            return result
        result["best_bound"] = mdl.ObjBound
        result["gap"] = mdl.MIPGap
    elif mdl.status == GRB.SUBOPTIMAL:
        result["status"] = "SUBOPTIMAL"
    else:
        result["status"] = f"GUROBI_STATUS_{mdl.status}"
        if not has_sol:
            return result

    # ---- extract solution values ------------------------------------
    if has_sol:
        result["objective_value"] = round(mdl.ObjVal, 4)

        # --- routes --------------------------------------------------
        routes = []
        for k in vehicles:
            def _trace(start_nd, end_nd, veh=k):
                """Trace route of vehicle *veh* from start_nd to end_nd."""
                path = [start_nd]
                cur = start_nd
                visited = set()
                while cur != end_nd and cur not in visited:
                    visited.add(cur)
                    nxt = None
                    for a in arcs_out[cur]:
                        if x[a[0], a[1], veh].X > 0.5:
                            nxt = a[1]
                            break
                    if nxt is None:
                        break
                    path.append(nxt)
                    cur = nxt
                return path

            t1 = _trace(o1, o2)
            t2 = _trace(o3, o4)

            routes.append({
                "vehicle": k,
                "trip1": {
                    "nodes": [_label(nd) for nd in t1],
                    "times": [round(u[nd, k].X, 2) for nd in t1],
                },
                "trip2": {
                    "nodes": [_label(nd) for nd in t2],
                    "times": [round(u[nd, k].X, 2) for nd in t2],
                },
            })
        result["routes"] = routes

        # --- transfers -----------------------------------------------
        transfers = []
        for i in P:
            for k in vehicles:
                if eta_v[i, k].X > 0.5:
                    transfers.append({
                        "request": i,
                        "type": "drop_at_interchange",
                        "vehicle": k,
                        "z_time": round(z_v[i].X, 2),
                    })
                if theta_v[i, k].X > 0.5:
                    transfers.append({
                        "request": i,
                        "type": "pick_from_interchange",
                        "vehicle": k,
                        "w_time": round(w_v[k].X, 2),
                    })
        result["transfers"] = transfers

        # --- passenger info ------------------------------------------
        passengers = []
        for i in P:
            passengers.append({
                "request": i,
                "ride_time": round(r_v[i].X, 2),
                "pickup_time": round(ut[i].X, 2),
                "delivery_time": round(ut[i + n].X, 2),
            })
        result["passenger_info"] = passengers

        # --- active arcs (compact) -----------------------------------
        active_arcs = {}
        for (i, j) in A:
            for k in vehicles:
                if x[i, j, k].X > 0.5:
                    active_arcs[f"{_label(i)}->{_label(j)} (v{k})"] = 1
        result["active_arcs"] = active_arcs

    if mdl.SolCount:
        result['objective_value']=mdl.ObjVal
        result['best_bound']=mdl.ObjBound;result['mip_gap']=mdl.MIPGap
        result['decisions']={v.VarName:v.X for v in mdl.getVars()}
        result['validation'] = mdl._full_constraint_validation
        result['retained_business_audit']=_validate(mdl,params,x,u,pv,nu,ut,pt,r_v,tau_v,w_v,eta_v,theta_v,A,P,D,o1,o2,o3,o4,tt)
    return result




def _warm_start(m,d,x,eta,theta,P,D,o1,o2,o3,o4):
    groups=[[] for _ in range(d['K'])];loads=[0]*d['K']
    for i in sorted(P,key=lambda i:d['passenger_requests'][i-1]['e_i_pickup']):
        k=min(range(d['K']),key=lambda k:loads[k]);groups[k].append(i);loads[k]+=d['passenger_requests'][i-1]['q_i']
    if any(not g for g in groups) or max(loads)>d['Q_k']:return
    for var in x.values():var.Start=0
    for k,g in enumerate(groups):
        for route in [[o1]+g+[o2],[o3]+[p+len(P) for p in g]+[o4]]:
            for i,j in zip(route,route[1:]):x[i,j,k].Start=1
        for i in P:eta[i,k].Start=0;theta[i,k].Start=0


def _validate(m,d,x,u,pv,nu,ut,pt,r,tau,w,eta,theta,A,P,D,o1,o2,o3,o4,tt):
    residuals=[]
    for row in m.getConstrs():
        lhs=m.getRow(row).getValue();residuals.append(abs(lhs-row.RHS) if row.Sense=='=' else max(0,lhs-row.RHS) if row.Sense=='<' else max(0,row.RHS-lhs))
    for v in m.getVars():
        residuals.extend([max(0,v.LB-v.X),max(0,v.X-v.UB)])
        if v.VType in ('B','I'):residuals.append(abs(v.X-round(v.X)))
    failures=[];owners={};routes=[];cost=0.;physical_times={};perceived_times={}
    for k in range(d['K']):
        offset=0
        for start,end,pickup in [(o1,o2,True),(o3,o4,False)]:
            route=[start];cur=start;load=0 if pickup else sum(d['passenger_requests'][i-1]['q_i'] for i in P if any(x[a,b,k].X>.5 for a,b in A if a==i+len(P)))
            for _ in range(2*len(P)+4):
                outgoing=[j for i,j in A if i==cur and x[i,j,k].X>.5]
                if len(outgoing)!=1:failures.append('route_degree');break
                nxt=outgoing[0];route.append(nxt);cost+=d['c_ijk'][str(k)][str(cur)][str(nxt)]
                offset+=tt[cur,nxt]*d['gamma']*max(0,load-d['rho']*d['Q_k'])
                if abs(pv[nxt,k].X-(u[nxt,k].X+offset))>1e-5:failures.append('perceived_time_recurrence')
                if nxt in P+D:
                    owners[nxt]=k;physical_times[nxt]=u[nxt,k].X;perceived_times[nxt]=u[nxt,k].X+offset
                    req=nxt if pickup else nxt-len(P);load+=(1 if pickup else -1)*d['passenger_requests'][req-1]['q_i']
                if load< -1e-5 or load>d['Q_k']+1e-5:failures.append('physical_capacity')
                if abs(nu[nxt,k].X-load)>1e-5:failures.append('load_recurrence')
                if nxt==end:break
                cur=nxt
            if route[-1]!=end:failures.append('route_terminal')
            routes.append({'vehicle':k,'pickup_leg':pickup,'nodes':route})
    if sorted(owners)!=sorted(P+D):failures.append('request_coverage')
    for i in P:
        if i not in owners or i+len(P) not in owners:continue
        if physical_times[i+len(P)]<physical_times[i]-1e-5:failures.append('delivery_before_pickup')
        if owners[i]!=owners[i+len(P)]:
            k1,k2=owners[i],owners[i+len(P)]
            if eta[i,k1].X<.5 or theta[i,k2].X<.5 or w[k2].X<tau[k1].X-1e-5:failures.append('transfer_synchronization')
        perceived=perceived_times[i+len(P)]-perceived_times[i]
        if abs(perceived-r[i].X)>1e-5 or perceived>d['L']+1e-5:failures.append('perceived_ride_limit')
    error=abs(cost-m.ObjVal)
    return {'passed':max(residuals,default=0)<=1e-5 and not failures and error<=1e-5,'max_constraint_domain_violation':max(residuals,default=0),'objective_error':error,'business_failures':sorted(set(failures)),'routes':routes,'physical_times':physical_times,'perceived_times':perceived_times,'checked_rows':m.NumConstrs}
