"""
Solver for Problem 07: Dynamic Supply Chain Network Design
Multi-period, multi-commodity, capacity planning and pricing MILP.

Uses Gurobi (gurobipy) strictly following the mathematical model from
02_mathematical_model.tex.

Decision Variables:
  X_{i,t}           binary   plant i open in period t
  Y_{i,t}           binary   warehouse i open in period t
  Z_{i,e,o,t}       binary   expansion option e for process o at plant i, period t
  D_{l,m,t,n}       binary   price level l for product m, period t, sub-period n
  Q_{i,m,t,n}       cont.    production at plant i, product m, period t, sub-period n
  H_{i,m,t,n}       cont.    inventory at warehouse i, product m, period t, sub-period n
  S_{i,j,m,t,n}     cont.    flow from i to j, product m, period t, sub-period n
  G_{i,o,t}         cont.    capacity of process o at plant i, period t
  U_{i,m,l,t,n}     cont.    unmet demand at customer i, product m, price level l
  Nc_t              cont.    net capital expenditure, period t
  w_t               cont.    remaining budget, period t
"""

import json
import sys
import time
import os
import math

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def solve(data,time_limit=3600):
    if data.get('customer_market_assembly',{}).get('encoding')=='district_outlets_v1':
        import sys
        from customer_markets import solve_markets
        return solve_markets(data,sys.modules[__name__],budget=time_limit)
    """
    Solve the Dynamic Supply Chain Network Design problem.

    Args:
        data: dict or path to the JSON instance file.

    Returns:
        Dictionary with status, objective_value, solve_time, and variable values.
    """
    # ================================================================
    # 1. Load Instance Data
    # ================================================================
    if isinstance(data, str):
        with open(data, "r", encoding="utf-8") as f:
            data = json.load(f)

    start_time = time.time()

    # Exact canonical arrays; no numerical parameter is inferred or fabricated.
    # Each axis follows the index ranges below; t/n arrays use chronological order.
    required = ['sizes','PR','Dem','MC','HC','SC','TC_pw','TC_ww','TC_wc',
                'f_pw','f_ww','CO_plant','CO_wh','CU_plant','CU_wh','CA','CC',
                'K','SW','OW','UF_p','UF_w','c_F','c_SW','c_OW','c_M','c_Cap',
                'Umax','Capmax','IR','B','X0','Y0','H0']
    d = data.get('fixed_model_data', {})
    missing = [k for k in required if k not in d]
    if missing:
        return {'status':'missing_input', 'objective_value':None, 'variables':{},
                'missing_fields':['fixed_model_data.'+k for k in missing],
                'note':'No cost averaging, synthetic demand, unit coefficients, 1% charges, big-M, or zero initial state is supplied by the solver.'}
    from itertools import product
    dims = d['sizes']
    for name in ['P','W','C','O','M','NT','N','E','L']:
        if type(dims.get(name)) is not int or dims[name] < 1:
            raise ValueError('sizes.'+name+' must be a positive integer')
    nP,nW,nC,nO,nM,NT,nN,nE,nL = [dims[k] for k in ['P','W','C','O','M','NT','N','E','L']]
    P_set,W_set,C_set,O_set,M_set,E_set,L_set = [range(v) for v in [nP,nW,nC,nO,nM,nE,nL]]
    T_set,N_set = range(1,NT+1),range(1,nN+1)
    def table(name, axes):
        root=d[name]
        def validate(v,depth):
            if depth==len(axes):
                if isinstance(v,bool) or not isinstance(v,(float,int)) or not math.isfinite(v):
                    raise ValueError(name+': all entries must be finite numbers')
            else:
                if not isinstance(v,list) or len(v)!=len(axes[depth]):
                    raise ValueError(name+': wrong array dimension at depth '+str(depth))
                for z in v:validate(z,depth+1)
        validate(root,0)
        out={}
        for positions in product(*[range(len(x)) for x in axes]):
            val=root
            for j in positions:val=val[j]
            key=tuple(axes[j][positions[j]] for j in range(len(axes)))
            out[key[0] if len(key)==1 else key]=float(val)
        return out
    PR = table('PR', [M_set,L_set,T_set,N_set])
    Dem = table('Dem', [C_set,M_set,L_set,T_set,N_set])
    MC = table('MC', [P_set,O_set,M_set])
    HC = table('HC', [W_set,M_set])
    SC = table('SC', [C_set,M_set])
    TC_pw = table('TC_pw', [P_set,W_set,M_set])
    TC_ww = table('TC_ww', [W_set,W_set,M_set])
    TC_wc = table('TC_wc', [W_set,C_set,M_set])
    f_pw = table('f_pw', [P_set,W_set])
    f_ww = table('f_ww', [W_set,W_set])
    CO_plant = table('CO_plant', [P_set,T_set])
    CO_wh = table('CO_wh', [W_set,T_set])
    CU_plant = table('CU_plant', [P_set,T_set])
    CU_wh = table('CU_wh', [W_set,T_set])
    CA = table('CA', [P_set,E_set,O_set,T_set])
    CC = table('CC', [P_set,E_set,O_set,T_set])
    K = table('K', [P_set,O_set,E_set])
    SW = table('SW', [W_set])
    OW = table('OW', [W_set])
    UF_p = table('UF_p', [P_set])
    UF_w = table('UF_w', [W_set])
    c_F = table('c_F', [M_set])
    c_SW = table('c_SW', [M_set])
    c_OW = table('c_OW', [M_set])
    c_M = table('c_M', [O_set,M_set])
    c_Cap = table('c_Cap', [O_set])
    Umax = table('Umax', [P_set,O_set])
    Capmax = table('Capmax', [P_set])
    IR = table('IR', [range(NT+1)])
    B = table('B', [range(NT)])
    X0 = table('X0', [P_set])
    Y0 = table('Y0', [W_set])
    H0 = table('H0', [W_set,M_set])
    if any(v not in (0,1) for v in list(X0.values())+list(Y0.values())):
        raise ValueError('X0/Y0 must explicitly specify binary initial states')
    if any(v<0 for v in H0.values()):
        raise ValueError('H0 must explicitly specify nonnegative initial inventories')
    if any(f_pw[i,j]==0 for i in P_set for j in W_set) or any(f_ww[i,j]==0 for i in W_set for j in W_set if i!=j):
        raise ValueError('A shipment-frequency divisor is zero')

    model = gp.Model("DynamicSCND")
    model.Params.TimeLimit = time_limit
    model.Params.FeasibilityTol = 1e-8
    model.Params.IntFeasTol = 1e-8
    model.Params.NumericFocus = 2
    model.Params.Threads = 2
    model.Params.OutputFlag = 1

    # ================================================================
    # 5. Decision Variables
    # ================================================================

    # --- Binary ---
    X     = model.addVars(P_set, T_set, vtype=GRB.BINARY, name="X")
    Y     = model.addVars(W_set, T_set, vtype=GRB.BINARY, name="Y")
    Z     = model.addVars(P_set, E_set, O_set, T_set,
                          vtype=GRB.BINARY, name="Z")
    D_var = model.addVars(L_set, M_set, T_set, N_set,
                          vtype=GRB.BINARY, name="D")

    # --- Continuous: production, inventory, flows ---
    Q    = model.addVars(P_set, M_set, T_set, N_set, lb=0.0, name="Q")
    H    = model.addVars(W_set, M_set, T_set, N_set, lb=0.0, name="H")
    S_pw = model.addVars(P_set, W_set, M_set, T_set, N_set,
                         lb=0.0, name="S_pw")
    ww_keys = [(i, j, m, t, n)
               for i in W_set for j in W_set if i != j
               for m in M_set for t in T_set for n in N_set]
    S_ww = model.addVars(ww_keys, lb=0.0, name="S_ww")
    S_wc = model.addVars(W_set, C_set, M_set, T_set, N_set,
                         lb=0.0, name="S_wc")

    # --- Continuous: capacity, unmet demand ---
    G     = model.addVars(P_set, O_set, T_set, lb=0.0, name="G")
    U_var = model.addVars(C_set, M_set, L_set, T_set, N_set,
                          lb=0.0, name="U")

    # --- Budget variables ---
    Nc = model.addVars(range(NT), lb=0.0, name="Nc")       # t = 0 .. NT-1
    w  = model.addVars(range(NT + 1), lb=0.0, name="w")    # t = 0 .. NT

    # ================================================================
    # 6. Objective Function  (maximize)
    # ================================================================

    # (a) Revenue:  sum_t sum_n [ sum_{i in C} sum_m sum_l  PR * Dem * D ]
    obj_revenue = gp.quicksum(
        PR[m, l, t, n] * Dem[i, m, l, t, n] * D_var[l, m, t, n]
        for t in T_set for n in N_set
        for i in C_set for m in M_set for l in L_set
    )

    # (b) Lost revenue:  sum PR * U
    obj_lost_rev = gp.quicksum(
        PR[m, l, t, n] * U_var[i, m, l, t, n]
        for t in T_set for n in N_set
        for i in C_set for m in M_set for l in L_set
    )

    # (c) Production cost:  sum Q * (sum_o MC)
    obj_prod_cost = gp.quicksum(
        Q[i, m, t, n] * sum(MC[i, o, m] for o in O_set)
        for t in T_set for n in N_set
        for i in P_set for m in M_set
    )

    # (d) Holding cost:  sum HC * (H + pipeline_in_from_plants + pipeline_in_from_warehouses)
    obj_hold_cost = gp.quicksum(
        HC[j, m] * (
            H[j, m, t, n]
            + gp.quicksum(
                S_pw[ip, j, m, t, n] / (2.0 * f_pw[ip, j])
                for ip in P_set)
            + gp.quicksum(
                S_ww[ip, j, m, t, n] / (2.0 * f_ww[ip, j])
                for ip in W_set if ip != j)
        )
        for t in T_set for n in N_set
        for j in W_set for m in M_set
    )

    # (e) Shortage penalty:  sum U * SC
    obj_short_cost = gp.quicksum(
        U_var[i, m, l, t, n] * SC[i, m]
        for t in T_set for n in N_set
        for i in C_set for m in M_set for l in L_set
    )

    # (f) Transportation cost
    obj_trans_cost = (
        gp.quicksum(
            TC_pw[i, j, m] * S_pw[i, j, m, t, n]
            for t in T_set for n in N_set
            for i in P_set for j in W_set for m in M_set)
        + gp.quicksum(
            TC_ww[i, j, m] * S_ww[i, j, m, t, n]
            for t in T_set for n in N_set
            for i in W_set for j in W_set if i != j
            for m in M_set)
        + gp.quicksum(
            TC_wc[i, j, m] * S_wc[i, j, m, t, n]
            for t in T_set for n in N_set
            for i in W_set for j in C_set for m in M_set)
    )

    # (g) Capacity expansion operating cost:
    #     sum_t [ sum_i sum_o sum_{t'<=t} sum_e  Z_{i,e,o,t'} * CC_{i,e,o,t} ]
    obj_cap_op = gp.quicksum(
        Z[i, e, o, tp] * CC[i, e, o, t]
        for t in T_set
        for i in P_set for o in O_set
        for tp in range(1, t + 1)
        for e in E_set
    )

    # (h) Facility upkeep:  sum_t ( sum_i X*CU  +  sum_j Y*CU )
    obj_upkeep = (
        gp.quicksum(X[i, t] * CU_plant[i, t]
                    for t in T_set for i in P_set)
        + gp.quicksum(Y[j, t] * CU_wh[j, t]
                      for t in T_set for j in W_set)
    )

    obj_fixed = obj_cap_op + obj_upkeep

    # (i) Terminal value:  IR_{NT} * w_{NT}
    obj_terminal = IR[NT] * w[NT]

    # --- Assemble ---
    model.setObjective(
        (obj_revenue - obj_lost_rev)
        - obj_prod_cost
        - obj_hold_cost
        - obj_short_cost
        - obj_trans_cost
        - obj_fixed
        + obj_terminal,
        GRB.MAXIMIZE
    )

    # ================================================================
    # 7. Constraints
    # ================================================================

    # ---- (2) Production-shipment balance ----
    #   Q_{i,m,t,n} = sum_j S_{i,j,m,t,n}   (plant -> warehouses)
    for i in P_set:
        for m in M_set:
            for t in T_set:
                for n in N_set:
                    model.addConstr(
                        Q[i, m, t, n]
                        == gp.quicksum(S_pw[i, j, m, t, n] for j in W_set),
                        name=f"c2_{i}_{m}_{t}_{n}")

    # ---- (3) Warehouse flow balance  n > 1 ----
    #   H_{j,m,t,n-1} + inflow = H_{j,m,t,n} + outflow
    for j in W_set:
        for m in M_set:
            for t in T_set:
                for n in N_set:
                    if n > 1:
                        model.addConstr(
                            H[j, m, t, n - 1]
                            + gp.quicksum(S_pw[ip, j, m, t, n]
                                          for ip in P_set)
                            + gp.quicksum(S_ww[ip, j, m, t, n]
                                          for ip in W_set if ip != j)
                            == H[j, m, t, n]
                            + gp.quicksum(S_wc[j, c, m, t, n]
                                          for c in C_set)
                            + gp.quicksum(S_ww[j, jp, m, t, n]
                                          for jp in W_set if jp != j),
                            name=f"c3_{j}_{m}_{t}_{n}")

    # ---- (4) Warehouse flow balance  n = 1  (inter-period carry-over) ----
    #   H_{j,m,t-1,|N|} + inflow = H_{j,m,t,1} + outflow
    for j in W_set:
        for m in M_set:
            for t in T_set:
                # Explicit time-zero inventory or previous-period ending inventory
                prev_H = H0[j,m] if t == 1 else H[j, m, t - 1, nN]
                model.addConstr(
                    prev_H
                    + gp.quicksum(S_pw[ip, j, m, t, 1] for ip in P_set)
                    + gp.quicksum(S_ww[ip, j, m, t, 1]
                                  for ip in W_set if ip != j)
                    == H[j, m, t, 1]
                    + gp.quicksum(S_wc[j, c, m, t, 1] for c in C_set)
                    + gp.quicksum(S_ww[j, jp, m, t, 1]
                                  for jp in W_set if jp != j),
                    name=f"c4_{j}_{m}_{t}")

    # ---- (5) Flow capacity: plant -> warehouse ----
    #   sum_m c^F_m * S_{i,j,m} <= UF_i * Y_{j,t}
    for i in P_set:
        for j in W_set:
            for t in T_set:
                for n in N_set:
                    model.addConstr(
                        gp.quicksum(c_F[m] * S_pw[i, j, m, t, n]
                                    for m in M_set)
                        <= UF_p[i] * Y[j, t],
                        name=f"c5_{i}_{j}_{t}_{n}")

    # ---- (6) Flow capacity: warehouse -> warehouse (i != j) ----
    for i in W_set:
        for j in W_set:
            if i != j:
                for t in T_set:
                    for n in N_set:
                        model.addConstr(
                            gp.quicksum(c_F[m] * S_ww[i, j, m, t, n]
                                        for m in M_set)
                            <= UF_w[i] * Y[j, t],
                            name=f"c6_{i}_{j}_{t}_{n}")

    # ---- (7) Flow capacity: warehouse -> customer ----
    for i in W_set:
        for j in C_set:
            for t in T_set:
                for n in N_set:
                    model.addConstr(
                        gp.quicksum(c_F[m] * S_wc[i, j, m, t, n]
                                    for m in M_set)
                        <= UF_w[i],
                        name=f"c7_{i}_{j}_{t}_{n}")

    # ---- (8) Exactly one price level per (m, t, n) ----
    for m in M_set:
        for t in T_set:
            for n in N_set:
                model.addConstr(
                    gp.quicksum(D_var[l, m, t, n] for l in L_set) == 1,
                    name=f"c8_{m}_{t}_{n}")

    # ---- (9) Unmet demand upper bound ----
    #   U_{i,m,l,t,n} <= D_{l,m,t,n} * Dem_{i,m,l,t,n}
    for i in C_set:
        for m in M_set:
            for l in L_set:
                for t in T_set:
                    for n in N_set:
                        model.addConstr(
                            U_var[i, m, l, t, n]
                            <= D_var[l, m, t, n] * Dem[i, m, l, t, n],
                            name=f"c9_{i}_{m}_{l}_{t}_{n}")

    # ---- (10) Customer demand balance ----
    #   sum_{i in W} S_{i,j,m,t,n} + sum_l U_{j,m,l,t,n}
    #       = sum_l D_{l,m,t,n} * Dem_{j,m,l,t,n}
    for j in C_set:
        for m in M_set:
            for t in T_set:
                for n in N_set:
                    model.addConstr(
                        gp.quicksum(S_wc[i, j, m, t, n] for i in W_set)
                        + gp.quicksum(U_var[j, m, l, t, n] for l in L_set)
                        == gp.quicksum(
                            D_var[l, m, t, n] * Dem[j, m, l, t, n]
                            for l in L_set),
                        name=f"c10_{j}_{m}_{t}_{n}")

    # ---- (11) Plant monotonicity  X_{i,t} >= X_{i,t-1} ----
    for i in P_set:
        for t in T_set:
            if t >= 1:
                model.addConstr(X[i, t] >= (X0[i] if t == 1 else X[i, t - 1]),
                                name=f"c11_{i}_{t}")

    # ---- (12) Warehouse monotonicity  Y_{j,t} >= Y_{j,t-1} ----
    for j in W_set:
        for t in T_set:
            if t >= 1:
                model.addConstr(Y[j, t] >= (Y0[j] if t == 1 else Y[j, t - 1]),
                                name=f"c12_{j}_{t}")

    # ---- (13) Warehouse storage capacity ----
    #   sum_m c^SW_m * (H + (1/f)*S_pw_in + (1/f)*S_ww_in) <= SW_j * Y_{j,t}
    for j in W_set:
        for t in T_set:
            for n in N_set:
                model.addConstr(
                    gp.quicksum(
                        c_SW[m] * (
                            H[j, m, t, n]
                            + gp.quicksum(
                                S_pw[ip, j, m, t, n] / f_pw[ip, j]
                                for ip in P_set)
                            + gp.quicksum(
                                S_ww[ip, j, m, t, n] / f_ww[ip, j]
                                for ip in W_set if ip != j)
                        )
                        for m in M_set
                    ) <= SW[j] * Y[j, t],
                    name=f"c13_{j}_{t}_{n}")

    # ---- (14) Warehouse outbound handling capacity ----
    #   sum_{j in C} sum_m c^OW_m * S_{i,j} + sum_{j in W\{i}} sum_m c^OW_m * S_{i,j}
    #       <= OW_i * Y_{i,t}
    for i_w in W_set:
        for t in T_set:
            for n in N_set:
                model.addConstr(
                    gp.quicksum(
                        c_OW[m] * S_wc[i_w, j, m, t, n]
                        for j in C_set for m in M_set)
                    + gp.quicksum(
                        c_OW[m] * S_ww[i_w, jp, m, t, n]
                        for jp in W_set if jp != i_w
                        for m in M_set)
                    <= OW[i_w] * Y[i_w, t],
                    name=f"c14_{i_w}_{t}_{n}")

    # ---- (15) Expansion requires plant open ----
    #   sum_e Z_{i,e,o,t} <= X_{i,t}
    for i in P_set:
        for o in O_set:
            for t in T_set:
                model.addConstr(
                    gp.quicksum(Z[i, e, o, t] for e in E_set) <= X[i, t],
                    name=f"c15_{i}_{o}_{t}")

    # ---- (16) Capacity definition ----
    #   G_{i,o,t} = sum_{t'<=t} sum_e Z_{i,e,o,t'} * K_{i,o,e}
    for i in P_set:
        for o in O_set:
            for t in T_set:
                model.addConstr(
                    G[i, o, t] == gp.quicksum(
                        Z[i, e, o, tp] * K[i, o, e]
                        for tp in range(1, t + 1)
                        for e in E_set),
                    name=f"c16_{i}_{o}_{t}")

    # ---- (17) Production capacity per process ----
    #   sum_m c^M_{o,m} * Q_{i,m,t,n} <= U^max_{i,o} * G_{i,o,t}
    for i in P_set:
        for o in O_set:
            for t in T_set:
                for n in N_set:
                    model.addConstr(
                        gp.quicksum(c_M[o, m] * Q[i, m, t, n]
                                    for m in M_set)
                        <= Umax[i, o] * G[i, o, t],
                        name=f"c17_{i}_{o}_{t}_{n}")

    # ---- (18) Plant total capacity limit ----
    #   sum_o c^Cap_o * G_{i,o,t} <= Cap^max_i * X_{i,t}
    for i in P_set:
        for t in T_set:
            model.addConstr(
                gp.quicksum(c_Cap[o] * G[i, o, t] for o in O_set)
                <= Capmax[i] * X[i, t],
                name=f"c18_{i}_{t}")

    # ---- (19) Net capital expenditure ----
    #   Nc_t = sum_i (X_{i,t+1} - X_{i,t}) * CO + ...
    #   for t in {0, ..., NT-1}
    for t in range(NT):                    # t = 0, 1, ..., NT-1
        t_next = t + 1                     # t+1 in the model
        if t == 0:
            # Explicit initial states from the instance, never defaulted to zero.
            model.addConstr(
                Nc[t]
                == gp.quicksum((X[i, t_next] - X0[i]) * CO_plant[i, t_next]
                               for i in P_set)
                + gp.quicksum((Y[j, t_next] - Y0[j]) * CO_wh[j, t_next]
                              for j in W_set)
                + gp.quicksum(Z[i, e, o, t_next] * CA[i, e, o, t_next]
                              for i in P_set for e in E_set
                              for o in O_set),
                name=f"c19_{t}")
        else:
            model.addConstr(
                Nc[t]
                == gp.quicksum(
                    (X[i, t_next] - X[i, t]) * CO_plant[i, t_next]
                    for i in P_set)
                + gp.quicksum(
                    (Y[j, t_next] - Y[j, t]) * CO_wh[j, t_next]
                    for j in W_set)
                + gp.quicksum(
                    Z[i, e, o, t_next] * CA[i, e, o, t_next]
                    for i in P_set for e in E_set for o in O_set),
                name=f"c19_{t}")

    # ---- (20) Budget constraint  t = 0 ----
    #   Nc_0 + w_0 = B_0
    model.addConstr(Nc[0] + w[0] == B[0], name="c20")

    # ---- (21) Budget constraint  t = 1, ..., NT-1 ----
    #   Nc_t + w_t = B_t + IR_{t-1} * w_{t-1}
    for t in range(1, NT):
        model.addConstr(
            Nc[t] + w[t] == B[t] + IR[t - 1] * w[t - 1],
            name=f"c21_{t}")

    # ---- (22) Terminal budget ----
    #   w_{NT} = IR_{NT-1} * w_{NT-1}
    model.addConstr(w[NT] == IR[NT - 1] * w[NT - 1], name="c22")

    # ================================================================
    # 8. Solve
    # ================================================================
    checked_optimize(model)

    solve_time = time.time() - start_time

    # ================================================================
    # 9. Extract Results
    # ================================================================
    status_map = {
        1: "LOADED",       2: "OPTIMAL",      3: "INFEASIBLE",
        4: "INF_OR_UNBD",  5: "UNBOUNDED",    6: "CUTOFF",
        7: "ITERATION_LIMIT", 8: "NODE_LIMIT", 9: "TIME_LIMIT",
        10: "SOLUTION_LIMIT", 11: "INTERRUPTED", 12: "NUMERIC",
        13: "SUBOPTIMAL",  14: "INPROGRESS",  15: "USER_OBJ_LIMIT",
        16: "WORK_LIMIT",  17: "MEM_LIMIT",
    }

    result = {
        "status": status_map.get(model.Status, f"UNKNOWN_{model.Status}"),
        "objective_value": None,
        "solve_time": solve_time,
        "variables": {},
    }

    if model.SolCount > 0:
        result["objective_value"] = model.ObjVal
        result["validation"] = model._full_constraint_validation
        result["all_variable_values"] = {v.VarName:v.X for v in model.getVars()}

        # --- Strategic decisions ---
        for i in P_set:
            for t in T_set:
                val = X[i, t].X
                if abs(val) > 1e-6:
                    result["variables"][f"X_{i}_{t}"] = val

        for j in W_set:
            for t in T_set:
                val = Y[j, t].X
                if abs(val) > 1e-6:
                    result["variables"][f"Y_{j}_{t}"] = val

        for i in P_set:
            for e in E_set:
                for o in O_set:
                    for t in T_set:
                        val = Z[i, e, o, t].X
                        if abs(val) > 1e-6:
                            result["variables"][f"Z_{i}_{e}_{o}_{t}"] = val

        # --- Price level decisions ---
        for l in L_set:
            for m in M_set:
                for t in T_set:
                    for n in N_set:
                        val = D_var[l, m, t, n].X
                        if abs(val) > 1e-6:
                            result["variables"][f"D_{l}_{m}_{t}_{n}"] = val

        # --- Production (nonzero) ---
        for i in P_set:
            for m in M_set:
                for t in T_set:
                    for n in N_set:
                        val = Q[i, m, t, n].X
                        if abs(val) > 1e-6:
                            result["variables"][f"Q_{i}_{m}_{t}_{n}"] = val

        # --- Inventory (nonzero) ---
        for j in W_set:
            for m in M_set:
                for t in T_set:
                    for n in N_set:
                        val = H[j, m, t, n].X
                        if abs(val) > 1e-6:
                            result["variables"][f"H_{j}_{m}_{t}_{n}"] = val

        # --- Flows (nonzero) ---
        for i in P_set:
            for j in W_set:
                for m in M_set:
                    for t in T_set:
                        for n in N_set:
                            val = S_pw[i, j, m, t, n].X
                            if abs(val) > 1e-6:
                                result["variables"][
                                    f"S_pw_{i}_{j}_{m}_{t}_{n}"] = val

        for (i, j, m, t, n) in ww_keys:
            val = S_ww[i, j, m, t, n].X
            if abs(val) > 1e-6:
                result["variables"][f"S_ww_{i}_{j}_{m}_{t}_{n}"] = val

        for i in W_set:
            for j in C_set:
                for m in M_set:
                    for t in T_set:
                        for n in N_set:
                            val = S_wc[i, j, m, t, n].X
                            if abs(val) > 1e-6:
                                result["variables"][
                                    f"S_wc_{i}_{j}_{m}_{t}_{n}"] = val

        # --- Process capacity (nonzero) ---
        for i in P_set:
            for o in O_set:
                for t in T_set:
                    val = G[i, o, t].X
                    if abs(val) > 1e-6:
                        result["variables"][f"G_{i}_{o}_{t}"] = val

        # --- Unmet demand (nonzero) ---
        for i in C_set:
            for m in M_set:
                for l in L_set:
                    for t in T_set:
                        for n in N_set:
                            val = U_var[i, m, l, t, n].X
                            if abs(val) > 1e-6:
                                result["variables"][
                                    f"U_{i}_{m}_{l}_{t}_{n}"] = val

        # --- Budget variables ---
        for t in range(NT):
            result["variables"][f"Nc_{t}"] = Nc[t].X
        for t in range(NT + 1):
            result["variables"][f"w_{t}"] = w[t].X
        
    return result
        

# ====================================================================
# Main entry point
# ====================================================================
if __name__ == "__main__":
    if len(sys.argv) > 1:
        inst_path = sys.argv[1]
    else:
        script_dir = os.path.dirname(os.path.abspath(__file__))
        inst_path = os.path.join(script_dir, "instances", "train", "small_2.json")

    with open(inst_path, 'r', encoding='utf-8') as f:
        data = json.load(f)

    result = solve(data)
    print(json.dumps(result, indent=2, ensure_ascii=False, default=str))
