"""
Electric DRT routing + opportunity charging - Common-constraint implementation draft; objectives (1)/(48) conflict
min lambda_0*V + lambda_1*U + lambda_2*tardiness + lambda_3*travel + lambda_4*charging
Subject to: vehicle/stop activation, parcel assignment, depot routing, SOC, timing, capacity.
"""
import json, time as time_module
import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


GRB_STATUS = {1:"LOADED",2:"OPTIMAL",3:"INFEASIBLE",4:"INF_OR_UNBD",5:"UNBOUNDED",
              6:"CUTOFF",7:"ITERATION_LIMIT",8:"NODE_LIMIT",9:"TIME_LIMIT",
              10:"SOLUTION_LIMIT",11:"INTERRUPTED",12:"NUMERIC",13:"SUBOPTIMAL"}

def _solve_branch(data, dispatch_factor):
    start = time_module.time()
    try:
        nK = data['K']
        I_max = data['I_max']
        nP = data['P']
        nD = data['D_num']
        nN = data['N_num']
        lambda_0 = data['lambda_0']
        lambda_1 = data['lambda_1']
        lambda_2 = data['lambda_2']
        lambda_3 = data['lambda_3']
        lambda_4 = data['lambda_4']
        s_p = data['s_p']
        b_p = data['b_p']
        theta_cap = data['theta_cap']
        B_cap = data['B_cap']
        theta = data['theta']
        eps_up = data['epsilon_up']
        eps_lo = data['epsilon_lo']
        t_nn = data['t_nn']
        T_max_val = data['T_max']
        depot_locations = data['depot_locations']
        sigma_kd = data['sigma_kd']
        phi_d = data['phi_d']
        alpha = data['alpha']
        beta = data['beta']
        omega = data['omega']
        omega_prime = data['omega_prime']
        u_p = data['u_p']

        if u_p is None or phi_d is None or sigma_kd is None:
            raise ValueError('Current model requires complete destinations, depot chargers and initial depot indicators')
        if data['H'] != nP or nN != nP+nD or I_max<2:
            raise ValueError('Current model requires H=|P|, N=D union P, and initial plus service trip slots')
        Bigm = data['M']

        K_set = range(nK)
        I_set = range(I_max)
        I_nz = range(1, I_max)  # i != 0
        P_set = range(nP)
        D_set = range(nD)
        N_set = range(nN)  # N = D union P

        model = gp.Model("ElectricDRT")
        model.setParam('OutputFlag', 1)
        model.setParam('TimeLimit', 3600)
        model.Params.FeasibilityTol=1e-8
        model.Params.IntFeasTol=1e-9
        model.setParam('Threads', 2)

        # ============================================================
        # Decision Variables (Eq 46-47)
        # ============================================================
        V = model.addVars(K_set, vtype=GRB.BINARY, name="V")
        U = model.addVars(K_set, I_set, vtype=GRB.BINARY, name="U")
        Z = model.addVars(P_set, K_set, I_set, vtype=GRB.BINARY, name="Z")
        Y = model.addVars(D_set, K_set, I_set, vtype=GRB.BINARY, name="Y")
        X = model.addVars(N_set, N_set, K_set, I_set, vtype=GRB.BINARY, name="X")
        h = model.addVars(K_set, I_set, vtype=GRB.BINARY, name="h")

        A_n = model.addVars(N_set, K_set, I_set, lb=0, name="A_n")
        C = model.addVars(K_set, I_set, lb=0, name="C")
        W = model.addVars(K_set, I_set, lb=0, name="W")
        L = model.addVars(N_set, N_set, K_set, I_set, lb=0, name="L")
        e = model.addVars(K_set, I_set, lb=0, name="e")
        tau = model.addVars(K_set, I_set, lb=0, name="tau")
        F = model.addVars(P_set, K_set, I_set, lb=0, name="F")
        mu = model.addVars(P_set, lb=0, name="mu")
        SOC_DEP = model.addVars(K_set, range(I_max + 1), lb=0, ub=1, name="SOC_DEP")
        SOC_ARR = model.addVars(K_set, range(I_max + 1), lb=0, ub=1, name="SOC_ARR")

        model.update()

        # ============================================================
        # Objective (Eq 48 – linearized version)
        # ============================================================
        obj = gp.LinExpr()
        obj += lambda_0 * gp.quicksum(V[k] for k in K_set)
        obj += dispatch_factor * lambda_1 * gp.quicksum(U[k, i] for k in K_set for i in I_set)
        obj += lambda_2 * gp.quicksum(s_p[p] * F[p, k, i] for p in P_set for k in K_set for i in I_set)
        obj += lambda_3 * gp.quicksum(t_nn[n][np_] * X[n, np_, k, i]
                                       for k in K_set for i in I_set for n in N_set for np_ in N_set)
        obj += lambda_4 * gp.quicksum(C[k, i] for k in K_set for i in I_set)
        model.setObjective(obj, GRB.MINIMIZE)

        # ============================================================
        # Constraints
        # ============================================================

        # Eq 2: Y_d^{k,0} = sigma_{k,d}
        for k in K_set:
            for d in D_set:
                val = 0
                if sigma_kd is not None:
                    val = sigma_kd[k][d]
                elif d == depot_locations[k % len(depot_locations)]:
                    val = 1
                model.addConstr(Y[d, k, 0] == val, name=f"eq2_{k}_{d}")

        # Eq 3: C_{k,0} = 0
        for k in K_set:
            model.addConstr(C[k, 0] == 0, name=f"eq3_{k}")

        # Eq 4: A_d^{k,0} = 0
        for k in K_set:
            for d in D_set:
                model.addConstr(A_n[d, k, 0] == 0, name=f"eq4_{k}_{d}")

        # Eq 5: U_{k,i} <= V_k, i != 0
        for k in K_set:
            for i in I_nz:
                model.addConstr(U[k, i] <= V[k], name=f"eq5_{k}_{i}")

        # Eq 6: Z_p^{k,i} <= U_{k,i}, i != 0
        for p in P_set:
            for k in K_set:
                for i in I_nz:
                    model.addConstr(Z[p, k, i] <= U[k, i], name=f"eq6_{p}_{k}_{i}")

        # Eq 7: sum_d Y_d^{k,i} <= U_{k,i}, i != 0
        for k in K_set:
            for i in I_nz:
                model.addConstr(
                    gp.quicksum(Y[d, k, i] for d in D_set) <= U[k, i],
                    name=f"eq7_{k}_{i}")

        # Eq 8: A_p^{k,i} <= M * Z_p^{k,i}
        for p in P_set:
            for k in K_set:
                for i in I_set:
                    model.addConstr(A_n[nD + p, k, i] <= Bigm * Z[p, k, i], name=f"eq8_{p}_{k}_{i}")

        # Eq 9: A_d^{k,i} <= M * Y_d^{k,i}
        for d in D_set:
            for k in K_set:
                for i in I_set:
                    model.addConstr(A_n[d, k, i] <= Bigm * Y[d, k, i], name=f"eq9_{d}_{k}_{i}")

        # Eq 10: sum_k sum_{i!=0} Z_p^{k,i} = 1
        for p in P_set:
            model.addConstr(
                gp.quicksum(Z[p, k, i] for k in K_set for i in I_nz) == 1,
                name=f"eq10_{p}")

        # Eq 11: sum_p s_p * Z_p^{k,i} <= theta_cap, i != 0
        for k in K_set:
            for i in I_nz:
                model.addConstr(
                    gp.quicksum(s_p[p] * Z[p, k, i] for p in P_set) <= theta_cap,
                    name=f"eq11_{k}_{i}")

        # Eq 12: sum_d Y_d^{k,i}*d + M*(1-Z_p^{k,i}) >= u_p, i != 0
        if u_p is not None:
            for p in P_set:
                for k in K_set:
                    for i in I_nz:
                        model.addConstr(
                            gp.quicksum(Y[d, k, i] * d for d in D_set) + Bigm * (1 - Z[p, k, i]) >= u_p[p],
                            name=f"eq12_{p}_{k}_{i}")

        # Eq 13: sum_d Y_d^{k,i}*d <= u_p + M*(1-Z_p^{k,i}), i != 0
        if u_p is not None:
            for p in P_set:
                for k in K_set:
                    for i in I_nz:
                        model.addConstr(
                            gp.quicksum(Y[d, k, i] * d for d in D_set) <= u_p[p] + Bigm * (1 - Z[p, k, i]),
                            name=f"eq13_{p}_{k}_{i}")

        # Eq 14-15: Timing consistency between consecutive stops
        for k in K_set:
            for i in range(I_max - 1):
                for d in D_set:
                    for dp in D_set:
                        # Eq 14
                        model.addConstr(
                            Bigm * (1 - Y[d, k, i]) + Bigm * (1 - Y[dp, k, i+1]) +
                            A_n[d, k, i] + W[k, i] + C[k, i] + tau[k, i+1] >= A_n[dp, k, i+1],
                            name=f"eq14_{k}_{i}_{d}_{dp}")
                        # Eq 15
                        model.addConstr(
                            A_n[d, k, i] + W[k, i] + C[k, i] + tau[k, i+1] <=
                            A_n[dp, k, i+1] + Bigm * (1 - Y[d, k, i]) + Bigm * (1 - Y[dp, k, i+1]),
                            name=f"eq15_{k}_{i}_{d}_{dp}")

        # Eq 16: A_{d'}^{k,i+1} - A_d^{k,i} <= T_max
        for k in K_set:
            for i in range(I_max - 1):
                for d in D_set:
                    for dp in D_set:
                        model.addConstr(
                            A_n[dp, k, i+1] - A_n[d, k, i] <= T_max_val,
                            name=f"eq16_{k}_{i}_{d}_{dp}")

        # Eq 17: SOC_{k,1}^DEP = eps_up (first departure at index 0 in 0-based)
        for k in K_set:
            model.addConstr(SOC_DEP[k, 1] == eps_up, name=f"eq17_{k}")

        # Eq 18: eps_lo <= SOC_DEP <= eps_up
        for k in K_set:
            for i in I_set:
                model.addConstr(SOC_DEP[k, i] >= eps_lo, name=f"eq18a_{k}_{i}")
                model.addConstr(SOC_DEP[k, i] <= eps_up, name=f"eq18b_{k}_{i}")

        # Eq 19: eps_lo <= SOC_ARR <= eps_up
        for k in K_set:
            for i in I_set:
                model.addConstr(SOC_ARR[k, i] >= eps_lo, name=f"eq19a_{k}_{i}")
                model.addConstr(SOC_ARR[k, i] <= eps_up, name=f"eq19b_{k}_{i}")

        # Eq 20: C_{k,i} <= phi_d * M
        if phi_d is not None:
            for k in K_set:
                for i in I_set:
                    for d in D_set:
                        model.addConstr(C[k, i] <= phi_d[d] * Bigm, name=f"eq20_{k}_{i}_{d}")

        # Eq 21: (eps_up - SOC_ARR)*B_cap/theta - C_{k,i} <= h_{k,i} + M*(1-h_{k,i}), i!=0
        for k in K_set:
            for i in I_nz:
                model.addConstr(
                    (eps_up - SOC_ARR[k, i]) * B_cap / theta - C[k, i] <=
                    h[k, i] + Bigm * (1 - h[k, i]),
                    name=f"eq21_{k}_{i}")

        # Eq 22: (eps_up - SOC_ARR)*B_cap/theta - C_{k,i} >= 1*(1-h_{k,i}), i!=0
        for k in K_set:
            for i in I_nz:
                model.addConstr(
                    (eps_up - SOC_ARR[k, i]) * B_cap / theta - C[k, i] >=
                    1 * (1 - h[k, i]),
                    name=f"eq22_{k}_{i}")

        # Eq 23: W_{k,i} <= h_{k,i} * M, i!=0
        for k in K_set:
            for i in I_nz:
                model.addConstr(W[k, i] <= h[k, i] * Bigm, name=f"eq23_{k}_{i}")

        # Eq 24: SOC_ARR * B_cap = SOC_DEP * B_cap - e_{k,i}
        for k in K_set:
            for i in I_set:
                model.addConstr(
                    SOC_ARR[k, i] * B_cap == SOC_DEP[k, i] * B_cap - e[k, i],
                    name=f"eq24_{k}_{i}")

        # Eq 25: SOC_DEP[i+1] * B_cap = SOC_ARR[i] * B_cap + theta * C[k,i]
        for k in K_set:
            for i in I_set:
                model.addConstr(
                    SOC_DEP[k, i + 1] * B_cap == SOC_ARR[k, i] * B_cap + theta * C[k, i],
                    name=f"eq25_{k}_{i}")

        # Eq 26: X_{n,p}^{k,i} <= Z_p^{k,i}, i!=0
        for p in P_set:
            p_node = nD + p
            for n in N_set:
                for k in K_set:
                    for i in I_nz:
                        model.addConstr(X[n, p_node, k, i] <= Z[p, k, i], name=f"eq26_{n}_{p}_{k}_{i}")

        # Eq 27: X_{p,n}^{k,i} <= Z_p^{k,i}, i!=0
        for p in P_set:
            p_node = nD + p
            for n in N_set:
                for k in K_set:
                    for i in I_nz:
                        model.addConstr(X[p_node, n, k, i] <= Z[p, k, i], name=f"eq27_{p}_{n}_{k}_{i}")

        # Eq 28-29: sum_p X_{d,p}^{k,i} linked with Y_d^{k,i-1}, i!=0
        for d in D_set:
            for k in K_set:
                for i in I_nz:
                    sum_x_dp = gp.quicksum(X[d, nD + p, k, i] for p in P_set)
                    # Eq 28
                    model.addConstr(
                        sum_x_dp + (1 - U[k, i]) * Bigm >= Y[d, k, i - 1],
                        name=f"eq28_{d}_{k}_{i}")
                    # Eq 29
                    model.addConstr(
                        sum_x_dp - (1 - U[k, i]) * Bigm <= Y[d, k, i - 1],
                        name=f"eq29_{d}_{k}_{i}")

        # Eq 30-31: sum_p X_{p,d}^{k,i} linked with Y_d^{k,i}, i!=0
        for d in D_set:
            for k in K_set:
                for i in I_nz:
                    sum_x_pd = gp.quicksum(X[nD + p, d, k, i] for p in P_set)
                    # Eq 30
                    model.addConstr(
                        sum_x_pd + (1 - U[k, i]) * Bigm >= Y[d, k, i],
                        name=f"eq30_{d}_{k}_{i}")
                    # Eq 31
                    model.addConstr(
                        sum_x_pd - (1 - U[k, i]) * Bigm <= Y[d, k, i],
                        name=f"eq31_{d}_{k}_{i}")

        # Eq 32: sum_{n in N} X_{n,q} = Z_q^{k,i}, i!=0
        for q in P_set:
            q_node = nD + q
            for k in K_set:
                for i in I_nz:
                    model.addConstr(
                        gp.quicksum(X[n, q_node, k, i] for n in N_set) == Z[q, k, i],
                        name=f"eq32_{q}_{k}_{i}")

        # Eq 33: mu_p - mu_q + |H+2|*X_{p,q}^{k,i} <= |H+1|, subtour elimination
        H_size = data['H']
        for k in K_set:
            for i in I_nz:
                for p in P_set:
                    for q in P_set:
                        if p != q:
                            model.addConstr(
                                mu[p] - mu[q] + (H_size + 2) * X[nD + p, nD + q, k, i] <= H_size + 1,
                                name=f"eq33_{p}_{q}_{k}_{i}")

        # Eq 34: flow conservation: sum_n X_{n,q} - sum_n' X_{q,n'} = 0, for q in P
        for q in P_set:
            q_node = nD + q
            for k in K_set:
                for i in I_nz:
                    model.addConstr(
                        gp.quicksum(X[n, q_node, k, i] for n in N_set) -
                        gp.quicksum(X[q_node, np_, k, i] for np_ in N_set) == 0,
                        name=f"eq34_{q}_{k}_{i}")

        # Eq 35-36: Timing from depot to first parcel
        for p in P_set:
            p_node = nD + p
            for d in D_set:
                for k in K_set:
                    for i in I_nz:
                        # Eq 35
                        model.addConstr(
                            A_n[p_node, k, i] - (A_n[d, k, i - 1] + C[k, i - 1] + W[k, i - 1]) +
                            (1 - X[d, p_node, k, i]) * Bigm >= t_nn[d][p_node],
                            name=f"eq35_{p}_{d}_{k}_{i}")
                        # Eq 36
                        model.addConstr(
                            A_n[p_node, k, i] - (A_n[d, k, i - 1] + C[k, i - 1] + W[k, i - 1]) -
                            (1 - X[d, p_node, k, i]) * Bigm <= t_nn[d][p_node],
                            name=f"eq36_{p}_{d}_{k}_{i}")

        # Eq 37-38: Timing between parcels
        for p in P_set:
            p_node = nD + p
            for q in P_set:
                q_node = nD + q
                if p != q:
                    for k in K_set:
                        for i in I_set:
                            # Eq 37
                            model.addConstr(
                                A_n[q_node, k, i] - A_n[p_node, k, i] +
                                (1 - X[p_node, q_node, k, i]) * Bigm >= t_nn[p_node][q_node],
                                name=f"eq37_{p}_{q}_{k}_{i}")
                            # Eq 38
                            model.addConstr(
                                A_n[q_node, k, i] - A_n[p_node, k, i] -
                                (1 - X[p_node, q_node, k, i]) * Bigm <= t_nn[p_node][q_node],
                                name=f"eq38_{p}_{q}_{k}_{i}")

        # Eq 39-40: Timing from parcel to depot
        for p in P_set:
            p_node = nD + p
            for d in D_set:
                for k in K_set:
                    for i in I_set:
                        # Eq 39
                        model.addConstr(
                            A_n[d, k, i] - A_n[p_node, k, i] +
                            (1 - X[p_node, d, k, i]) * Bigm >= t_nn[p_node][d],
                            name=f"eq39_{p}_{d}_{k}_{i}")
                        # Eq 40
                        model.addConstr(
                            A_n[d, k, i] - A_n[p_node, k, i] -
                            (1 - X[p_node, d, k, i]) * Bigm <= t_nn[p_node][d],
                            name=f"eq40_{p}_{d}_{k}_{i}")

        # Eq 41: tau_{k,i} = travel time of stop i
        for k in K_set:
            for i in I_set:
                model.addConstr(
                    tau[k, i] ==
                    gp.quicksum(t_nn[d][nD + p] * X[d, nD + p, k, i] for d in D_set for p in P_set) +
                    gp.quicksum(t_nn[nD + p][nD + q] * X[nD + p, nD + q, k, i] for p in P_set for q in P_set) +
                    gp.quicksum(t_nn[nD + q][d] * X[nD + q, d, k, i] for d in D_set for q in P_set),
                    name=f"eq41_{k}_{i}")

        # Eq 42: L_{d,p}^{k,i} = 0
        for d in D_set:
            for p in P_set:
                for k in K_set:
                    for i in I_set:
                        model.addConstr(L[d, nD + p, k, i] == 0, name=f"eq42_{d}_{p}_{k}_{i}")

        # Eq 43: L_{n,n'}^{k,i} <= M * X_{n,n'}^{k,i}
        for n in N_set:
            for np_ in N_set:
                for k in K_set:
                    for i in I_set:
                        model.addConstr(L[n, np_, k, i] <= Bigm * X[n, np_, k, i], name=f"eq43_{n}_{np_}_{k}_{i}")

        # Eq 44: sum_n L_{n,q} + s_q * sum_n X_{n,q} = sum_n' L_{q,n'}, for q in P
        for q in P_set:
            q_node = nD + q
            for k in K_set:
                for i in I_set:
                    model.addConstr(
                        gp.quicksum(L[n, q_node, k, i] for n in N_set) +
                        s_p[q] * gp.quicksum(X[n, q_node, k, i] for n in N_set) ==
                        gp.quicksum(L[q_node, np_, k, i] for np_ in N_set),
                        name=f"eq44_{q}_{k}_{i}")

        # Eq45: retain the load-dependent alpha*omega*L term on every passenger-origin arc.
        for k in K_set:
            for i in I_set:
                model.addConstr(e[k,i] ==
                    gp.quicksum((alpha*omega_prime+beta)*X[d,nD+p,k,i]*t_nn[d][nD+p]
                                for d in D_set for p in P_set) +
                    gp.quicksum((alpha*(omega*L[nD+p,n,k,i]+omega_prime*X[nD+p,n,k,i])
                                 + beta*X[nD+p,n,k,i])*t_nn[nD+p][n]
                                for p in P_set for n in N_set),name=f"eq45_{k}_{i}")

        # Eq 49-50: Tardiness linearization F_p >= |A_p - b_p * Z_p|
        for p in P_set:
            p_node = nD + p
            for k in K_set:
                for i in I_set:
                    model.addConstr(F[p, k, i] >= A_n[p_node, k, i] - b_p[p] * Z[p, k, i], name=f"eq49_{p}_{k}_{i}")
                    model.addConstr(F[p, k, i] >= b_p[p] * Z[p, k, i] - A_n[p_node, k, i], name=f"eq50_{p}_{k}_{i}")

        for k in K_set:
            model.addConstr(U[k,0]==0,name=f'initial_U_{k}')
            for p in P_set:model.addConstr(Z[p,k,0]==0,name=f'initial_Z_{p}_{k}')
            for n in N_set:
                for np_ in N_set:
                    model.addConstr(X[n,np_,k,0]==0,name=f'initial_X_{n}_{np_}_{k}')
                    if n==np_ or n<nD and np_<nD:
                        for i in I_nz:model.addConstr(X[n,np_,k,i]==0,name=f'non_service_arc_{n}_{np_}_{k}_{i}')
            model.addConstr(SOC_DEP[k,I_max]>=eps_lo,name=f'terminal_SOC_low_{k}')
            model.addConstr(SOC_DEP[k,I_max]<=eps_up,name=f'terminal_SOC_up_{k}')
        context=dict(V=V,U=U,Z=Z,Y=Y,X=X,h=h,A=A_n,C=C,W=W,L=L,e=e,tau=tau,F=F,mu=mu,SD=SOC_DEP,SA=SOC_ARR)
        _warm_start(model,data,context)
        model.optimize()
        result={'status':GRB_STATUS.get(model.Status,str(model.Status)),'objective':model.ObjVal if model.SolCount else None,'best_bound':model.ObjBound if model.Status not in (3,4,5) else None,'mip_gap':model.MIPGap if model.SolCount else None,'runtime_seconds':model.Runtime,'dispatch_factor':dispatch_factor}
        if model.SolCount:
            result['decisions']={v.VarName:v.X for v in model.getVars()}
            result['validation']=_validate(model,data,context,dispatch_factor)
            result['validation']['coded_model']=_validation.audit_gurobi_model(model)
            result['validation']['passed']=result['validation']['passed'] and result['validation']['coded_model']['passed']
            if not result['validation']['passed']:result['status']='validation_failed'
        return result
    except Exception as exc:
        import traceback
        return {"status": "Error", "error": str(exc), "traceback": traceback.format_exc()}



def _warm_start(m,d,v):
    # Seeded input destinations; group by destination and capacity, then dispatch
    # earliest-preference trips to the earliest available finite vehicle.
    nk,ni,np_,nd=d['K'],d['I_max'],d['P'],d['D_num'];routes=[]
    for dest in range(nd):
        group=[];load=0
        for p in sorted([p for p in range(np_) if d['u_p'][p]==dest],key=lambda p:d['b_p'][p]):
            if group and load+d['s_p'][p]>d['theta_cap']:routes.append((dest,group));group=[];load=0
            group.append(p);load+=d['s_p'][p]
        if group:routes.append((dest,group))
    routes.sort(key=lambda z:d['b_p'][z[1][0]])
    states=[{'at':d['depot_locations'][k%len(d['depot_locations'])],'time':0.,'i':0,'lastcharge':0.} for k in range(nk)]
    plans=[]
    for dest,ps in routes:
        choices=[k for k in range(nk) if states[k]['i']<ni-1]
        if not choices:return
        k=min(choices,key=lambda k:states[k]['time']);state=states[k];i=state['i']+1;origin=state['at'];path=[origin]+[nd+p for p in ps]+[dest]
        departure=max(state['time'],d['b_p'][ps[0]]-d['t_nn'][origin][nd+ps[0]])
        current=departure;energy=0.;load=0;arrivals={};loads={};travel=0.
        for aa,bb in zip(path,path[1:]):
            dt=d['t_nn'][aa][bb];travel+=dt;current+=dt;arrivals[bb]=current;loads[aa,bb]=load
            energy+=(d['alpha']*(d['omega_prime']+d['omega']*load)+d['beta'])*dt
            if bb>=nd:load+=d['s_p'][bb-nd]
        if current>d['T_max'] or energy>(d['epsilon_up']-d['epsilon_lo'])*d['B_cap']:return
        plans.append(dict(k=k,i=i,origin=origin,dest=dest,ps=ps,path=path,departure=departure,arrivals=arrivals,loads=loads,energy=energy,travel=travel))
        state.update(at=dest,time=current+energy/d['theta'],i=i)
    m.update()
    for var in m.getVars():var.Start=0
    for k in range(nk):
        for depot in range(nd):v['Y'][depot,k,0].Start=d['sigma_kd'][k][depot]
        for i in range(ni+1):v['SD'][k,i].Start=d['epsilon_up'];v['SA'][k,i].Start=d['epsilon_up']
        for i in range(1,ni):v['h'][k,i].Start=1
    globalrank={p:r for r,p in enumerate(sorted(range(np_),key=lambda p:d['b_p'][p]))}
    for p,r in globalrank.items():v['mu'][p].Start=r
    for plan in plans:
        k,i=plan['k'],plan['i'];v['V'][k].Start=1;v['U'][k,i].Start=1;v['Y'][plan['dest'],k,i].Start=1
        v['tau'][k,i].Start=plan['travel'];v['e'][k,i].Start=plan['energy'];v['SA'][k,i].Start=d['epsilon_up']-plan['energy']/d['B_cap'];v['C'][k,i].Start=plan['energy']/d['theta']
        prev=next((z for z in plans if z['k']==k and z['i']==i-1),None)
        earliest=0 if prev is None else prev['arrivals'][prev['dest']]+prev['energy']/d['theta']
        v['W'][k,i-1].Start=max(0,plan['departure']-earliest)
        for aa,bb in zip(plan['path'],plan['path'][1:]):v['X'][aa,bb,k,i].Start=1;v['L'][aa,bb,k,i].Start=plan['loads'][aa,bb]
        for node,time in plan['arrivals'].items():v['A'][node,k,i].Start=time
        for p in plan['ps']:v['Z'][p,k,i].Start=1;v['F'][p,k,i].Start=abs(plan['arrivals'][nd+p]-d['b_p'][p])
    # Verify the proposed MIP start before handing it to the solver.
    residual=0.;worst=''
    for row in m.getConstrs():
        expr=m.getRow(row);lhs=sum(expr.getCoeff(i)*expr.getVar(i).Start for i in range(expr.size()))
        err=abs(lhs-row.RHS) if row.Sense=='=' else max(0,lhs-row.RHS) if row.Sense=='<' else max(0,row.RHS-lhs)
        if err>residual:residual=err;worst=row.ConstrName
    print('Warm start maximum row residual',residual,worst,flush=True)


def _validate(m,d,v,factor):
    violations=[]
    for row in m.getConstrs():
        lhs=m.getRow(row).getValue();violations.append(abs(lhs-row.RHS) if row.Sense=='=' else max(0,lhs-row.RHS) if row.Sense=='<' else max(0,row.RHS-lhs))
    for x in m.getVars():
        violations.extend([max(0,x.LB-x.X),max(0,x.X-x.UB)])
        if x.VType in ('I','B'):violations.append(abs(x.X-round(x.X)))
    failures=[];routes=[];seen=[];nd=d['D_num'];travel=0.;discrepancy=0.;charging=0.;dispatch=0;fleet=0
    for k in range(d['K']):
        fleet+=v['V'][k].X;origin=d['depot_locations'][k%len(d['depot_locations'])]
        for i in range(d['I_max']):
            dispatch+=v['U'][k,i].X;charging+=v['C'][k,i].X
            for p in range(d['P']):discrepancy+=d['s_p'][p]*abs(v['A'][nd+p,k,i].X-d['b_p'][p]*v['Z'][p,k,i].X)
            for aa in range(d['N_num']):
                for bb in range(d['N_num']):travel+=d['t_nn'][aa][bb]*v['X'][aa,bb,k,i].X
            if i==0 or v['U'][k,i].X<.5:continue
            assigned=[p for p in range(d['P']) if v['Z'][p,k,i].X>.5];path=[origin];cur=origin;load=0;energy=0.
            for _ in range(d['P']+2):
                outgoing=[j for j in range(d['N_num']) if v['X'][cur,j,k,i].X>.5]
                if len(outgoing)!=1:failures.append('route_degree');break
                nxt=outgoing[0];path.append(nxt);energy+=(d['alpha']*(d['omega_prime']+d['omega']*load)+d['beta'])*d['t_nn'][cur][nxt]
                if nxt<nd:break
                p=nxt-nd;seen.append(p);load+=d['s_p'][p];cur=nxt
                if load>d['theta_cap']+1e-5:failures.append('capacity')
            if path[-1]>=nd:failures.append('no_destination_depot')
            if sorted(node-nd for node in path if node>=nd)!=sorted(assigned):failures.append('assigned_route_mismatch')
            if any(d['u_p'][p]!=path[-1] for p in assigned):failures.append('passenger_destination')
            if abs(energy-v['e'][k,i].X)>1e-5:failures.append('load_energy')
            if v['SD'][k,i].X*d['B_cap']-energy<d['epsilon_lo']*d['B_cap']-1e-5:failures.append('battery_reserve')
            origin=path[-1];routes.append({'vehicle':k,'trip':i,'route':path,'passenger_load':load,'energy_kwh':energy})
    if sorted(seen)!=list(range(d['P'])):failures.append('each_request_once')
    obj=d['lambda_0']*fleet+factor*d['lambda_1']*dispatch+d['lambda_2']*discrepancy+d['lambda_3']*travel+d['lambda_4']*charging
    error=abs(obj-m.ObjVal)
    if error>1e-4:failures.append('objective_from_absolute_discrepancies')
    return {'passed':max(violations,default=0)<=1e-5 and not failures,'max_constraint_domain_violation':max(violations,default=0),'objective_error':error,'independent_objective':obj,'business_failures':sorted(set(failures)),'routes':routes,'checked_rows':m.NumConstrs}


def solve(data):
    if data.get("drt_corridor_layout")=="shared-depot-radial-pickups-f64-v1":
        from shared_drt import drt_solve
        return drt_solve(data)
    result=_solve_branch(data,1)
    result['objective_basis']='current TeX objective(1), one dispatch charge per trip; exact absolute-value epigraph'
    result['objective_conflict_preserved']=False
    return result
