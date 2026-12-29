"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0055-CARTA-DAY6-SAME-CLOCK') != 'P0055-CARTA-DAY6-SAME-CLOCK':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0055(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction
EPS = 1e-07

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

import time as time_module
from types import SimpleNamespace
from typing import Dict,Optional
class Affine:
    def __init__(self,terms=None,constant=0.):
        self.terms=terms or {};self.constant=constant
    @staticmethod
    def wrap(x):return x if isinstance(x,Affine) else Affine(constant=x)
    def plus(self,x,sign):
        x=self.wrap(x);a=self.terms.copy()
        for i,v in x.terms.items():
            a[i]=a.get(i,0)+sign*v
            if a[i]==0:del a[i]
        return Affine(a,self.constant+sign*x.constant)
    def __add__(self,x):return self.plus(x,1)
    __radd__=__add__
    def __sub__(self,x):return self.plus(x,-1)
    def __rsub__(self,x):return self.wrap(x).plus(self,-1)
    def __neg__(self):return self*(-1)
    def __mul__(self,c):return Affine({i:v*c for i,v in self.terms.items() if v*c},c*self.constant)
    __rmul__=__mul__
    def __le__(self,x):return self-x,"<="
    def __ge__(self,x):return self-x,">="
    def __eq__(self,x):return self-x,"="
    def value(self,w):return self.constant+math.fsum(v*w[i] for i,v in self.terms.items())
class NativeModel:
    def __init__(self,*unused):self.vars=[];self.rows=[];self.Params=SimpleNamespace();self.obj=None
    def addVar(self,lb=0,ub=None,vtype="C",name=None):
        i=len(self.vars);self.vars.append((name,vtype,lb,(1 if vtype=="B" and ub is None else ub)))
        return Affine({i:1})
    def addConstr(self,row,name):self.rows.append((name,*row))
    def setObjective(self,linear,direction):self.obj=linear;assert direction==1
    def update(self):pass

gp=SimpleNamespace(Model=NativeModel,quicksum=lambda a:sum(a,Affine()))
GRB=SimpleNamespace(BINARY="B",MINIMIZE=1)
def solve(data: Dict, warm_start_path: Optional[str] = None) -> Dict:
    """
    Solve the DAR-RSTOU problem using Gurobi MIP.
    Strictly following the mathematical model from the paper.
    
    Objective (1): Minimize TOU charging cost + distance cost + excess ride time penalty
    Full fixed-model objective and all listed constraints.
    """
    start_time = time_module.time()
    tou=data["charging_cost_TOU"]; periods=data["sets"]["T"]
    gamma_upper={}
    for m in periods:
        end=float(tou["varpi"][str(int(m)+1)])
        val=float(tou["sigma"][str(m)])*end+float(tou["epsilon"][str(m)])
        if str(m) in tou.get("Gamma_upper",{}):
            gamma_upper[m]=float(tou["Gamma_upper"][str(m)])
        else:
            nxt=int(m)+1
            if nxt in periods:
                right=float(tou["sigma"][str(nxt)])*end+float(tou["epsilon"][str(nxt)])
                if not math.isclose(val,right,rel_tol=1e-9,abs_tol=1e-9):
                    raise KeyError(f"Gamma_upper[{m}] missing: cumulative-cost pieces disagree at {end}: {val} versus {right}; cannot define (46)-(47)")
            gamma_upper[m]=val
    if data["sets"]["Cprime"] and not periods:
        raise KeyError("Charging nodes require TOU data")
    if len(data["sets"]["Cprime"])>1 and "rho_l" not in data["mapping"]:
        raise KeyError("rho_l physical charging-copy partition missing for (52)")
    
    sets = data["sets"]
    mapping = data["mapping"]
    vehicle_data = data["vehicle_data"]
    obj_params = data["objective_parameters"]
    nodes_dict = data["nodes"]
    meta = data["meta"]
    horizon = meta["horizon"]
    ride_params = data["ride_time_parameters"]
    
    K = sets["K"]  # Vehicles
    P = sets["P"]   # Pickup nodes
    D = sets["D"]   # Delivery nodes
    n = len(P)  # Number of requests
    
    pairing = mapping["pairing"]
    pair = {}
    for k, v in pairing.items():
        pair[int(k)] = int(v)
    
    if set(pair) != set(P) or set(pair.values()) != set(D):
        raise KeyError("Complete pickup-delivery pairing is required")
    
    V = sets["V"]
    S = sets["S"]  # Start depots τ_k
    E = sets["E"]  # End depots τ_k'
    Cprime = sets["Cprime"]  # Charging stations C'
    N = sets["N"]  # Customer nodes N = P ∪ D
    
    tau_start = vehicle_data["tau"]  # τ_k
    tau_end = vehicle_data["tau_prime"]      # τ_k'
    Q = vehicle_data["Q"]               # Q
    Q0 = vehicle_data["Q_0"]  # Q_0
    Pi = vehicle_data["Pi"]                   # Π
    gamma = vehicle_data["gamma"]       # γ
    L_cap = vehicle_data["L"]                     # L
    speed = vehicle_data["speed_km_per_min"]
    energy_rate = vehicle_data["energy_consumption_kWh_per_km"]
    if speed <= 0:
        raise ValueError("Positive speed required")
    if len(set(Q0.values())) != 1:
        raise ValueError("Fixed model specifies one common Q_0")
    
    phi = obj_params["phi"]            # φ
    varphi = obj_params["varphi"]  # φ (varphi)
    
    horizon_start = horizon["start_time"]
    horizon_end = horizon["end_time"]
    
    max_ride_factor = ride_params["varrho_factor"]
    
    M = data["bigM"]
    if not math.isfinite(M) or M <= 0:
        raise ValueError("Positive finite M required for (2)-(5)")
    
    def get_node(i):
        return nodes_dict[str(i)]
    
    coords = {}
    for i in V:
        nd = get_node(i)
        coords[i] = (float(nd["x"]), float(nd["y"]))
    
    xi = {}
    for i in V:
        nd = get_node(i)
        xi[i] = float(nd["xi_i"])
    
    a, b = {}, {}
    for i in V:
        nd = get_node(i)
        a[i] = float(nd["a_i"])
        b[i] = float(nd["b_i"])
    
    l = {}
    for i in V:
        nd = get_node(i)
        l[i] = float(nd["l_i"])
    
    dist = {}
    for i in V:
        dist[i] = {}
        for j in V:
            if i == j:
                dist[i][j] = 0.0
            else:
                dx = coords[i][0] - coords[j][0]
                dy = coords[i][1] - coords[j][1]
                dist[i][j] = math.sqrt(dx*dx + dy*dy)
    
    t = {}
    for i in V:
        t[i] = {}
        for j in V:
            t[i][j] = dist[i][j] / speed if speed > 0 else 0.0
    
    beta = {}
    for i in V:
        beta[i] = {}
        for j in V:
            beta[i][j] = dist[i][j] * energy_rate
    
    rho = {}
    for p in P:
        if p in pair:
            d_node = pair[p]
            direct_ride = t[p][d_node] + xi[p] + xi[d_node]
            rho[p] = data['ride_time_parameters'].get('rho_i',{}).get(str(p), max_ride_factor * direct_ride)
    
    model = gp.Model("DAR_RSTOU")
    model.Params.OutputFlag = 1
    model.Params.TimeLimit = 3600
    model.Params.MIPGap = 0.0
    model.Params.Threads = 2
    
    x = {}
    for k in K:
        for i in V:
            for j in V:
                if i != j:
                    x[i, j, k] = model.addVar(vtype=GRB.BINARY, name=f"x_{i}_{j}_{k}")
    
    T = {}
    for k in K:
        for i in V:
            T[i, k] = model.addVar(lb=0, name=f"T_{i}_{k}")
    
    Load = {}
    for k in K:
        for i in V:
            Load[i, k] = model.addVar(lb=0, ub=L_cap, name=f"L_{i}_{k}")
    
    B = {}
    for k in K:
        for i in V:
            B[i, k] = model.addVar(lb=0, name=f"B_{i}_{k}")
    
    R = {}
    for p in P:
        R[p] = model.addVar(lb=0, name=f"R_{p}")
    
    tou_data = data["charging_cost_TOU"]
    T_periods = sets["T"]
    sigma_m = tou_data["sigma"]
    epsilon_m = tou_data["epsilon"]
    varpi_m = tou_data["varpi"]
    
    S_charge = {}
    F_charge = {}
    for i_c in Cprime:
        for k in K:
            S_charge[i_c, k] = model.addVar(lb=0, name=f"S_{i_c}_{k}")
            F_charge[i_c, k] = model.addVar(lb=0, name=f"F_{i_c}_{k}")
    
    S_ikm = {}
    F_ikm = {}
    for i_c in Cprime:
        for k in K:
            for m in T_periods:
                S_ikm[i_c, k, m] = model.addVar(vtype=GRB.BINARY, name=f"Sm_{i_c}_{k}_{m}")
                F_ikm[i_c, k, m] = model.addVar(vtype=GRB.BINARY, name=f"Fm_{i_c}_{k}_{m}")
    
    M_aux = {}
    N_aux = {}
    for i_c in Cprime:
        for k in K:
            for m in T_periods:
                M_aux[i_c, k, m] = model.addVar(lb=0, ub=gamma_upper[m], name=f"Maux_{i_c}_{k}_{m}")
                N_aux[i_c, k, m] = model.addVar(lb=0, ub=gamma_upper[m], name=f"Naux_{i_c}_{k}_{m}")
    
    model.update()
    
    total_dist = gp.quicksum(
        dist[i][j] * x[i, j, k]
        for k in K for i in V for j in V if i != j and (i, j, k) in x
    )
    total_excess = gp.quicksum(R[p] for p in P)
    
    tou_cost = gp.quicksum(
        N_aux[i_c, k, m] - M_aux[i_c, k, m]
        for i_c in Cprime for k in K for m in T_periods
    ) if T_periods and Cprime else 0
    
    model.setObjective(tou_cost + phi * total_dist + varphi * total_excess, GRB.MINIMIZE)
    
    
    
    for k in K:
        for j in N + Cprime:
            in_flow = gp.quicksum(x[i, j, k] for i in V if i != j and (i, j, k) in x)
            out_flow = gp.quicksum(x[j, i, k] for i in V if i != j and (j, i, k) in x)
            model.addConstr(in_flow == out_flow, name=f"flow_conservation_{j}_{k}")
    
    for j in P:
        model.addConstr(
            gp.quicksum(x[i, j, k] for k in K for i in set(N+Cprime+S) if i != j and (i, j, k) in x) == 1,
            name=f"visit_pickup_{j}"
        )
    
    for j in D:
        model.addConstr(
            gp.quicksum(x[i, j, k] for k in K for i in N if i != j and (i, j, k) in x) == 1,
            name=f"visit_delivery_{j}"
        )
    
    for k in K:
        s = tau_start[str(k)]
        model.addConstr(
            gp.quicksum(x[s, j, k] for j in set(P+Cprime+[tau_end[str(k)]]) if j != s and (s, j, k) in x) <= 1,
            name=f"depot_start_{k}"
        )
    
    for k in K:
        e = tau_end[str(k)]
        model.addConstr(
            gp.quicksum(x[i, e, k] for i in set(D+Cprime+[tau_start[str(k)]]) if i != e and (i, e, k) in x) <= 1,
            name=f"depot_end_{k}"
        )
    
    for k in K:
        s = tau_start[str(k)]
        e = tau_end[str(k)]
        model.addConstr(
            gp.quicksum(x[i, e, k] for i in set(D+Cprime+[tau_start[str(k)]]) if i != e and (i, e, k) in x) ==
            gp.quicksum(x[s, j, k] for j in set(P+Cprime+[tau_end[str(k)]]) if j != s and (s, j, k) in x),
            name=f"depot_balance_{k}"
        )
    
    for p in P:
        if p not in pair:
            continue
        d_node = pair[p]
        for k in K:
            model.addConstr(
                gp.quicksum(x[p, j, k] for j in N if j != p) ==
                gp.quicksum(x[j, d_node, k] for j in N if j != p and j != d_node),
                name=f"same_vehicle_{p}_{k}"
            )
    
    
    for p in P:
        if p not in pair:
            continue
        d_node = pair[p]
        for k in K:
            served_by_k = gp.quicksum(x[i, p, k] for i in V if i != p and (i, p, k) in x)
            model.addConstr(
                T[p, k] + xi[p] + t[p][d_node] <= T[d_node, k],
                name=f"precedence_{p}_{k}"
            )
    
    for k in K:
        for i in V:
            model.addConstr(T[i, k] >= a[i], name=f"tw_lb_{i}_{k}")
            model.addConstr(T[i, k] <= b[i], name=f"tw_ub_{i}_{k}")
    
    for p in P:
        if p not in pair or p not in rho:
            continue
        d_node = pair[p]
        for k in K:
            served_by_k = gp.quicksum(x[i, p, k] for i in V if i != p and (i, p, k) in x)
            model.addConstr(
                T[d_node, k] + xi[d_node] - T[p, k] - xi[p] <= rho[p],
                name=f"max_ride_time_{p}_{k}"
            )
    
    for p in P:
        if p not in pair:
            continue
        d_node = pair[p]
        for k in K:
            served_by_k = gp.quicksum(x[i, p, k] for i in V if i != p and (i, p, k) in x)
            actual_ride = T[d_node, k] - T[p, k] - xi[p]
            direct_ride = t[p][d_node]
            model.addConstr(
                actual_ride - direct_ride <= R[p],
                name=f"excess_ride_{p}_{k}"
            )
    
    for k in K:
        for i in V:
            for j in V:
                if i != j and (i, j, k) in x:
                    model.addConstr(
                        T[i, k] + xi[i] + t[i][j] - M * (1 - x[i, j, k]) <= T[j, k],
                        name=f"time_prop_{i}_{j}_{k}"
                    )
    
    
    V_minus_E = [i for i in V if i not in E]
    V_minus_S = [j for j in V if j not in S]
    for k in K:
        for i in V_minus_E:
            for j in V_minus_S:
                if i != j and (i, j, k) in x:
                    model.addConstr(
                        Load[i, k] + l[i] - M * (1 - x[i, j, k]) <= Load[j, k],
                        name=f"load_lb_{i}_{j}_{k}"
                    )
                    model.addConstr(
                        Load[i, k] + l[i] + M * (1 - x[i, j, k]) >= Load[j, k],
                        name=f"load_ub_{i}_{j}_{k}"
                    )
    
    for k in K:
        for s in S:
            model.addConstr(Load[s, k] == 0, name=f"load_depot_s_{s}_{k}")
        for e in E:
            model.addConstr(Load[e, k] == 0, name=f"load_depot_e_{e}_{k}")
        for c in Cprime:
            model.addConstr(Load[c, k] == 0, name=f"load_cs_{c}_{k}")
    
    
    V_minus_Cprime = [i for i in V if i not in Cprime]
    for k in K:
        for i in V_minus_Cprime:
            for j in V_minus_S:
                if i != j and (i, j, k) in x:
                    model.addConstr(
                        B[j, k] >= B[i, k] - beta[i][j] - M * (1 - x[i, j, k]),
                        name=f"batt_lb_{i}_{j}_{k}"
                    )
                    model.addConstr(
                        B[j, k] <= B[i, k] - beta[i][j] + M * (1 - x[i, j, k]),
                        name=f"batt_ub_{i}_{j}_{k}"
                    )
    
    for k in K:
        e = tau_end[str(k)]
        model.addConstr(B[e, k] >= Pi, name=f"min_batt_end_{k}")
    
    for k in K:
        s = tau_start[str(k)]
        init_b = Q0[str(k)]
        model.addConstr(B[s, k] == init_b, name=f"init_batt_{k}")
    
    if T_periods and Cprime:
        for i_c in Cprime:
            for k in K:
                for m in T_periods:
                    m_str = str(m)
                    sig = float(sigma_m[m_str])
                    eps = float(epsilon_m[m_str])
                    
                    model.addConstr(M_aux[i_c, k, m] >= sig * S_charge[i_c, k] + eps - M * (1 - S_ikm[i_c, k, m]),
                                    name=f"eq2a_{i_c}_{k}_{m}")
                    model.addConstr(M_aux[i_c, k, m] <= sig * S_charge[i_c, k] + eps + M * (1 - S_ikm[i_c, k, m]),
                                    name=f"eq2b_{i_c}_{k}_{m}")
                    
                    model.addConstr(M_aux[i_c, k, m] <= M * S_ikm[i_c, k, m],
                                    name=f"eq3_{i_c}_{k}_{m}")
                    
                    model.addConstr(N_aux[i_c, k, m] >= sig * F_charge[i_c, k] + eps - M * (1 - F_ikm[i_c, k, m]),
                                    name=f"eq4a_{i_c}_{k}_{m}")
                    model.addConstr(N_aux[i_c, k, m] <= sig * F_charge[i_c, k] + eps + M * (1 - F_ikm[i_c, k, m]),
                                    name=f"eq4b_{i_c}_{k}_{m}")
                    
                    model.addConstr(N_aux[i_c, k, m] <= M * F_ikm[i_c, k, m],
                                    name=f"eq5_{i_c}_{k}_{m}")
                
                model.addConstr(
                    gp.quicksum(N_aux[i_c, k, m] - M_aux[i_c, k, m] for m in T_periods) >= 0,
                    name=f"eq6_{i_c}_{k}")
                
                model.addConstr(
                    gp.quicksum(S_ikm[i_c, k, m] for m in T_periods) ==
                    gp.quicksum(x[j, i_c, k] for j in set(S+N+Cprime) if j != i_c and (j, i_c, k) in x),
                    name=f"eq21_{i_c}_{k}")
                
                for m in T_periods:
                    m_str = str(m)
                    m_next = str(int(m) + 1) if isinstance(m, (int, str)) else str(m + 1)
                    wp_m = float(varpi_m[m_str])
                    wp_m1 = float(varpi_m[m_next])
                    model.addConstr(S_charge[i_c, k] >= wp_m - M * (1 - S_ikm[i_c, k, m]),
                                    name=f"eq22a_{i_c}_{k}_{m}")
                    model.addConstr(S_charge[i_c, k] <= wp_m1 + M * (1 - S_ikm[i_c, k, m]),
                                    name=f"eq22b_{i_c}_{k}_{m}")
                
                model.addConstr(
                    gp.quicksum(F_ikm[i_c, k, m] for m in T_periods) ==
                    gp.quicksum(x[j, i_c, k] for j in set(S+N+Cprime) if j != i_c and (j, i_c, k) in x),
                    name=f"eq23_{i_c}_{k}")
                
                for m in T_periods:
                    m_str = str(m)
                    m_next = str(int(m) + 1) if isinstance(m, (int, str)) else str(m + 1)
                    wp_m = float(varpi_m[m_str])
                    wp_m1 = float(varpi_m[m_next])
                    model.addConstr(F_charge[i_c, k] >= wp_m - M * (1 - F_ikm[i_c, k, m]),
                                    name=f"eq24a_{i_c}_{k}_{m}")
                    model.addConstr(F_charge[i_c, k] <= wp_m1 + M * (1 - F_ikm[i_c, k, m]),
                                    name=f"eq24b_{i_c}_{k}_{m}")
                
                model.addConstr(S_charge[i_c, k] >= T[i_c, k] + xi[i_c],
                                name=f"eq31_{i_c}_{k}")
                
                model.addConstr(S_charge[i_c, k] <= F_charge[i_c, k],
                                name=f"eq32_{i_c}_{k}")
                
                for j in list(P) + list(E) + list(Cprime):
                    if j != i_c and (i_c, j, k) in x:
                        model.addConstr(
                            F_charge[i_c, k] <= T[j, k] - t[i_c][j] + M * (1 - x[i_c, j, k]),
                            name=f"eq30_{i_c}_{j}_{k}")
                
                for j in V:
                    if j != i_c and j not in S and j not in D and (i_c, j, k) in x:
                        model.addConstr(
                            B[j, k] >= B[i_c, k] - beta[i_c][j] + gamma * (F_charge[i_c, k] - S_charge[i_c, k]) - M * (1 - x[i_c, j, k]),
                            name=f"eq35_{i_c}_{j}_{k}")
                        model.addConstr(
                            B[j, k] <= B[i_c, k] - beta[i_c][j] + gamma * (F_charge[i_c, k] - S_charge[i_c, k]) + M * (1 - x[i_c, j, k]),
                            name=f"eq36_{i_c}_{j}_{k}")
                
                model.addConstr(Q >= B[i_c, k] + gamma * (F_charge[i_c, k] - S_charge[i_c, k]),
                                name=f"eq38_{i_c}_{k}")
    
    S_set = set(S)
    E_set = set(E)

    for k in K:
        e_k = tau_end[str(k)]
        forbidden_dst = [j for j in (S_set | E_set) if j != e_k]
        if forbidden_dst:
            model.addConstr(
                gp.quicksum(x[i, j, k] for j in forbidden_dst for i in V
                            if i != j and (i, j, k) in x) == 0,
                name=f"eq50_{k}")

    for k in K:
        s_k = tau_start[str(k)]
        forbidden_src = [i for i in (S_set | E_set) if i != s_k]
        if forbidden_src:
            model.addConstr(
                gp.quicksum(x[i, j, k] for i in forbidden_src for j in V
                            if i != j and (i, j, k) in x) == 0,
                name=f"eq51_{k}")

    for k in K:
        for j in Cprime:
            eligible_src = [i for i in (list(D) + list(Cprime) + list(S))
                           if i != j and (i, j, k) in x]
            if eligible_src:
                model.addConstr(
                    gp.quicksum(x[i, j, k] for i in eligible_src) <= 1,
                    name=f"eq11_{j}_{k}")

    for copies in mapping.get("rho_l",{}).values():
        for i in copies:
            for j in copies:
                if i != j:
                    for k in K:
                        model.addConstr(x[i,j,k]==0,name=f"eq52_{i}_{j}_{k}")
    model.update()
    
    return model

def registered_rows(instance):
    model=solve(instance)
    def row(r):return [r.constant,[[j,v]for j,v in r.terms.items()]]
    return dict(variables=list(map(list,model.vars)),rows=[[k,sense,*row(expr)]for k,expr,sense in model.rows],objective=row(model.obj))

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise Unknown('missing ' + str(keys[0]))

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def c0055(x, d):
    data = registered_rows(x)
    vals = d['decision_values']

    def at(keys, *idx):
        a = pick(vals, *keys)
        if len(idx) > 1 and ','.join(idx) in a:
            return n(a[','.join(idx)])
        for t in idx:
            a = a[t]
        return n(a)

    def extract(key):
        k, *ids = key.split('_')
        if k == 'R':
            return at(('excess', 'excess_ride'), ids[0])
        if k == 'x':
            return at(('x',), ids[2], ids[0], ids[1])
        if k in ('T', 'B', 'L'):
            return at({'T': ('t', 'service_time'), 'B': ('battery', 'battery_arrival'), 'L': ('load',)}[k], ids[1], ids[0])
        if k in ('S', 'F'):
            a = vals['charging_start' if k == 'S' else 'charging_finish'][ids[1]]
            return n(a[ids[0]] if isinstance(a, dict) else a)
        return at((dict(Sm='S', Fm='F', Maux='M', Naux='N')[k],), ids[1], ids[0], ids[2])
    w = []
    for key, typ, lo, hi in data['variables']:
        v = extract(key)
        req(v >= lo - EPS and (hi is None or v <= hi + EPS) and (typ != 'B' or v in (0, 1)), 'domain ' + key)
        w.append(v)

    def value(c, terms):
        return c + math.fsum((a * w[i] for i, a in terms))
    for name, sense, c, terms in data['rows']:
        v = value(c, terms)
        err = v if sense == '<=' else -v if sense == '>=' else abs(v)
        req(err < 1e-06, 'native row ' + name + ' residual ' + str(err))
    return value(*data['objective'])
