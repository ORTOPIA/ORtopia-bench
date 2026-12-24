import json,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
c=json.loads(Path('instance.json').read_bytes())
def write(name,a):Path(name).write_text(json.dumps(a,allow_nan=False))
def emit(lo,hi,method,**d):
    assert lo<=hi and math.isfinite(lo) and math.isfinite(hi)
    write('solution.json',dict(lower_bound=lo,upper_bound=hi,method=method,**d))

from scipy.optimize._highspy._core import _Highs,HighsStatus
import os,time,gzip,numpy as np
from scipy.sparse import coo_matrix
from itertools import product
from types import SimpleNamespace
GRB=SimpleNamespace(BINARY='B',INTEGER='I',INFINITY=math.inf,MINIMIZE=1)
gp=SimpleNamespace(quicksum=sum)
class Expr:
    def __init__(self,b=0,row=None):self.b=b;self.row=row or {}
    def __add__(self,x):
        if not isinstance(x,Expr):return Expr(self.b+x,self.row)
        q=self.row.copy()
        for i,v in x.row.items():q[i]=q.get(i,0)+v
        return Expr(self.b+x.b,q)
    __radd__=__add__
    def __mul__(self,r):return Expr(self.b*r,{i:v*r for i,v in self.row.items()})
    __rmul__=__mul__
    def __truediv__(self,t):return self*(1/t)
    def __neg__(self):return self*(-1)
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return x+(-self)
    def __le__(self,x):return self-x,'<'
    def __ge__(self,x):return self-x,'>'
    def __eq__(self,x):return self-x,'='
class Adapter:
    def __init__(self):self.var=[];self.rows=[]
    def addVars(self,*sets,lb=0,ub=math.inf,vtype='C',name):
        out={}
        for key in product(*sets):
            k=key if len(key)>1 else key[0]
            l=lb[k] if isinstance(lb,dict) else lb
            h=ub[k] if isinstance(ub,dict) else ub
            out[k]=Expr(0,{len(self.var):1})
            self.var.append((l,min(1,h)if vtype=='B' else h,vtype!='C'))
        return out
    def addConstr(self,x,name):self.rows.append(x)
    def setObjective(self,x,sense):self.obj=x
    def update(self):pass
def require(condition, message):
    if not condition:
        raise ValueError(message)


def field(data, path):
    value = data
    for part in path.split('.'):
        require(isinstance(value, dict) and part in value, 'Missing required field: ' + path)
        value = value[part]
    return value


def number(value, path, lower=None, strict=False, upper=None):
    require(type(value) in (int, float), path + ' must be a number (not boolean)')
    require(math.isfinite(value), path + ' must be finite')
    if lower is not None:
        require(value > lower if strict else value >= lower, path + ' has invalid lower-domain value')
    if upper is not None:
        require(value <= upper, path + ' exceeds its domain')
    return value


def integer(value, path, lower=None):
    require(type(value) is int, path + ' must be an integer')
    if lower is not None:
        require(value >= lower, path + ' is below its minimum')
    return value


def array(value, path, length=None):
    require(isinstance(value, list), path + ' must be an array')
    if length is not None:
        require(len(value) == length, path + ': incorrect length; expected ' + str(length))
    return value


def keys(value, expected, path):
    require(isinstance(value, dict), path + ' must be an object')
    require(set(value) == set(expected), path + ': expected exactly keys ' + repr(list(expected)))


def close(actual, expected, path):
    number(actual, path)
    number(expected, 'computed ' + path)
    require(math.isclose(actual, expected, rel_tol=1e-10, abs_tol=1e-12),
            path + ': inconsistent derived value; expected ' + repr(expected))


def validate(data):
    require(isinstance(data, dict), 'Instance must be a JSON object')
    required = '''metadata S h T derived K D Q V xi Lambda eta_cancer rho N0_scenario
    Ninf_scenario Ninf pi mu epsilon N_surg upsilon_w nu_w eta_w Nw0 tau t_w
    beta_conc beta_eff beta_neu beta_lym theta_neu theta_lym Delta beta_rate beta_cum
    alpha_pill alpha_rest M day_indices meal_indices'''.split()
    for name in required:
        field(data, name)
    for name in ('t', 'P_surg', 'Pinf', 'beta_w'):
        field(data, 'derived.' + name)
    md = data['metadata']
    require(isinstance(md, dict), 'metadata must be an object')
    for name in ('instance_id', 'size', 'scale', 'seed', 'generator'):
        field(data, 'metadata.' + name)
    for name in ('instance_id', 'size', 'generator'):
        require(isinstance(md[name], str), 'metadata.' + name + ' must be a string')
    require(md['size'] in ('small', 'medium', 'large'), 'Invalid metadata.size')
    integer(md['scale'], 'metadata.scale', 1)
    integer(md['seed'], 'metadata.seed')
    S = integer(data['S'], 'S', 1)
    K = integer(data['K'], 'K', 1)
    M = integer(data['M'], 'M', 1)
    tau = integer(data['tau'], 'tau', 0)
    require(tau <= S, 'tau must not exceed S: the written pre-delay range must stay inside the state horizon')
    h = number(data['h'], 'h', 0, True)
    number(data['V'], 'V', 0, True)
    number(data['Delta'], 'Delta', 0, True)
    number(data['Nw0'], 'Nw0', 0, True)
    number(data['N_surg'], 'N_surg', 0, True)
    number(data['epsilon'], 'epsilon', 0, upper=1)
    for name in ('Lambda', 'upsilon_w', 'nu_w', 'beta_neu', 'beta_lym'):
        number(data[name], name)
    for name in ('theta_neu', 'theta_lym'):
        number(data[name], name, 0, True, 1)
    number(data['t_w'], 't_w', 0)
    # tau is the explicitly supplied discrete delay. No unpublished rounding rule is inferred from t_w.
    close(data['T'], S * h, 'T')
    t = [s * h for s in range(S + 1)]
    array(data['derived']['t'], 'derived.t', S + 1)
    for s in range(S + 1):
        close(data['derived']['t'][s], t[s], 'derived.t[' + str(s) + ']')
    D = array(data['D'], 'D')
    require(len(D) == len(set(D)) and all(isinstance(d, str) and d for d in D), 'D requires distinct string labels')
    require({'1', '2', '3'} <= set(D), 'Selected Appendix A requires drugs 1,2,3; additional drugs use only the core rows')
    Q = array(data['Q'], 'Q')
    require(len(Q) > 0 and all(isinstance(q, str) and q for q in Q), 'Q must contain nonempty string labels')
    require(len(set(Q)) == len(Q), 'Q labels must be distinct')
    scenario_keys = [str(k) for k in range(1, K + 1)]
    for name in ('xi', 'eta_w', 'beta_conc', 'beta_eff', 'beta_rate', 'beta_cum'):
        labels = ['1', '2', '3'] if name in ('beta_rate', 'beta_cum') else D
        keys(data[name], labels, name)
        for d in labels:
            number(data[name][d], name + '[' + d + ']',
                   0 if name in ('beta_conc', 'beta_rate', 'beta_cum') else None)
    for name in ('eta_cancer', 'rho'):
        keys(data[name], D, name)
        for d in D:
            keys(data[name][d], Q, name + '[' + d + ']')
            for q in Q:
                number(data[name][d][q], name + '[' + d + '][' + q + ']',
                       0 if name == 'eta_cancer' else None)
    for name in ('N0_scenario', 'Ninf_scenario'):
        keys(data[name], Q, name)
        for q in Q:
            keys(data[name][q], scenario_keys, name + '[' + q + ']')
            for k in scenario_keys:
                number(data[name][q][k], name + '[' + q + '][' + k + ']', 0, True)
    keys(data['Ninf'], Q, 'Ninf')
    keys(data['derived']['Pinf'], Q, 'derived.Pinf')
    pinf = {}
    for q in Q:
        number(data['Ninf'][q], 'Ninf[' + q + ']', 0, True)
        pinf[q] = math.log(data['Ninf'][q])
        close(data['derived']['Pinf'][q], pinf[q], 'derived.Pinf[' + q + ']')
    psurg = math.log(data['N_surg'])
    close(data['derived']['P_surg'], psurg, 'derived.P_surg')
    bw = min(data['beta_neu'] / data['theta_neu'], data['beta_lym'] / data['theta_lym'])
    number(bw, 'computed beta_w', 0)
    close(data['derived']['beta_w'], bw, 'derived.beta_w')
    # Nw0 is independent of grid endpoint; feasibility follows from the actual (13) rows.
    array(data['mu'], 'mu', K)
    for k, value in enumerate(data['mu']):
        number(value, 'mu[' + str(k) + ']', 0, upper=1)
        require(data['mu'][0] >= value, 'Scenario 1 must be most likely')
    close(math.fsum(data['mu']), 1.0, 'sum(mu)')
    array(data['pi'], 'pi', K)
    for k, row in enumerate(data['pi']):
        array(row, 'pi[' + str(k) + ']', len(Q))
        for j, value in enumerate(row):
            number(value, 'pi[' + str(k) + '][' + str(j) + ']', 0)
    require(len({tuple(row) for row in data['pi']}) == K, 'pi support vectors must be distinct')
    keys(data['alpha_pill'], ['1', '3'], 'alpha_pill')
    for d in ('1', '3'):
        number(data['alpha_pill'][d], 'alpha_pill[' + d + ']', 0, True)
    keys(data['alpha_rest'], ['2'], 'alpha_rest')
    integer(data['alpha_rest']['2'], 'alpha_rest[2]', 0)
    days = array(data['day_indices'], 'day_indices', M)
    flattened = []
    for m, day in enumerate(days):
        array(day, 'day_indices[' + str(m) + ']')
        require(len(day) > 0, 'Every day in the stated partition must be nonempty')
        for s in day:
            integer(s, 'day index', 0)
            require(s <= S, 'Day index exceeds S')
        flattened.extend(day)
    require(sorted(flattened) == list(range(S + 1)), 'day_indices must partition all administration indices 0,...,S exactly once')
    meals = array(data['meal_indices'], 'meal_indices')
    for s in meals:
        integer(s, 'meal index', 0)
        require(s <= S, 'Meal index exceeds S')
    require(len(set(meals)) == len(meals), 'meal_indices must be distinct')
    # Explicit sets are authoritative; the synthetic generator chooses three meal points per day.
    # Explicit input sets are authoritative. No inferred clock-time partition or
    # generator sampling ranges are added to the optimization problem.
    log0 = {(q, k): math.log(data['N0_scenario'][q][str(k)]) for q in Q for k in range(1, K + 1)}
    loginf = {(q, k): math.log(data['Ninf_scenario'][q][str(k)]) for q in Q for k in range(1, K + 1)}
    share = {}
    for k in range(1, K + 1):
        # log-sum-exp is the exact log(sum N0) identity and avoids overflow.
        largest = max(log0[q, k] for q in Q)
        logtotal = largest + math.log(math.fsum(math.exp(log0[q, k] - largest) for q in Q))
        for q in Q:
            share[q, k] = log0[q, k] - logtotal
    g = {}
    for d in D:
        for q in Q:
            for s in range(S):
                exponent = -data['rho'][d][q] * t[s]
                number(exponent, 'decay exponent')
                decay = math.exp(exponent)
                number(decay, 'evaluated decay exponential')
                g[d, q, s] = data['eta_cancer'][d][q] * decay
                number(g[d, q, s], 'evaluated cancer kill coefficient')
    # Check all further combined coefficients before any Gurobi construction.
    computed = [1 / data['V'], 1 - h * data['Lambda'], h * data['upsilon_w'],
                1 - h * data['nu_w']]
    computed += [1 - h * data['xi'][d] for d in D]
    computed += [h * data['eta_w'][d] for d in D]
    computed += [h * value for value in g.values()]
    computed += [h * data['Lambda'] * value for value in loginf.values()]
    computed += [bw + j * data['Delta'] for j in range(K + 1)]
    computed += [psurg + share[q, k] + pinf[q] for q in Q for k in range(1, K + 1)]
    for value in computed:
        number(value, 'computed model coefficient')
    return {'t': t, 'Pinf': pinf, 'P_surg': psurg, 'beta_w': bw,
            'log0': log0, 'loginf': loginf, 'share': share, 'g': g}


def build(a, c, model):
    D, Q, S, K, M = a['D'], a['Q'], a['S'], a['K'], a['M']
    h, tau = a['h'], a['tau']
    states, transitions = range(S + 1), range(S)
    scenarios = range(1, K + 1)
    grid_levels, positive_grid_levels = range(K + 1), range(1, K + 1)
    post_delay, days = range(tau, S), range(1, M + 1)
    meals = a['meal_indices']
    inf = GRB.INFINITY
    U = model.addVars(D, states, lb=0, ub={(d, s): a['beta_rate'][d] if d in ('1', '2', '3') else inf for d in D for s in states}, name='U')
    C = model.addVars(D, states, lb=0, ub={(d, s): a['beta_conc'][d] for d in D for s in states}, name='C')
    E = model.addVars(D, states, lb=0, ub={(d, s): a['beta_conc'][d] for d in D for s in states}, name='E')
    ZE = model.addVars(D, states, vtype=GRB.BINARY, name='Z_E')
    P = model.addVars(Q, states, scenarios, lb=-inf, name='P')
    ZS = model.addVars(scenarios, vtype=GRB.BINARY, name='Z_surg')
    NW = model.addVars(states, lb=max(0, c['beta_w']), ub=a['Nw0'], name='NW')
    NN = model.addVars(states, lb=max(0, a['beta_neu']), name='N_neu')
    NL = model.addVars(states, lb=max(0, a['beta_lym']), name='N_lym')
    B = model.addVars(D, post_delay, lb=-inf, name='B')
    V = model.addVars(D, post_delay, positive_grid_levels, lb=0,
                      ub={(d, s, j): a['beta_conc'][d] for d in D for s in post_delay for j in positive_grid_levels}, name='V')
    # Page-7 prose includes zero; printed (13j) only states positive levels.
    ZW = model.addVars(post_delay, grid_levels, vtype=GRB.BINARY, name='Z_w')
    Z1 = model.addVars(meals, vtype=GRB.INTEGER, lb=0, ub=inf, name='Z_1_pill')
    Z2 = model.addVars(days, vtype=GRB.BINARY, name='Z_2_rest')
    Z3 = model.addVars(states, vtype=GRB.INTEGER, lb=0, ub=inf, name='Z_3_pill')
    model.setObjective(gp.quicksum(P[q, S, 1] for q in Q), GRB.MINIMIZE)
    for d in D:
        model.addConstr(C[d, 0] == 0, name='17c_initial_C[' + d + ']')
        for s in transitions:
            model.addConstr(C[d, s + 1] == (1 - h * a['xi'][d]) * C[d, s] + U[d, s] / a['V'], name=f'17b_C_transition[{d},{s}]')
        for s in states:
            model.addConstr(E[d, s] >= C[d, s] - a['beta_eff'][d], name=f'10b_E_threshold[{d},{s}]')
            model.addConstr(E[d, s] <= a['beta_conc'][d] * ZE[d, s], name=f'10c_E_selector[{d},{s}]')
            model.addConstr(E[d, s] <= C[d, s] - a['beta_eff'][d] + a['beta_conc'][d] * (1 - ZE[d, s]), name=f'10d_E_complement[{d},{s}]')
    for q in Q:
        for k in scenarios:
            model.addConstr(P[q, 0, k] == c['log0'][q, k], name=f'17e_initial_P[{q},{k}]')
            for s in transitions:
                model.addConstr(P[q, s + 1, k] == P[q, s, k] + h * (a['Lambda'] * (c['loginf'][q, k] - P[q, s, k]) - gp.quicksum(c['g'][d, q, s] * E[d, s] for d in D)), name=f'17d_P_transition[{q},{s},{k}]')
            model.addConstr(P[q, S, k] <= c['P_surg'] + c['share'][q, k] + c['Pinf'][q] * (1 - ZS[k]), name=f'17g_surgery[{q},{k}]')
    model.addConstr(gp.quicksum(a['mu'][k - 1] * ZS[k] for k in scenarios) >= 1 - a['epsilon'], name='17h_probability_coverage')
    model.addConstr(NW[0] == a['Nw0'], name='WBC_initial_input')
    for s in range(tau):
        model.addConstr(NW[s + 1] == NW[s] + h * (a['upsilon_w'] - a['nu_w'] * NW[s]), name=f'WBC_pre_delay[{s}]')
    for s in post_delay:
        model.addConstr(NW[s + 1] == NW[s] + h * (a['upsilon_w'] - a['nu_w'] * NW[s] - gp.quicksum(a['eta_w'][d] * B[d, s] for d in D)), name=f'13a_WBC_post_delay[{s}]')
        center = c['beta_w'] + gp.quicksum(j * a['Delta'] * ZW[s, j] for j in positive_grid_levels)
        model.addConstr(NW[s] - center <= a['Delta'] / 2, name=f'13b_grid_upper[{s}]')
        model.addConstr(-NW[s] + center <= a['Delta'] / 2, name=f'13c_grid_lower[{s}]')
        model.addConstr(gp.quicksum(ZW[s, j] for j in grid_levels) == 1, name=f'13d_grid_one_hot[{s}]')
        for d in D:
            # Deliberately no level-zero term in the authors' approximation.
            model.addConstr(B[d, s] == gp.quicksum((c['beta_w'] + j * a['Delta']) * V[d, s, j] for j in positive_grid_levels), name=f'13e_B_definition[{d},{s}]')
            for j in positive_grid_levels:
                model.addConstr(V[d, s, j] <= a['beta_conc'][d] * ZW[s, j], name=f'13f_V_selector[{d},{s},{j}]')
                model.addConstr(V[d, s, j] <= C[d, s - tau], name=f'13g_V_concentration[{d},{s},{j}]')
                model.addConstr(V[d, s, j] >= C[d, s - tau] + a['beta_conc'][d] * (ZW[s, j] - 1), name=f'13h_V_lower[{d},{s},{j}]')
    for s in states:
        model.addConstr(NN[s] == a['theta_neu'] * NW[s], name=f'neutrophil_fraction[{s}]')
        model.addConstr(NL[s] == a['theta_lym'] * NW[s], name=f'lymphocyte_fraction[{s}]')
    for d, pills in (('1', Z1), ('3', Z3)):
        for s in states:
            if s in pills and s in meals:
                model.addConstr(U[d, s] == a['alpha_pill'][d] * pills[s], name=f'A{d}_pill_mass[{s}]')
            else:
                model.addConstr(U[d, s] == 0, name=f'A{d}_outside_meals[{s}]')
        for m in days:
            model.addConstr(gp.quicksum(U[d, s] for s in a['day_indices'][m - 1]) <= a['beta_cum'][d], name=f'A{d}_daily_cap[{m}]')
    for m in days:
        model.addConstr(gp.quicksum(U['2', s] for s in a['day_indices'][m - 1]) <= a['beta_cum']['2'] * (1 - Z2[m]), name=f'A2_rest_daily_cap[{m}]')
        endpoint = min(a['alpha_rest']['2'], M - m)
        model.addConstr(gp.quicksum(1 - Z2[m + ell] for ell in range(endpoint + 1)) <= 1, name=f'A2_inclusive_rest_window[{m}]')
    model.update()
    return {'U': U, 'C': C, 'E': E, 'Z_E': ZE, 'P': P, 'Z_surg': ZS,
            'NW': NW, 'N_neu': NN, 'N_lym': NL, 'B': B, 'V': V, 'Z_w': ZW,
            'Z_1_pill': Z1, 'Z_2_rest': Z2, 'Z_3_pill': Z3}



m=Adapter();g=build(c,validate(c),m)
warm=json.loads(gzip.decompress(Path('warm.json.gz').read_bytes()))
assert warm['case_id']==c['metadata']['instance_id']
lo,hi,ints=np.array(m.var,float).T;n=len(lo);obj=np.zeros(n);start=np.zeros(n)
for k,v in m.obj.row.items():obj[k]=v
assert not m.obj.b
for name,vrs in g.items():
    for k,e in vrs.items():
        v=warm['variables'][name]
        for key in (k if isinstance(k,tuple)else (k,)):v=v[str(key)]
        start[next(iter(e.row))]=v
R=[];C=[];V=[];L=[];U=[]
for i,(row,rel)in enumerate(m.rows):
    for j,x in row.row.items():R.append(i);C.append(j);V.append(x)
    L.append(-row.b if rel!='<' else -math.inf)
    U.append(-row.b if rel!='>' else math.inf)
A=coo_matrix((V,(R,C)),shape=(len(L),n)).tocsr()
A.eliminate_zeros()
def residual(x):
    q=A@x
    return max(np.max(lo-x),np.max(x-hi),np.max(np.array(L)-q),np.max(q-U),np.max(abs(x-x.round())*ints))
assert residual(start)<=1.e-5 and abs(obj@start-warm['objective'])<=1.e-5

import gurobipy as gp
with gp.Env(empty=True)as env:
 env.setParam('OutputFlag',0);env.start()
 with gp.Model(env=env)as core:
  core.Params.TimeLimit=max(1.,float(os.environ['DEADLINE'])-time.time()-20)
  core.Params.IntFeasTol=1.e-8;core.Params.FeasibilityTol=1.e-8
  y=core.addMVar(n,lb=lo,ub=hi,obj=obj,vtype=np.where(ints>.5,'I','C'))
  y.Start=start
  for sign,side in [('<',np.array(U)),('>',np.array(L))]:
   mask=np.isfinite(side)
   if mask.any():core.addMConstr(A[mask,:],y,sign,side[mask])
  core.optimize()
  x=y.X if core.SolCount else start
  if not np.isfinite(x).all()or residual(x)>1.e-6 or obj@x>obj@start:x=start
  assert core.Status in (2,9,17)
  bound=core.ObjBound
  assert math.isfinite(bound)and bound<=obj@x+1.e-5
  emit(min(bound,float(obj@x)),float(obj@x),'full original model, branch and cut, replayed original sparse matrix',n=n,rows=len(L),max_residual=float(residual(x)),primal=x.tolist(),complete_model_status=int(core.Status))
