from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0123-London-c2c-Oyster-2009'
ANSWER=PROJECT/'solutions'/'real'/'P0123-London-c2c-Oyster-2009'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'optimal_solution.json'
PID='P0123'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

"""P0123 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

from itertools import combinations

from collections import defaultdict

import math

import os

def model():
    import gurobipy as g
    E = g.Env(empty=True)
    E.setParam('OutputFlag', 0)
    E.start()
    m = g.Model(env=E)
    m._own = E
    for k, v in dict(Threads=1, Seed=11, MIPGap=0.0, MIPGapAbs=0.0, TimeLimit=int(os.getenv('SOLVE_SECONDS', '900')), SoftMemLimit=4.0, FeasibilityTol=1e-08, IntFeasTol=1e-09, OptimalityTol=1e-09, OutputFlag=0).items():
        m.setParam(k, v)
    m._version = g.gurobi.version()
    return m

from itertools import product

from gurobipy import quicksum as sm

def p0123(r, c):
    import gurobipy as gp

    def fixed(base, choice):
        shift, s, t = choice
        calls = [1, s, t, 1]
        a = []
        b = []
        for i in range(4):
            a.append(base + shift if i == 0 else b[-1] + r['travel'][i - 1])
            b.append(a[-1] + calls[i] * r['stop_dwell'][i])
        return dict(shift=shift, arrival=a, departure=b, calls=calls)
    times = []
    for z in product(product(*[range(2)] * 3), repeat=2):
        tt = [fixed(b, y) for b, y in zip(r['base_depart'], z)]
        if all((v - u >= r['headway'] for u, v in zip(tt[0]['departure'], tt[1]['departure']))):
            times.append(tt)
    assert len(r['days']) == 5 and max((len(z) for z in r['scenario_passengers'].values())) < 406 and all((u == 0.2 for u in r['weights']))
    vals = []
    best = math.inf
    for tt in times:
        m = model()
        plans = {}
        obj = 0
        for day in r['days']:
            PPL = r['scenario_passengers'][day]
            h = m.addVars(2, 3, lb=1, ub=3, vtype='I')
            delta = defaultdict(int)
            op = 0
            choices = defaultdict(list)
            dvar = {}
            for i, f in enumerate(tt):
                for u in range(3):
                    op += (11 + 7 * h[i, u]) * r['travel'][u]
                    delta[u + 1, f['arrival'][u + 1]] += h[i, u]
                    delta[u, f['departure'][u]] -= h[i, u]
                    for v in range(u + 1, 4):
                        if f['calls'][u] and f['calls'][v]:
                            dep = f['departure'][u]
                            choices[u, v].append((dep, f['arrival'][v] - dep, ('F', i), 1))
            for u, v in combinations(range(4), 2):
                dt = (v-u)*r['drt_minutes_per_segment']
                for t in range(1, 61 - dt):
                    pi = m.addVars([1,2,3], vtype='B')
                    b = pi.sum()
                    m.addConstr(b <= 1)
                    modules = sm(count*pi[count] for count in (1,2,3))
                    dvar[u, v, t] = modules
                    delta[v, t + dt] += modules
                    delta[u, t] -= modules
                    op += (11*b + 7*modules)*dt
                    choices[u, v].append((t, dt, ('D', u, v, t), b))
            for u in (1, 2):
                cnt = r['stock0'][u - 1]
                for t in range(1, 61):
                    cnt = cnt + delta[u, t]
                    m.addConstr(cnt >= 0)
                    m.addConstr(cnt <= r['stockcap'][u - 1])
            assign = []
            loads = defaultdict(list)
            for z in PPL:
                A = [s for s in choices[z['o'], z['v']] if s[0] >= z['ready']]
                vs = m.addVars(len(A), vtype='B')
                m.addConstr(vs.sum() == 1)
                for j, (t, dt, tag, run) in enumerate(A):
                    m.addConstr(vs[j] <= run)
                    m.addConstr(sm((vs[b] for b, w in enumerate(A) if w[0] >= t and b != j)) <= 1 - run)
                    op += vs[j] * (10 * (t - z['ready']) + 5 * dt)
                    u,v = z['o'],z['v']
                    if tag[0]=='F':
                        for arc in range(u,v):loads[('F',tag[1],arc)].append(vs[j])
                    else:loads[tag].append(vs[j])
                assign.append((z, A, vs))
            for tag,part in loads.items():
                units=h[tag[1],tag[2]] if tag[0]=='F' else dvar[tag[1:]]
                m.addConstr(sm(part)<=r['capacity']*units)
            obj += op
            plans[day] = (h, dvar, assign, op)
        m.setObjective(obj)
        m.optimize()
        audit.append(dict(timetable=tt,status=m.Status,vars=m.NumVars,rows=m.NumConstrs,solutions=m.SolCount,incumbent=m.ObjVal if m.SolCount else None,bound=m.ObjBound if m.Status==2 else None))
        print(len(audit),m.Status,audit[-1]['incumbent'],audit[-1]['bound'],flush=True)
        if m.Status == 3:
            env=m._own
            m.dispose()
            env.dispose()
            vals.append(None)
            continue
        assert m.Status == 2
        vals.append([m.ObjVal, m.ObjBound])
        if m.ObjVal < best:
            best = m.ObjVal
            sol = dict(timetable=tt, scenarios={})
            for day, (h, ds, assign, op) in plans.items():
                sub = []
                for z, A, vs in assign:
                    t, dt, tag, _ = next((u for i, u in enumerate(A) if vs[i].X > 0.5))
                    sub.append([z['id'], list(tag), t - z['ready'], dt])
                sol['scenarios'][day] = dict(assignment=sub, dispatches=[[*k,round(b.getValue())] for k, b in ds.items() if b.getValue()>0.5], formations=[[round(h[i, j].X) for j in range(3)] for i in range(2)], cost_units=round(op.getValue()))
        env=m._own
        m.dispose()
        env.dispose()
    return (sol, dict(bound=str(F(round(best), 100)), method='穷尽共享的停站和偏移组合。各组合保留五天的全部调度、模块转移、最早唯一可乘班次和运营费用，需求上限小于单模块容量，枚举比较所有最优值。', scope='伦敦四站全场景固定与按需列车', timetables=len(times)))


audit=[]
if __name__=='__main__':
 sol,meta=p0123(rd(INPUT),None)
 assert len(audit)==35 and all(r['status'] in (2,3)for r in audit)
 print(json.dumps(dict(decisions=sol,proof=meta),default=str))
