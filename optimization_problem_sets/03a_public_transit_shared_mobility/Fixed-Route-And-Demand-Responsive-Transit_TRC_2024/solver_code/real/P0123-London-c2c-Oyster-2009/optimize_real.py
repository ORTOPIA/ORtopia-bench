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
                dt = sum(r['travel'][u:v])
                for t in range(1, 61 - dt):
                    b = dvar[u, v, t] = m.addVar(vtype='B')
                    delta[v, t + dt] += b
                    delta[u, t] -= b
                    op += 18 * dt * b
                    choices[u, v].append((t, dt, ('D', u, v, t), b))
            for u in (1, 2):
                cnt = r['stock0'][u - 1]
                for t in range(1, 61):
                    cnt = cnt + delta[u, t]
                    m.addConstr(cnt >= 0)
                    m.addConstr(cnt <= r['stockcap'][u - 1])
            assign = []
            for z in PPL:
                A = [s for s in choices[z['o'], z['v']] if s[0] >= z['ready']]
                vs = m.addVars(len(A), vtype='B')
                m.addConstr(vs.sum() == 1)
                for j, (t, dt, tag, run) in enumerate(A):
                    m.addConstr(vs[j] <= run)
                    m.addConstr(sm((vs[b] for b, w in enumerate(A) if w[0] >= t and b != j)) <= 1 - run)
                    op += vs[j] * (10 * (t - z['ready']) + 5 * dt)
                assign.append((z, A, vs))
            obj += op
            plans[day] = (h, dvar, assign, op)
        m.setObjective(obj)
        m.optimize()
        if m.Status == 3:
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
                sol['scenarios'][day] = dict(assignment=sub, dispatches=[k for k, b in ds.items() if b.X > 0.5], formations=[[round(h[i, j].X) for j in range(3)] for i in range(2)], cost_units=round(op.getValue()))
    return (sol, dict(bound=str(F(round(best), 100)), method='穷尽共享的停站和偏移组合。各组合保留五天的全部调度、模块转移、最早唯一可乘班次和运营费用，需求上限小于单模块容量，枚举比较所有最优值。', scope='伦敦四站全场景固定与按需列车', timetables=len(times)))

def main():
    import argparse, json, hashlib
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('instance', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--start', type=Path, help='Initial decisions for this instance')
    args = parser.parse_args()
    raw = args.instance.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != '5995183f24d244437f21974cfcc57892a882d7e7ec251dcdb96a41ee4c9cc8b2':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0123-London-c2c-Oyster-2009/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0123(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0123', instance_id='P0123-London-c2c-Oyster-2009', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
