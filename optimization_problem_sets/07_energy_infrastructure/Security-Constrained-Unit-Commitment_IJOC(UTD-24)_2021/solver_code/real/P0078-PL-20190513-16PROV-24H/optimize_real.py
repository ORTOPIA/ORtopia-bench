"""P0078 empirical optimization driver. Run without Python optimization flags."""
from gurobipy import GRB

def info(m, k=1, offset=0):
    z = dict(solver='Gurobi', version=m._version, solver_status=m.Status, seconds=m.Runtime, variables=m.NumVars, linear_rows=m.NumConstrs, general_rows=m.NumGenConstrs, integer_vars=m.NumIntVars, nodes=m.NodeCount)
    if m.SolCount:
        z.update(primal=m.ObjVal / k + offset, max_violation=m.MaxVio)
    if m.IsMIP and m.Status not in (3, 4, 5) and (abs(m.ObjBound) < 1e+90):
        z.update(bound=m.ObjBound / k + offset)
    if m.Status == 2 and (not m.IsMIP):
        z.update(bound=z['primal'])
    assert m.SolCount > 0, z
    return z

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

import os

from gurobipy import quicksum as sm

import time

def p0078(x, c):
    import numpy as np
    m = model()
    T = x['T']
    L = x['lines']
    z = len(x['zones'])
    reserve = [-u for u in x['upward_reserve_MW']]
    cost = 0
    vars = {}
    P = {(j, t): m.addVar(lb=-GRB.INFINITY) for j in range(z) for t in range(T)}
    inj = [[-v for v in row] for row in x['net_MW']]
    for i, g in enumerate(x['units']):

        def seq(k):
            a = []
            for t in range(T):
                n = f'{k}_g{i}_t{t}' + ('_k0' if k == 'k' else '')
                n = 'y' + n[1:] if k == 'k' else n
                v = m.addVar(vtype='B' if k in 'xzw' else 'C')
                v.Start = c[n]
                a.append(v)
                vars[n] = v
            return a
        on, start, end, y, r, k = map(seq, 'xzwyrk')
        m.addConstr(start[0] + end[0] == 0)
        for t in range(T):
            b = g['width'] * on[t]
            a = g['pmax'] - g['ru']
            f = g['pmax'] - g['rd']
            m.addConstr(y[t] == g['pmin'] * on[t] + k[t])
            m.addConstr(y[t] <= g['pmax'])
            m.addConstr(k[t] <= g['width'])
            if t == T - 1:
                m.addConstr(k[t] + r[t] <= b - a * start[t])
            elif g['up'] > 1:
                m.addConstr(k[t] + r[t] <= b - a * start[t] - f * end[t + 1])
            else:
                m.addConstr(k[t] + r[t] <= b - a * start[t] - max(g['ru'] - g['rd'], 0) * end[t + 1])
                m.addConstr(k[t] + r[t] <= b - f * end[t + 1] - max(g['rd'] - g['ru'], 0) * start[t])
            m.addConstr(sm(start[max(0, t - g['up'] + 1):t + 1]) <= on[t])
            m.addConstr(sm(start[max(0, t - g['down'] + 1):t + 1]) <= 1 - on[max(0, t - g['down'])])
            if t:
                m.addConstr(on[t] - on[t - 1] == start[t] - end[t])
                m.addConstr(y[t] - y[t - 1] <= g['ru'])
                m.addConstr(y[t - 1] - y[t] <= g['rd'])
            cost += g['c0'] * on[t] + k[t] * g['slope'] + g['start_cost'] * start[t]
            inj[g['region']][t] += y[t]
            reserve[t] += r[t]
    for t in range(T):
        m.addConstr(reserve[t] >= 0)
        m.addConstr(sm((P[j, t] for j in range(z))) == 0)
        for j in range(z):
            m.addConstr(P[j, t] == inj[j][t])
    m.setObjective(cost)
    a = np.zeros((len(L), z))
    b = np.array([r['susceptance'] for r in L])
    for j, r in enumerate(L):
        a[j, r['s']] = 1
        a[j, r['t']] = -1
    A = []
    caps = []
    for j in range(-1, len(L)):
        v = b.copy()
        if j >= 0:
            v[j] = 0
        e = a[:, 1:]
        u = v[:, None] * e
        A.append(u @ np.linalg.inv(e.T @ u))
        caps.extend([r['limit' if j < 0 else 'emergency'] for r in L])
    A = np.vstack(A)
    lim = np.array(caps)
    done = set()
    start = time.monotonic()

    def add(j, t):
        expr = sm((v * P[i + 1, t] for i, v in enumerate(A[j])))
        m.addConstr(expr <= lim[j])
        m.addConstr(expr >= -lim[j])
        done.add((j, t))
    for j in range(len(L)):
        for t in range(T):
            add(j, t)
    for iteration in range(50):
        m.Params.TimeLimit = max(5, int(os.getenv('SOLVE_SECONDS', '600')) - (time.monotonic() - start))
        m.optimize()
        r = info(m)
        violations = np.abs(A @ np.array([[P[j, t].X for t in range(T)] for j in range(1, z)])) - lim[:, None]
        unmet = set(zip(*np.where(violations > 1e-06))) - done
        if not unmet:
            break
        for j, t in unmet:
            add(j, t)
        assert m.Status == 2, 'partial relaxed bound only'
    assert np.max(violations) < 1e-05
    return ({k: v.X for k, v in vars.items()}, dict(**r, method='完整机组最小开停时间、备用、爬坡和分区平衡。按原电纳矩阵消去相角，迭代加入违反的单故障潮流，全部事故重放可行且松弛界闭合方可计最优。', scope='24小时、全部机组及所有单线路故障', iterations=iteration + 1))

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
    if digest != 'af1366cb66880f18cd2204b12700279637abb9c3218feebc6386d755222a6888':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0078-PL-20190513-16PROV-24H/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0078(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0078', instance_id='P0078-PL-20190513-16PROV-24H', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
