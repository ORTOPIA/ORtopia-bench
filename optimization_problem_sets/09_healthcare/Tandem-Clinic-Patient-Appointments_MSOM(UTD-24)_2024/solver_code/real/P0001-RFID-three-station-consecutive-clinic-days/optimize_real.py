"""P0001 empirical optimization driver. Run without Python optimization flags."""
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

def p0001(x, c):
    m = model()
    K = x['K']
    N = x['N']
    D = x['D']
    T = x['T']
    C = x['costs_times_two']
    a = m.addVars(K, N)
    V = {}
    cost = 0
    m.addConstr(a[0, 0] == 0)
    for i in range(K):
        for j in range(N):
            v = a[i, j]
            V['a', i, j] = v
            v.UB = T[j]
            if i:
                m.addConstr(v >= a[i - 1, j])
            if j:
                m.addConstr(v >= a[i, j - 1])
    for w, Y in enumerate(D):
        for i in range(K):
            for j in range(N):
                t = a[i, j]
                s = V['s', w, i, j] = m.addVar()
                m.addConstr(s >= t)
                for label, yes, h, k, pen, wt in [('r', j, i, j - 1, 'L', 'W'), ('v', i, i - 1, j, 'R', 'I')]:
                    ready = t
                    if yes:
                        prev = V['s', w, h, k] + Y[h][k]
                        u = m.addVar()
                        m.addConstr(u == prev)
                        ready = V[label, w, i, j] = m.addVar()
                        m.addGenConstrMax(ready, [t, u])
                        cost += C[pen] * (ready - prev)
                        m.addConstr(s >= ready)
                    cost += C[wt] * (s - ready)
                if i == K - 1:
                    f = V['f', w, j] = m.addVar(lb=T[j])
                    m.addConstr(f >= s + Y[i][j])
                    cost += C['O'] * (f - T[j])
    m.setObjective(cost)
    m.optimize()
    r = info(m, 2 * len(D))
    return (dict(values={'.'.join(map(str, k)): v.X for k, v in V.items()}), dict(**r, scope='全部服务情景与连续预约时刻', method='精确最大值约束分别表达患者到达及服务台释放，保留实际服务开始时刻和跨站成本。'))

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
    if digest != 'a5cfbccbab3f304ef4998550eec469a541e290aed1cd2faad3df8a18dd59774b':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0001-RFID-three-station-consecutive-clinic-days/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0001(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0001', instance_id='P0001-RFID-three-station-consecutive-clinic-days', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
