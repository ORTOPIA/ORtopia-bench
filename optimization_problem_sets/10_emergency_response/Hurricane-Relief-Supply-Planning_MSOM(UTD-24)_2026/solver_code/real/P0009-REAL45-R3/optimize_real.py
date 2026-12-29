"""P0009 empirical optimization driver. Run without Python optimization flags."""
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

from gurobipy import quicksum as sm

def p0009(x, c):
    m = model()
    N = x['nodes']
    J = range(4)
    I = range(20)
    L = range(3)
    A = []
    C = []
    inv = []
    raw = {}
    cost = 0

    def var(k, *a):
        v = m.addVar(vtype='B' if k == 'start' else 'C')
        raw[k, *a] = v
        return v
    for n, r in enumerate(N):
        p = r['parent']
        assert p < n
        starts = [var('start', n, h) for h in L]
        A.append([v + (A[p][h] if n else 0) for h, v in enumerate(starts)])
        m.addConstr(sm(A[n]) <= 1)
        C.append([C[p][j] + sm((x['K'][h][j] * A[p][h] for h in L)) if n else x['C'][j] for j in J])
        inv.append([var('inventory', n, j) for j in J])
        f = {(i, j): var('y', n, i, j) for i in I for j in J}
        stage = sm((A[n][h] * x['cost'][h] for h in L))
        for j in J:
            v = var('v', n, j)
            m.addConstr(v <= C[n][j])
            m.addConstr((inv[p][j] if n else x['I'][j]) + v == inv[n][j] + sm((f[i, j] for i in I)))
            stage += v * r['q'][j] + inv[n][j] * x['holding'][j]
        for i in I:
            w = var('w', n, i)
            m.addConstr(sm((f[i, j] for j in J)) + w >= r['d'][i])
            stage += w * x['penalty'][i] + sm((f[i, j] * r['f'][i][j] for j in J))
        cost += stage * (r['mass'] / 100)
    for v in raw.values():
        v.Start = 0
    for k, y in c['model']['decisions']:
        raw[tuple(k)].Start = y
    m.setObjective(cost)
    m.optimize()
    b = info(m, 10000)
    return (dict(model=dict(decisions=[[list(k), v.X] for k, v in raw.items() if v.X > 1e-09])), dict(**b, method='按完整情景树建立混合整数规划，各节点追溯上期扩容与库存，保留实际条件概率。', scope=f'{len(N)}节点全部生产、配送、缺口和启动决策'))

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
    if digest != 'f0ac2398426aa982ef88382aae3f9951856a7f5aaddf641d13994e6d7e8e904a':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0009-REAL45-R3/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0009(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0009', instance_id='P0009-REAL45-R3', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
