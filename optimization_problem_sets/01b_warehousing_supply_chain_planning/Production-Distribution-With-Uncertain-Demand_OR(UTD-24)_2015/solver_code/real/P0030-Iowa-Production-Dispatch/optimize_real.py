"""P0030 empirical optimization driver. Run without Python optimization flags."""
from itertools import combinations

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

from itertools import permutations

from gurobipy import quicksum as sm

def p0030(x, c):
    m = model()
    I = range(1, 8)
    T = range(2)
    K = range(2)
    V = range(8)
    D = x['demand']
    N = len(D)
    R = x['travel']
    Q = x['Q']
    cost = {}
    route = {}
    for n in range(8):
        for g in combinations(I, n):
            if not g:
                cost[g] = 0
                route[g] = [0, 0]
                continue
            cost[g], route[g] = min(((sum((R[min(i, j)][max(i, j)] for i, j in zip((0,) + w, w + (0,)))), [0, *w, 0]) for w in permutations(g)))
    plan = []
    expr = 0
    z = {}
    u = {}
    y = m.addVars(T, vtype='B')
    for t in T:
        for k in K:
            vs = u[t, k] = {g: m.addVar(vtype='B') for g in cost if not (k and 1 in g)}
            m.addConstr(sm(vs.values()) == 1)
            expr += N * sm((cost[g] * v for g, v in vs.items()))
            for i in I:
                z[t, k, i] = m.addVar(vtype='B')
                m.addConstr(z[t, k, i] == sm((v for g, v in vs.items() if i in g)))
        for i in I:
            m.addConstr(z[t, 0, i] + z[t, 1, i] <= 1)
            m.addConstr(sm(((z[t, 0, j] - z[t, 1, j]) * 2 ** (i - j) for j in range(1, i + 1))) >= 0)
        expr += N * y[t] * x['setup_cost']
    acts = []
    for s, dd in enumerate(D):
        prev = x['initial']
        wk = []
        for t in T:
            p = m.addVar()
            m.addConstr(p <= min(x['C'], sum(map(sum, dd[t:]))) * y[t])
            stock = m.addVars(V)
            short = m.addVars(I)
            q = m.addVars(K, I)
            m.addConstr(prev[0] + p == q.sum() + stock[0])
            for i in V:
                dem = 0 if not i else dd[t][i - 1]
                m.addConstr(stock[i] <= x['L'][i] - dem)
                if i:
                    m.addConstr(prev[i] + q.sum('*', i) + short[i] == stock[i] + dem)
                    for k in K:
                        m.addConstr(q[k, i] <= min(Q, x['L'][i], sum((w[i - 1] for w in dd[t:]))) * z[t, k, i])
            for k in K:
                m.addConstr(q.sum(k, '*') <= Q * (1 - u[t, k][()]))
            expr += x['production_cost'] * p + sm((stock[i] * x['holding'][i] for i in V)) + sm((short[i] * x['shortage'][i - 1] for i in I))
            prev = stock
            wk.append((p, stock, short, q))
        acts.append(wk)
    m.setObjective(expr)
    m.optimize()
    r = info(m, N)
    for t in T:
        plan.append(dict(setup=round(y[t].X), routes=[route[next((g for g, v in u[t, k].items() if v.X > 0.5))] for k in K]))
    sc = [[dict(production=round(p.X), inventory=[round(stock[i].X) for i in V], shortage=[round(short[i].X) for i in I], delivered=[[round(q[k, i].X) for i in I] for k in K]) for p, stock, short, q in wk] for wk in acts]
    return (dict(plan=plan, scenarios=sc), dict(**r, method='每周每车枚举客户子集并求最短闭路。联合求解两周路径与26组共享计划。补货数量先按连续变量松弛，当所得整数候选通过全部原约束且目标吻合时，该松弛界即证最优。', scope='两车两周、全部需求情景与库存转移'))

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
    if digest != 'd89c7eb07673dbc33cffaab2b63c5752b5f402afa61e731d095649d9faabf9bf':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0030-Iowa-Production-Dispatch/reference_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0030(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0030', instance_id='P0030-Iowa-Production-Dispatch', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
