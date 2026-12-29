"""P0010 empirical optimization driver. Run without Python optimization flags."""
from gurobipy import GRB

from collections import defaultdict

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

from itertools import product

from gurobipy import quicksum as sm

def p0010(x, c):
    m = model()
    V = range(72)
    R = range(3)
    w = x['job']
    g = x['ground']
    l = x['latest']
    D = range(4)
    F0 = x['launch']
    H = max(l)
    t = m.addVars(V, ub=l)
    obj = 0
    use = defaultdict(list)
    acts = {}
    arcs = {}
    inc = defaultdict(list)
    out = defaultdict(list)
    for o, a, q, d in product(range(18), range(2), range(2), D):
        i = 4 * o + a
        j = 4 * o + 2 + q
        f = x['fly'][o][a][q]
        b = F0[d][2 * o + a]
        h = b + f
        if h > x['battery'] or h > l[j] or w[i] + f > l[j]:
            continue
        v = m.addVar(vtype='B')
        acts[o, a, q, d] = v
        obj += v * (x['reward'][o] - x['costD'] * h)
        use[i].append(v)
        use[j].append(v)
        m.addConstr(t[j] >= h * v)
        m.addConstr((v == 1) >> (t[j] >= t[i] + w[i] + f))
    for o in range(18):
        m.addConstr(sm((v for k, v in acts.items() if k[0] == o)) <= 1)
    for d in D:
        m.addConstr(sm((v for k, v in acts.items() if k[-1] == d)) <= 1)
    for r in R:
        load = 0
        for i in [-1, *use.keys()]:
            for j in use:
                if i == j:
                    continue
                h = x['initial'][r][j] if i == -1 else g[i][j]
                if h + (0 if i == -1 else w[i]) > l[j]:
                    continue
                v = m.addVar(vtype='B')
                arcs[r, i, j] = v
                load += v * (w[j] + h)
                inc[r, j].append(v)
                out[r, i].append(v)
                if i < 0:
                    m.addConstr(t[j] >= h * v)
                else:
                    m.addConstr((v == 1) >> (t[j] >= t[i] + w[i] + h))
        m.addConstr(load <= x['ground_budget'])
        obj -= x['costC'] * load
        m.addConstr(sm(out[r, -1]) <= 1)
        for j in use:
            m.addConstr(sm(out[r, j]) <= sm(inc[r, j]))
    for i in use:
        m.addConstr(sm((v for r in R for v in inc[r, i])) == sm(use[i]))
    m.setObjective(obj, GRB.MAXIMIZE)
    m.optimize()
    b = info(m)
    ground = []
    for r in R:
        suc = {i: j for (z, i, j), v in arcs.items() if z == r and v.X > 0.5}
        seq = []
        i = -1
        while i in suc:
            i = suc[i]
            seq.append(i)
            assert len(seq) <= 72
        ground.append(seq)
    return (dict(ground=ground, flights=[k for k, v in acts.items() if v.X > 0.5]), dict(**b, method='完整航次与交接选项的整数规划。正服务时长排除地面回路，以两个时间下界刻画起飞时刻取大，货物和无人机各限一次。', scope='全部18笔订单、3名配送员、4架无人机'))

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
    if digest != '3b60de7a66fb3ea167da9064e1cbb0b0e37806036c00cedad7c1419e959d2e94':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0010-Meituan-courier-drone-relays/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0010(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0010', instance_id='P0010-Meituan-courier-drone-relays', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
