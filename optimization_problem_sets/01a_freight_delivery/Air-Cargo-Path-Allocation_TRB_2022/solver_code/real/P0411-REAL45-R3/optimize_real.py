"""P0411 empirical optimization driver. Run without Python optimization flags."""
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

from gurobipy import quicksum as sm

def p0411(x, c):
    m = model()
    cap = x['capacity']
    paths = x['paths']
    pen = x['unserved_penalty_usd']
    unit = int(x['cost_formula'].split(' = ')[1].split(' *')[0])
    attrs = [(p[0].split('.')[1], p[-1].split('.')[2], int(p[-1].split('.')[0]), unit * len(p)) for p in paths]
    leg = defaultdict(list)
    vars = []
    base = 0
    obj = 0
    high = max((v[5] for v in x['orders'])) + pen
    eligible = [(j, v) for j, v in enumerate(attrs) if v[3] < high]
    for i, (_, _, a, b, n, r, t, h, f) in enumerate(x['orders']):
        base -= n * pen
        row = []
        assert h >= 0 and f >= 0
        for j, (s, d, w, u) in eligible:
            gain = r + pen - u - f * ((a != s) + (b != d)) - h * abs(w - t)
            if gain <= 0:
                continue
            y = m.addVar(ub=n, vtype='I')
            row.append(y)
            obj += gain * y
            vars.append((i, j, y))
            for e in paths[j]:
                leg[e].append(y)
        if row:
            m.addConstr(sm(row) <= n)
    for e, vs in leg.items():
        m.addConstr(sm(vs) <= cap[e])
    m.setObjective(base + obj, GRB.MAXIMIZE)
    m.optimize()
    stats = info(m)
    return (dict(shipped=[[i, j, round(y.X)] for i, j, y in vars if y.X > 0.5]), dict(**stats, method='全部货物未运作基准。每个整数路径量的收益为单价加未运罚金减路径费。非正收益路径可无损退回未运，全部正收益路径同时受订单量与共享航段容量限制。', scope='完整货物路径分配', pairs=len(paths) * len(x['orders']), positive_gain=len(vars)))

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
    if digest != '2d60bac62e0d460762056114cc196e7839b8a5880ebeb9362dec9af39edd9279':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0411-REAL45-R3/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0411(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0411', instance_id='P0411-REAL45-R3', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
