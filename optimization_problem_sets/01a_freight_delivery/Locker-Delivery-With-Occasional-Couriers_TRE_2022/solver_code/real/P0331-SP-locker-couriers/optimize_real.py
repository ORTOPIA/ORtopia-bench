"""P0331 empirical optimization driver. Run without Python optimization flags."""
from itertools import combinations

from collections import defaultdict

import gurobipy as gp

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

def p0331(x, c):
    d = x['metres']
    q = x['units']
    n = len(q)
    J = range(n)
    L = range(1, 4)
    assert min(q) >= 1 and x['carrier_capacity'] == 3

    def dist(h, v):
        return d[h][v[0]] + sum((d[i][j] for i, j in zip(v, v[1:]))) + d[v[-1]][h]

    def tour(h, t):
        return min(((dist(h, v), v) for v in permutations(t)))
    m = model()
    m.Params.Threads = 2
    m.Params.MIPGap = 0.002
    m.Params.Method = 1
    m.Params.Presolve = 1
    cov = [m.addLConstr(gp.LinExpr(), gp.GRB.EQUAL, 1) for i in J]
    charge = m.addVars(L, lb=x['locker_base'], ub=x['locker_capacity'])
    load = {h: m.addLConstr(charge[h], gp.GRB.EQUAL, x['locker_base'][h - 1]) for h in L}
    plans = {}
    for l in range(1, 4):
        for t in combinations(L, l):
            w, seq = tour(0, t)
            y = plans[t] = (m.addVar(vtype='B', obj=w * x['supply_rate']), seq)
            m.addConstr(gp.quicksum((charge[h] for h in t)) <= x['trunk_capacity'] + 30 * (1 - y[0]))
    for h in L:
        m.addConstr(gp.quicksum((v for t, (v, s) in plans.items() if h in t)) == 1)
    used = defaultdict(list)
    bid = []
    for g, j, price in x['offers']:
        h = x['pickup'][g][2]
        v = m.addVar(vtype='B', obj=price, column=gp.Column([1, -q[j]], [cov[j], load[h]]))
        used[g].append(v)
        bid.append(v)
    for vs in used.values():
        m.addConstr(gp.quicksum(vs) <= 1)
    hints = {(v.get('base_node', v.get('base')), tuple(sorted(v['home_indices']))) for v in c['professional_routes']}
    sol = {}
    for size in (1, 2, 3):
        for t in combinations(J, size):
            w = sum((q[i] for i in t))
            if w > 3:
                continue
            for h in range(4):
                km, seq = tour(h, [j + 4 for j in t])
                co = gp.Column([1] * size, [cov[j] for j in t])
                if h:
                    co.addTerms(-w, load[h])
                v = m.addVar(vtype='B', obj=x['cost_per_metre'][h] * km, column=co)
                sol[h, t] = (v, seq)
                if (h, t) in hints:
                    v.Start = 1
    print('route columns', len(sol), flush=True)
    m.optimize()
    if m.SolCount == 0:
        z = dict(bound=m.ObjBound, solver_status=m.Status, variables=m.NumVars)
        b = c
    else:
        z = info(m)
        b = dict(selected_offers=[i for i, v in enumerate(bid) if v.X > 0.5], local_routes=[], professional_routes=[], supply_routes=[dict(locker_indices=list(s)) for v, s in plans.values() if v.X > 0.5])
        for (h, t), (v, s) in sol.items():
            if v.X > 0.5:
                b['local_routes' if h else 'professional_routes'].append(dict(base_node=h, home_indices=[j - 4 for j in s]))
        if m.ObjVal > 65751725:
            b = c
    if z['bound'] != z.get('primal'):
        z['solver_status'] = 9
    return (b, dict(z, scope='全部90个家庭点、3个寄存柜、5名取货人、13份报价，含完整的寄存柜补给和车载上限。', method='容量为3，每个家庭至少需要一单位。枚举每个基地所有容量可行的家庭子集，逐种访问次序求最低费用。柜补给同样枚举非空子集及其最短环。以集合划分同时选择全部配送、取货报价和补给路线，按柜联立货量与干线载量。'))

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
    if digest != '0c1da8fd7a3a329d67f1bc0bfce159c1679491d7092af2287babdc02b1b941f7':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0331-SP-locker-couriers/bounds.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0331(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0331', instance_id='P0331-SP-locker-couriers', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
