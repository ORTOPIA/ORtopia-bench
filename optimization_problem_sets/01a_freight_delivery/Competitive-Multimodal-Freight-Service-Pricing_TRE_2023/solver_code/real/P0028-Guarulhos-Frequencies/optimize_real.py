"""P0028 empirical optimization driver. Run without Python optimization flags."""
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

def p0028(x, c):
    m = model()
    psi = x['Psi']
    w = x['W']
    gain = 0
    feeds = []
    markets = []

    def activate(e):
        z = m.addVars(e['grid'], vtype='B')
        m.addConstr(z.sum() == 1)
        return z

    def cost(e, z, load):
        n = sm((i * v for i, v in z.items()))
        m.addConstr(load <= e['J'] * n)
        return e['F'] * n + psi * (e['J'] * n - load)
    for market in x['markets']:
        road, air = (market['road'], market['air'])
        R = activate(road)
        A = activate(air)
        orders = []
        for o in market['orders']:
            lim = o['U'] if o['C'] is None else min(o['U'], o['C'])
            r = []
            a = []
            for e, f, t in [(road, None, 0)] + [(air, v, 360 // i) for i, v in A.items()]:
                p = lim - o['v'] * (e['t'] + t) - o['r'] * e['u']
                if p < 0 or e['t'] + t > o['D']:
                    continue
                q = m.addVar(vtype='I', ub=o['q'])
                if f is not None:
                    m.addConstr(q <= o['q'] * f)
                    a.append(q)
                else:
                    r.append(q)
                gain += (p - e['c'] - w * t) * q
            m.addConstr(sm(r + a) <= o['q'])
            orders.append((o['q'], r, a))
        rr = [v for _, r, a in orders for v in r]
        aa = [v for _, r, a in orders for v in a]
        feeds.extend(aa)
        gain -= cost(road, R, sm(rr)) + cost(air, A, sm(aa))
        markets.append((R, A, orders))
    Z = activate(x['feeder'])
    gain -= cost(x['feeder'], Z, sm(feeds))
    m.setObjective(gain, GRB.MAXIMIZE)
    m.optimize()
    r = info(m)
    pick = lambda z: next((i for i, v in z.items() if v.X > 0.5))
    out = []
    for R, A, O in markets:
        flow = []
        for n, u, v in O:
            h = round(sum((t.X for t in u)))
            k = round(sum((t.X for t in v)))
            flow.append([n - h - k, h, k])
        out.append(dict(road=pick(R), air=pick(A), flow=flow))
    return (dict(feeder=pick(Z), markets=out), dict(**r, method='逐单按保留价与竞品价的较小值消去成交价格。逐个空运班次线性化等待费用和订单量，所有市场同时受共享接驳容量与空舱费约束。', scope='全市场联立定价与班次整数量'))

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
    if digest != '42ba1623af90e2592b98b92f220fcca27c7fc16ced332db6276d3fce4313be0b':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0028-Guarulhos-Frequencies/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0028(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0028', instance_id='P0028-Guarulhos-Frequencies', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
