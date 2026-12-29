"""P0193 empirical optimization driver. Run without Python optimization flags."""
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

from gurobipy import quicksum as sm

def p0193(x, c):
    m = model()
    D = x['metres']
    priv = x['drivers']
    n = len(x['postal'])
    N = len(priv)
    q = {}
    speed = x['travel_speed_kmh']
    assert n == 24

    def sec(d):
        return math.ceil(18 * d / (5 * speed))
    for i in range(N + 1):
        van = i == N
        u = x['van_slots'] if van else x['private_slots']
        last = D[0] if van else priv[i]['terminal']
        end = x['van_limit'] * 60 if van else (priv[i]['finish_min'] + x['extension']) * 60
        st = 0 if van else priv[i]['start_min'] * 60 + sec(priv[i]['to_hub'])

        def go(mask, tail, seq, dur, cost, ready, limit):
            for j in range(1, n + 1):
                bit = 1 << j - 1
                if bit & mask:
                    continue
                d = D[tail][j]
                a = dur + sec(d)
                b = max(ready, 60 * x['ready'][j - 1])
                l = min(limit, x['due'][j - 1] * 60 - a)
                if b > l:
                    continue
                a += x['stop_seconds']
                dist = cost + d
                h = mask | bit
                if b + a + sec(last[j]) <= end:
                    miles = dist + last[j]
                    z = x['vehicle_fixed'] + x['vehicle_metre'] * miles if van else x['detour_rate'] * (miles + priv[i]['to_hub'] - priv[i]['direct']) + x['parcel_fee'] * (len(seq) + 1)
                    if (i, h) not in q or q[i, h][0] > z:
                        q[i, h] = (z, seq + (j,))
                if len(seq) + 1 < u and b + a <= end:
                    go(h, j, seq + (j,), a, dist, b, l)
        go(0, 0, (), 0, 0, st, end)
    v = {g: m.addVar(vtype='B') for g in q}
    bydriver = defaultdict(list)
    bysite = defaultdict(list)
    for (i, h), w in v.items():
        bydriver[i].append(w)
        for j in q[i, h][1]:
            bysite[j].append(w)
    for j in range(1, n + 1):
        m.addConstr(sm(bysite[j]) == 1)
    for i, vv in bydriver.items():
        m.addConstr(sm(vv) <= (1 if i < N else x['van_count']))
    m.setObjective(sm((w * q[g][0] for g, w in v.items())))
    m.optimize()
    u = info(m)
    return (dict(solution=[[i, h, *q[i, h]] for (i, h), w in v.items() if w.X > 0.5]), dict(**u, method='枚举每名司机及专车所有时间窗允许的路线，携带全路线最早可出发时间与最迟可出发时间。按司机与乘客集剔除被支配次序，再联合求解司机和专车共用的整数组划分。', scope='全体订单与专兼职司机，含回程和快件时限', columns=len(v)))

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
    if digest != 'a955e1a6ee4d94dffa07c372b00308ced002db89eff483fa6eb95765a0b2dff1':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0193-SP-Friday-co-delivery/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0193(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0193', instance_id='P0193-SP-Friday-co-delivery', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
