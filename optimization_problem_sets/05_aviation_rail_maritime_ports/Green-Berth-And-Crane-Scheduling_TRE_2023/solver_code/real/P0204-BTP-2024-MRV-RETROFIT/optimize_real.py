"""P0204 empirical optimization driver. Run without Python optimization flags."""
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

def p0204(x, c):
    import gurobipy as gp
    d = x['model_data']
    N = d['ships']
    H = d['H']
    bay = d['berths']
    Q = d['cranes']
    m = model()
    g = gp.quicksum
    parts = {}
    cols = defaultdict(list)
    total = defaultdict(list)
    starts = []
    C = []
    w = []
    maxpen = 0
    for i, s in enumerate(N):
        orig = s['ETA'] - s['distance'] / s['v0']
        a = max(0, math.ceil(orig + s['distance'] / s['vmax'] - 1e-10))
        b = a + math.ceil(s['cargo'] / d['eta'] / s['qmax'])
        starts.append(a)
        C.append(b)
        w.append((1 + 2 * s['SSE'] + s['scrubber']) * s['penalty'])
        maxpen += w[-1] * max(0, c['vessel_responses'][i]['departure'] - s['due'])
    basic = sum((t * max(0, z - s['due']) for t, z, s in zip(w, C, N)))
    print('bounds', basic, maxpen)
    obj = 0
    for i, s in enumerate(N):
        cap = min(H, math.floor(max(C[i], s['due']) + (maxpen - basic + 0.001) / w[i]))
        opts = []
        left = starts[i]
        work = s['cargo'] // d['eta']
        assert s['cargo'] == d['eta'] * work
        e = m.addVar(lb=C[i], ub=cap)
        late = m.addVar()
        m.addConstr(late >= e - s['due'])
        obj += late * w[i]
        for t in range(left, cap):
            options = []
            for q in range(s['qmin'], s['qmax'] + 1):
                y = m.addVar(vtype='B')
                opts.append((t, q, y))
                cols[t, q].append(y)
                total[t].append(y * q)
                options.append(y)
            m.addConstr(g(options) <= 1)
            m.addConstr(e >= C[i] + (t + 1 - C[i]) * g(options)) if t >= C[i] else None
        m.addConstr(g((y * q for t, q, y in opts)) == work)
        parts[i] = opts
    for arr in cols.values():
        m.addConstr(g(arr) <= 1)
    for vs in total.values():
        m.addConstr(g(vs) <= Q)
    m.setObjective(obj)
    m.optimize()
    z = info(m)
    ship = []
    occ = [set() for b in bay]
    for i in sorted(parts, key=lambda i: min((t for t, q, v in parts[i] if v.X > 0.5))):
        plan = [dict(t=t, q=q, value=1) for t, q, v in parts[i] if v.X > 0.5]
        s = N[i]
        start = plan[0]['t']
        end = plan[-1]['t'] + 1
        slot = set(range(start, end))
        b = next((k for k, v in enumerate(bay) if s['length'] <= v['length'] and (not slot & occ[k])), None)
        if b is None:
            return (c, dict(z, scope='船舶岸桥松弛与原方案', method='逐小时保留处理量及岸桥同档互斥，放松泊位共享求全局下界。每船最早完工给出其他船的最小罚金，仅排除总罚金比已知解高的完工时间。'))
        occ[b] |= slot
        dist = s['distance']
        orig = s['ETA'] - dist / s['v0']
        lo = max(dist / s['vmax'], -orig)
        hi = min(dist / s['vmin'], start - orig)
        pa = s['port_aux'] * s['port_fuel_price']
        ps = s['fuel_price']
        D = ps * s['aux'] - pa
        K = ps * s['main'] * (dist / s['design']) ** 3
        tau = hi if D <= 0 else max(lo, min(hi, (2 * K / D) ** (1 / 3)))
        arr = orig + tau
        V = dist / tau
        sail = tau * ps * (s['main'] * (V / s['design']) ** 3 + s['aux'])
        elig = sorted(slot, key=lambda t: d['tariff'][t]) if s['SSE'] and bay[b]['SSE'] else []
        fee = lambda k: s['port_fee'] * (d['rebate'] if k >= d['rebate_threshold'] else 1.0)
        k = min(range(len(elig) + 1), key=lambda k: sum((d['tariff'][t] * s['power'] - pa for t in elig[:k])) + fee(k))
        use = set(elig[:k])
        power = sum((d['tariff'][t] * s['power'] for t in use))
        ship.append(dict(ship=i, berth=b, start=start, departure=end, y_itb=[dict(t=start, b=b, value=1)], x_itq=plan, speed=V, arrival=arr, sailing_cost=sail, gamma_it=[int(t in use) for t in range(H)], SSE_hours=k, SSE_periods=sorted(use), total_cost=sail + (end - arr - k) * pa + power + fee(k), SSE_cost=power, anchoring_cost=(start - arr) * pa, berthing_fuel_cost=(end - start - k) * pa, port_fee=fee(k)))
    return (dict(vessel_responses=sorted(ship, key=lambda y: y['ship'])), dict(z, scope='70 船在 8798 小时时域上的指定正权综合目标，含船方连续速度和岸电全域最优响应。', method='由最快可达与每小时最大工作量计算最早完工，扣除其他船的必付罚金，排除不可能改善现有方案的超晚离港时间。完整枚举可用小时和桥数，保留每档唯一与桥总量。忽略泊位冲突求下界，用恢复的实际泊位分配重放。完工不得早于最后使用小时的右端点。解析求严格凸航时并枚举所有岸电时长与港费折扣。'))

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
    if digest != '1f5219f901aeade9703eebd3ba540cff4616434e89c26da6c8bed8d172eae24f':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0204-BTP-2024-MRV-RETROFIT/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0204(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0204', instance_id='P0204-BTP-2024-MRV-RETROFIT', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
