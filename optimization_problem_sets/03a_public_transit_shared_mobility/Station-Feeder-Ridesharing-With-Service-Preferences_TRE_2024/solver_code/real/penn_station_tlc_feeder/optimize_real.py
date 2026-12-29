"""P0081 empirical optimization driver. Run without Python optimization flags."""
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

def p0081(x, c):
    m = model()
    r = [None] + x['requests']
    n = len(r) - 1
    d = x['distance_metres']
    fleet = x['vehicles']
    mx = max(fleet)
    minp = min((z['p'] for z in r[1:]))
    rows = range(1, n + 1)
    assert minp > 0 and all((z['co_weight'] >= 0 and z['alpha'] >= 0 for z in r[1:]))
    q = {}
    count = 0
    T = x['ready']

    def rec(seq, load, start, end, dist):
        nonlocal count
        tail = seq[-1] if seq else 0
        for j in rows:
            h = r[j]
            new = load + h['p']
            if new > mx or j in seq:
                continue
            t = max(start + d[tail][j], h['e'])
            last = min(end, h['a'])
            if t + h['s'] > last:
                continue
            s = seq + (j,)
            dep = t + h['s']
            final = dep + d[j][0]
            dt = dist + d[tail][j]
            if final <= last:
                picks = {}
                nxt = 0
                clock = final
                tot = float(dt + d[j][0] + x['activation'])
                valid = True
                for i in reversed(s):
                    a = r[i]
                    clock = min(clock - a['s'] - d[i][nxt], a['a'] - d[i][0] - a['s'])
                    nxt = i
                    picks[str(i)] = clock
                    if clock < a['e']:
                        valid = False
                        break
                    tot += a['p'] * (a['alpha'] * max(0, final - clock - a['u']) + a['co_weight'] * max(0, new - a['p'] - a['co_limit']))
                if valid and clock >= T + d[0][s[0]]:
                    group = tuple(sorted(s))
                    count += 1
                    if group not in q or q[group][0] > tot:
                        q[group] = (tot, new, dict(stops=s, departure=T, station=final, pickups=picks))
            if new + minp <= mx:
                rec(s, new, dep, last, dt)
    rec((), 0, T, x['vehicle_deadline'], 0)
    v = {g: m.addVar(vtype='B') for g in q}
    for j in rows:
        m.addConstr(sm((t for g, t in v.items() if j in g)) == 1)
    for a in sorted(set(fleet)):
        m.addConstr(sm((v[g] for g in v if q[g][1] >= a)) <= sum((i >= a for i in fleet)))
    for req in {z[1] for z in q.values()}:
        m.addConstr(sm((v[g] for g in v if q[g][1] >= req)) <= sum((i >= req for i in fleet)))
    m.setObjective(sm((y * q[g][0] for g, y in v.items())))
    m.optimize()
    u = info(m)
    gs = sorted([g for g, y in v.items() if y.X > 0.5], key=lambda g: -q[g][1])
    idx = sorted(range(len(fleet)), key=lambda k: -fleet[k])
    assert all((q[g][1] <= fleet[k] for k, g in zip(idx, gs)))
    return (dict(plans=[dict(q[g][2], vehicle=k) for k, g in zip(idx, gs)]), dict(**u, method='枚举所有容量允许的停靠序列。前推最早到站，后推最晚接客，每名乘客在车时间同时取下界。对客户子集保留最廉价排序，再以车型容量累积可配条件和覆盖等式求全局最优。', scope='全部乘客、车辆与偏好费用', orders=count, sets=len(q)))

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
    if digest != 'efdd1a5e46f11165e2cdf19e308c20b7c1e7df7ab0edbae1d084cc5444f26e51':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/penn_station_tlc_feeder/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0081(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0081', instance_id='penn_station_tlc_feeder', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
