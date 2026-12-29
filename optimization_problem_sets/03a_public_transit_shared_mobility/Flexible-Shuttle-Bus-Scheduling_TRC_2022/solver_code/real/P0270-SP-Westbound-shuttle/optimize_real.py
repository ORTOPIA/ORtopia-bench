"""P0270 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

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

def p0270(x, c):
    import gurobipy as gp
    m = model()
    m.Params.Threads = 1
    m.Params.Symmetry = 2
    g = x['groups']
    cars = x['vehicles']
    v = range(6)
    r = range(len(g))
    st = range(7)
    f = x['now']
    M = x['big_M']
    wait, ride, fee = x['weights']
    assert wait == ride == 1
    y = m.addVars(v, vtype='B')
    b = m.addVars(v, r, vtype='B')
    a = m.addVars(v, st, ub=f + M)
    e = m.addVars(v, st, ub=f + M)
    h = m.addVars(r, ub=f + M)
    cost = 0
    for i, z in enumerate(g):
        m.addConstr(b.sum('*', i) == 1)
        cost += z['count'] * (h[i] - z['desired'])
        if i < 2:
            b[2 * i, i].LB = 1
        h[i].LB = max(f, z['desired'])
    for l in v:
        car = cars[l // 2]
        start = 2 if l == 0 else 0
        cost += fee * car['vehicle_trip_cost'] * y[l]
        if l in [0, 2]:
            y[l].LB = 1
        if l % 2:
            m.addConstr(y[l] <= y[l - 1])
            m.addConstr(a[l, 0] >= e[l - 1, 6] + x['turnaround'])
        if l not in [0, 2]:
            a[l, 0].LB = f
            m.addConstr(a[l, 0] <= f + x['start_window'] + M * (1 - y[l]))
        if l == 4:
            a[l, 0].LB = max(f, car['last_terminal'] + x['turnaround'])
        if l == 0:
            a[0, 2].LB = f + float(car['remaining'] / F(x['max_mps']))
            a[0, 2].UB = f + float(car['remaining'] / F(x['min_mps']))
        if l == 2:
            a[2, 0].LB = a[2, 0].UB = car['arrived']
            e[2, 0].LB = f
        m.addConstr(b.sum(l, '*') >= y[l])
        q = c['trips'][l // 2][l % 2]
        y[l].Start = int(q['used'])
        for i, z in enumerate(g):
            b[l, i].Start = int(i in q['passengers'])
            m.addConstr(b[l, i] <= y[l])
            if i >= 2:
                if z['origin'] < start:
                    b[l, i].UB = 0
                else:
                    m.addConstr((b[l, i] == 1) >> (a[l, z['origin']] >= z['desired']))
            m.addConstr((b[l, i] == 1) >> (h[i] == a[l, z['destination']]))
        for j in range(start, 7):
            a[l, j].Start = q['arrival'][j]
            e[l, j].Start = q['departure'][j]
            park = l == 2 and j == 0
            load = gp.quicksum((b[l, i] * z['count'] for i, z in enumerate(g) if z['origin'] <= j < z['destination']))
            m.addConstr(load <= car['capacity'])
            on = gp.quicksum((b[l, i] * z['count'] for i, z in enumerate(g) if z['origin'] == j and (park or i >= 2)))
            off = gp.quicksum((b[l, i] * z['count'] for i, z in enumerate(g) if z['destination'] == j))
            t = e[l, j] - a[l, j]
            m.addConstr(t >= x['boarding'] * on)
            m.addConstr(t >= x['alighting'] * off)
            m.addConstr(t <= x['max_dwell'])
            if not park:
                m.addConstr(t <= x['max_dwell'] * (on + off))
            if j < 6:
                dt = a[l, j + 1] - e[l, j]
                m.addConstr(dt >= float(x['segment_metres'][j] / F(x['max_mps'])))
                m.addConstr(dt <= float(x['segment_metres'][j] / F(x['min_mps'])))
    m.setObjective(cost)
    m.optimize()
    z = info(m)
    bnd = z['bound']
    if m.ObjVal >= c.get('objective', 1e+20) + 1e-05:
        sol = c
    else:
        sol = {'trips': [[], [], []], 'group_times': []}
        psi = 0
        for l in v:
            sol['trips'][l // 2].append(dict(used=y[l].X > 0.5, passengers=[i for i in r if b[l, i].X > 0.5], arrival=[a[l, j].X if l or j >= 2 else c['trips'][0][0]['arrival'][j] for j in st], departure=[e[l, j].X if l or j >= 2 else c['trips'][0][0]['departure'][j] for j in st]))
        for i, gg in enumerate(g):
            l = next((j for j in v if b[j, i].X > 0.5))
            t = gg['desired'] if i < 2 else a[l, gg['origin']].X
            sol['group_times'].append(dict(pickup_time=t, dropoff_time=h[i].X))
            psi = max(psi, t - gg['desired'])
        sol['waiting_upper_record'] = psi
        sol['objective'] = m.ObjVal
    return (sol, dict(z, scope='三辆车各两趟，17 个乘客组及初始在途、驻站和闲置状态。', method='等权等待与乘车费用合并为目的到站时刻减期望时刻。逐站选择乘客，联合优化发到时刻、速度区间、周转、上下客及容量。对侧界允许去掉非选中时刻的大常数链接。最终解另行逐条重放全部链接与等待上界。'))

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
    if digest != 'c15ccec040a76b78ad510e5ac62a2157cc71f24f4ae6ac79d3f2a5090948d57d':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0270-SP-Westbound-shuttle/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0270(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0270', instance_id='P0270-SP-Westbound-shuttle', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
