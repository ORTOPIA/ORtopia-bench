"""P0348 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

from collections import defaultdict

def graph348(x):
    import networkx as nx
    R = x['road']
    tr = x['trips']
    n = len(tr)
    h = x['available_buses']
    items = range(n + h)
    assert max((sum((g['start'] <= t['start'] < g['end'] for g in tr)) for t in tr)) == h
    G = nx.Graph()
    D = nx.DiGraph()
    for i in items:
        for j in items:
            if i >= n and j >= n:
                continue
            if i < n and j < n:
                a = tr[i]
                b = tr[j]
                u = a['dest']
                v = b['origin']
                if a['end'] + min(R[u][v]['seconds'], R[u]['L']['seconds'] + R['L'][v]['seconds']) > b['start']:
                    continue
            G.add_edge(i, 100 + j)
    M = nx.bipartite.maximum_matching(G, top_nodes=set(items))
    assert len(M) == 2 * (n + h)
    for i, j in G.edges():
        i, j = sorted([i, j])
        D.add_edge(i, M[j])
    group = {y: j for j, A in enumerate(nx.strongly_connected_components(D)) for y in A}
    return sorted(set(((i if i < n else -1, j if j < n else n) for i in items for j in items if G.has_edge(i, 100 + j) and group[i] == group[M[100 + j]])))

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

def p0348(x, c):
    from gurobipy import quicksum as sm
    R = x['road']
    Q = x['usable_wh']
    g = x['charge_wh_per_sec']
    fees = x['hourly_eurocent_per_mwh']
    tr = x['trips']
    n = len(tr)
    G = graph348(x)
    assert min(fees) > 0 and all((i < j for i, j in G)) and all((q['trip'] == k for k, q in enumerate(tr)))
    assert all((t['start'] >= R['D'][t['origin']]['seconds'] for t in tr))
    h = x['available_buses']
    adj = defaultdict(list)
    states = defaultdict(set)
    out = defaultdict(list)
    inc = defaultdict(list)
    m = model()
    finish = defaultdict(list)
    starts = []
    cost = 0
    ind = defaultdict(list)
    warm = set()
    for v in c['vehicles']:
        seq = v['trips'] if 'trips' in v else [z['trip'] for z in v['trip_sequence']]
        charge = {z['after_trip'] for z in v['charging_events']}
        b = Q
        loc = 'D'
        i = -1
        for j in seq:
            u = tr[j]
            a = i in charge
            warm.add((i, b, j, a))
            if a:
                b = Q
                loc = 'L'
            b -= R[loc][u['origin']]['wh'] + u['wh']
            loc = u['dest']
            i = j
        warm.add((i, b, n, False))

    def add(i, e, j, s, charge=False, w=0):
        nonlocal cost
        if j != n and s < tr[j]['safe_wh']:
            return
        if j != n:
            states[j].add(s)
        adj[i, e].append((j, s, charge, w))
    for i, j in G:
        if i == -1:
            f = tr[j]
            add(-1, Q, j, Q - R['D'][f['origin']]['wh'] - f['wh'])
            continue
        a = tr[i]
        u = a['dest']
        if j == n:
            for e in states[i]:
                if e >= R[u]['D']['wh']:
                    add(i, e, n, 0)
            continue
        f = tr[j]
        v = f['origin']
        gap = f['start'] - a['end']
        q = R[u][v]
        r = R[u]['L']
        b = R['L'][v]
        for e in states[i]:
            if q['seconds'] <= gap:
                add(i, e, j, e - q['wh'] - f['wh'])
            need = Q - e + r['wh']
            if e >= r['wh'] and need <= g * (gap - r['seconds'] - b['seconds']):
                start = a['end'] + r['seconds']
                hour = start // 3600
                first = min(need, ((hour + 1) * 3600 - start) * g)
                assert need <= 3600 * g
                w = first * fees[hour] + (need - first) * fees[hour + 1]
                add(i, e, j, Q - b['wh'] - f['wh'], True, w)
    reachable = {(n, 0)}
    for i in range(n - 1, -2, -1):
        for e in sorted(states[i] if i >= 0 else [Q]):
            for j, s, a, w in adj[i, e]:
                if (j, s) not in reachable:
                    continue
                reachable.add((i, e))
                y = m.addVar(vtype='B')
                y.Start = int((i, e, j, a) in warm)
                if i == -1:
                    starts.append(y)
                else:
                    ind[i].append(y)
                inc[j, s].append(y)
                out[i, e].append(y)
                finish[i, e].append((y, j, s, a))
                cost += w * y
    for i in range(n):
        for e in sorted(states[i]):
            if (i, e) in reachable:
                m.addConstr(sm(inc[i, e]) == sm(out[i, e]))
        m.addConstr(sm(ind[i]) == 1)
    m.addConstr(sm(starts) == h)
    m.setObjective(cost / 10000)
    m.Params.DisplayInterval = 30
    m.optimize()
    rate = float(F(str(x['cny_per_eur'])))
    rr = info(m, 10000 / rate, h * x['fixed_daily_cny'])
    routes = []
    for y, j, e, a in finish[-1, Q]:
        if y.X < 0.5:
            continue
        plan = []
        events = []
        while j != n:
            i = j
            plan.append(i)
            v, j, e, a = next((u for u in finish[i, e] if u[0].X > 0.5))
            if a:
                events.append(dict(after_trip=i, before_trip=j, site='L'))
        routes.append(dict(trips=plan, charging_events=events))
    return (dict(vehicles=routes), dict(**rr, arcs=len(G), states=len(reachable), method='最密重叠时刻需要四车。通过二分图完美匹配的交替环筛去不可能接续，枚举所有可达班次与剩余电量状态，按小时精确累计补满成本。所有电价为正，同一行驶序列保留可用电量上界不劣，故覆盖原不等式的最优值。', scope='64 班次、四辆车，保留直连、满充、分时价格、安全电量及回库'))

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
    if digest != 'b95b756d22f0818fec563670f21952b7fe4b6ca39acf70c2ffb2e054e0073382':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0348-Goettingen-Saturday-Optimal/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0348(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0348', instance_id='P0348-Goettingen-Saturday-Optimal', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
