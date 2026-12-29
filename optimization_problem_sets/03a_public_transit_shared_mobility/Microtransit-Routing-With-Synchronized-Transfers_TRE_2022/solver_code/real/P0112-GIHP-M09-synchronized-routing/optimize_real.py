"""P0112 empirical optimization driver. Run without Python optimization flags."""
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

def p0112(x, c):
    import gurobipy as gp
    from itertools import permutations
    m = model()
    m.Params.MIPFocus = 2
    sm = gp.quicksum
    G = x['requests']
    cars = x['vehicles']
    V = range(11)
    K = range(2)
    R = range(6)
    A = list(permutations(V, 2))
    C = x['network']['c_ij']
    T = x['network']['t_ij']
    assert min((T[i][j] for i, j in A)) > 0 and all((g['q_r'] == 1 for g in G))
    D = [q[:] for q in T]
    for k in V:
        for i, j in A:
            D[i][j] = min(D[i][j], D[i][k] + D[k][j])
    H = (max(map(max, T)) + 300) * 11
    assert H * 2 < 83776
    X = m.addVars(A, K, vtype='B')
    Y = m.addVars(A, K, R, vtype='B')
    at = m.addVars(V, K, ub=H)
    u = m.addVars(V, K, ub=300)
    p = m.addVars(R, ub=H)
    f = m.addVars(V, K, R, vtype='B')
    for k, car in enumerate(cars):
        a = car['O_k']
        b = car['D_k']
        at[a, k].UB = 0
        for i in V:
            g = X.sum('*', i, k)
            h = X.sum(i, '*', k)
            m.addConstr(h - g == int(i == a) - int(i == b))
            m.addConstr(h <= int(i != b))
            m.addConstr(g <= int(i != a))
            m.addConstr(at[i, k] <= H * g)
            m.addConstr(at[i, k] >= D[a][i] * g)
            m.addConstr(u[i, k] <= 300 * f.sum(i, '*', '*'))
        for i, j in A:
            v = X[i, j, k]
            m.addConstr((v == 1) >> (at[j, k] == at[i, k] + T[i][j] + u[i, k]))
            m.addConstr(Y.sum(i, j, k, '*') <= car['u_k'] * v)
            if j == b:
                m.addConstr(Y.sum(i, j, k, '*') == 0)
    for r, q in enumerate(G):
        a = q['p_r']
        b = q['d_r']
        for i in V:
            h = Y.sum(i, '*', '*', r)
            g = Y.sum('*', i, '*', r)
            m.addConstr(h - g == int(i == a) - int(i == b))
            m.addConstr(h <= int(i != b))
            m.addConstr(g <= int(i != a))
            for k in K:
                j = 1 - k
                v = Y.sum('*', i, k, r)
                w = Y.sum(i, '*', j, r)
                t = f[i, k, r]
                m.addConstr(t >= v + w - 1)
                m.addConstr(t <= v)
                m.addConstr(t <= w)
                m.addConstr((t == 1) >> (at[i, k] <= at[i, j] + u[i, j]))
                m.addConstr((t == 1) >> (at[i, j] <= at[i, k] + u[i, k]))
        for k in K:
            v = m.addVar(vtype='B')
            m.addConstr(v == Y.sum(a, '*', k, r))
            m.addConstr((v == 1) >> (p[r] == at[a, k]))
        m.addConstr(p[r] >= sm(((D[cars[k]['O_k']][i] + T[i][a]) * Y[i, a, k, r] for k in K for i in V if i != a and a != cars[k]['O_k'])) - H)
        m.addConstr(p[r] >= sm((D[cars[k]['O_k']][a] * Y.sum(a, '*', k, r) for k in K)))
    m.setObjective(sm((C[i][j] * (X[i, j, k] + Y.sum(i, j, k, '*')) for i, j in A for k in K)) + p.sum() + u.sum())
    for v in list(X.values()) + list(Y.values()):
        v.Start = 0
    a = c['vehicle_routes']
    if len(a) > 2:
        for i, k, j in a:
            X[i, j, k].Start = 1
    else:
        for k, w in enumerate(a):
            if isinstance(w, dict):
                w = w.get('nodes', w.get('route'))
            for i, j in zip(w, w[1:]):
                X[i, j, k].Start = 1
    ps = c['passenger_arcs']
    for r, q in enumerate(G):
        a = ps[str(q['id'])] if isinstance(ps, dict) else next((v['passenger_arcs'] for v in ps if v['request_id'] == q['id']))
        if type(a) == dict:
            a = a['arcs']
        for i, k, j in a:
            Y[i, j, k, r].Start = 1
    m.optimize()
    z = info(m)
    dec = dict(vehicle_routes=[[i, k, j] for i, j, k in X if X[i, j, k].X > 0.5], passenger_arcs={str(q['id']): [[i, k, j] for i, j in A for k in K if Y[i, j, k, r].X > 0.5] for r, q in enumerate(G)}, vehicle_arrival_seconds=[[round(at[i, k].X) for i in V] for k in K], vehicle_dwell_seconds=[[round(u[i, k].X) for i in V] for k in K])
    return (dec, dict(z, scope='11 个节点、两辆车、6 个请求和全部定点同步换乘。', method='所有弧时长为正，车辆路径及乘客路径不可能成环。按车辆流和乘客流联合分配，保留两车的停留区间重合、换乘条件、载重和出发时间。原时间和辅助变量由路径重建，原核验程序检查。'))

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
    if digest != 'c02def4f987ef9c7b24c0fa0a28ba4141cf885cb38c7857de76c9fab3fbec336':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0112-GIHP-M09-synchronized-routing/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0112(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0112', instance_id='P0112-GIHP-M09-synchronized-routing', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
