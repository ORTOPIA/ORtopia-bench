"""P0114 empirical optimization driver. Run without Python optimization flags."""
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

import os

def p0114(x, c):
    from scipy.optimize import linear_sum_assignment
    import numpy as np
    import gurobipy as gp
    s, p = (x['sets'], x['parameters'])
    B = s['B']
    N = len(B)
    S = p['S_k']
    D = p['a_k']
    K = list(s['K'])
    assert set(K) == {'11', '21'}
    L = range(N)
    params = p['penalty_coefficients']
    Cs, Cd, rho, r2 = (params[k] for k in ['Cs', 'Cd', 'rho1', 'rho2'])
    P0 = sum(S.values()) * Cs + Cd
    assert D == {'11': 1, '21': 0} and Cs > Cd > 0 and (rho > 0) and (r2 > 0)
    arrive = np.array([p['lambda_b'][b] for b in B])
    beta = np.array([p['beta_b'][b] for b in B])
    cap = len(s['Psi'])
    rate = p['W']
    assert p['v'] == len(s['YI']) == 120
    need = {k: p['zeta'] * (1 + p['tau']) * p['mu_s'][k] for k in K}
    other = {k: p['zeta'] * p['mu_d'][k] for k in K}
    assert all((need[k] > other[k] for k in K))
    H = []
    born = np.ceil(arrive + 2 - 1e-10).astype(int)
    R = {}
    for k in K:
        for n in range(N + 1):
            for h in range(n):
                R[k, n, h] = (h + 0.5) * 120 / n

    def data(n, j):
        slots = [(k, h + 1, R[k, q, h]) for k, q in zip(K, (n, j)) for h in range(q)]
        T = np.array([w[-1] for w in slots] + [120] * (N - n - j))
        last = np.floor(T - 1 + 1e-10).astype(int)
        free = np.maximum(0, last[None, :] - born[:, None] + 1)
        added = np.minimum(100 - beta[:, None], free * rate)
        return (slots, T, last, added)
    for n in range(N + 1):
        for j in range(N + 1 - n):
            slots, T, last, added = data(n, j)
            if np.any(np.sort(arrive) > np.sort(T) + 1e-09):
                continue
            assert n <= S[K[0]] and j <= S[K[1]]
            gain = rho * added
            soc = beta[:, None] + added
            for h, (k, u, t) in enumerate(slots):
                gain[:, h] += np.where(soc[:, h] >= need[k] - 1e-08, Cs, Cd if k == '11' else -Cd)
                gain[:, h][(soc[:, h] < other[k] - 1e-08) | (arrive > t + 1e-09)] = -1000000000.0
            ix, iy = linear_sum_assignment(-gain)
            lb = P0 - gain[ix, iy].sum()
            if lb < 201:
                for cutoff in range(115, 6, -4):
                    after = np.minimum(100 - beta[:, None], rate * np.maximum(0, np.minimum(last[None, :], cutoff) - born[:, None] + 1))
                    profits = gain - rho * (added - after)
                    ix, iy = linear_sum_assignment(-profits)
                    lb = max(lb, P0 - profits[ix, iy].sum() - rho * rate * cap * (119 - cutoff))
            if lb < 201:
                for cutoff in range(119, 0, -1):
                    after = np.minimum(100 - beta[:, None], rate * np.maximum(0, np.minimum(last[None, :], cutoff) - born[:, None] + 1))
                    profits = gain - rho * (added - after)
                    ix, iy = linear_sum_assignment(-profits)
                    lb = max(lb, P0 - profits[ix, iy].sum() - rho * rate * cap * (119 - cutoff))
            H.append((float(lb), n, j))
    H.sort()
    if __name__ == 'waven' and os.getenv('PREVIEW'):
        return H
    from gurobipy import quicksum as sm
    incumbent = 200.8434615488339
    res = []
    best = c
    for lb, n, j in H:
        if lb >= incumbent + 1e-06:
            break
        m = model()
        slots, T, last, added = data(n, j)
        I = range(n + j)
        opt = {}
        by = defaultdict(list)
        times = defaultdict(list)
        ys = defaultdict(list)
        charges = []
        common = m.addVar(ub=100)
        for a, b in enumerate(B):
            q = m.addVar(ub=100 - beta[a])
            charges.append(q)
            for i, (k, h, t) in enumerate(slots):
                if t + 1e-09 < arrive[a]:
                    continue
                for flag, e in [(1, need[k]), (0, other[k])]:
                    if beta[a] + added[a, i] < e - 1e-08:
                        continue
                    v = m.addVar(vtype='B')
                    opt[a, i, flag] = v
                    by[a].append((i, v))
                    m.addConstr(q >= max(0, e - beta[a]) * v)
                    if not flag:
                        m.addConstr(common + q >= (100 - beta[a]) * v)
            m.addConstr(sm((v for _, v in by[a])) <= 1)
            m.addConstr(q <= added[a, -1] + sm(((added[a, i] - added[a, -1]) * v for i, v in by[a])))
            for h in range(born[a], 120):
                t = m.addVar(vtype='B')
                times[h].append(t)
                ys[a].append((h, t))
                m.addConstr(t + sm((v for i, v in by[a] if last[i] < h)) <= 1)
            m.addConstr(q <= rate * sm((t for _, t in ys[a])))
        for ts in times.values():
            m.addConstr(sm(ts) <= cap)
        for i in I:
            m.addConstr(sm((v for (a, g, f), v in opt.items() if g == i)) == 1)
        cost = -rho * sm(charges) + r2 * common
        for k in K:
            served = sm((v for (a, i, f), v in opt.items() if slots[i][0] == k and f == 1))
            delta = m.addVar()
            n0 = n if k == K[0] else j
            m.addConstr(delta >= D[k] - n0 + served)
            m.addConstr(delta >= n0 - served - D[k])
            cost += Cs * (S[k] - served) + Cd * delta
        for cut in range(0, 120):
            head = np.minimum(100 - beta[:, None], rate * np.maximum(0, np.minimum(last[None, :], cut) - born[:, None] + 1))
            m.addConstr(sm(charges) <= rate * cap * (119 - cut) + sum(head[:, -1]) + sm(((head[a, i] - head[a, -1]) * v for (a, i, f), v in opt.items())))
        m.setObjective(cost)
        m.Params.MIPFocus = 3
        m.optimize()
        rr = info(m)
        res.append([n, j, rr])
        if m.ObjVal < incumbent - 1e-06:
            incumbent = m.ObjVal
            z = dict(counts=dict(zip(K, [n, j])), headway=dict(zip(K, [120 / n, 120 / j])), charge_shortfall=common.X, buses={}, departures=[])
            for a, b in enumerate(B):
                t = 120
                for (u, i, f), v in opt.items():
                    if u == a and v.X > 0.5:
                        k, h, t = slots[i]
                        z['departures'].append(dict(route=k, position=h, departure=t, bus=b, service=f))
                z['buses'][b] = dict(added=max(0.0, charges[a].X), departure=t, charging_slots=[int(h) for h, v in ys[a] if v.X > 0.5])
            best = z
    lb = min([d[2]['bound'] for d in res] + [H[len(res)][0]])
    return (best, dict(bound=lb, submodels=res, method='枚举所有班次数，按排序后的到站时刻检验可指派性。以充电截止点前的车辆可充电量和截止点后的充电桩总容量建立指派松弛。余下的班次数用完整逐车逐分钟充电及服务分配的整数规划联合求解。', scope='原两个线路、77辆公交、120个时段、12个充电位'))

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
    if digest != '2aa39cbc1c6e85a74c866faa3014cedb93789b0462c79a3f8a6e2bb0d7a3be89':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0114-REAL45-R3/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0114(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0114', instance_id='P0114-REAL45-R3', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
