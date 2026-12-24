import itertools
import json
import math
import os
import sys
import time
from pathlib import Path

START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
STOP = START + SECONDS - min(3.0, max(0.25, SECONDS * 0.04))
for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[key] = '2'


def main():
    source, destination = map(Path, sys.argv[1:3])
    p = json.loads(source.read_bytes())
    K, R = p['K'], p['R']
    n, m, k3 = len(p['I']), len(R), len(K)
    o, d = p['Y'][0]
    mids = [i for i in range(n) if i not in (o, d)]
    edges = [(i, j) for i in [o] + mids for j in mids + [d] if i != j and (i, j) != (o, d)]
    two = [(o, i, d) for i in mids]
    reserved = [k for k, train in enumerate(K) if train['mode'] == 2]
    T, D, C = p['t6'], p['d2'], p['u4_36']
    big = 36 * p['M']
    h = 2 * p['t5'] / 36
    demand = [36 * q for q in p['q']]
    station = min(36 * cap / a for cap, a in zip(p['u1'], p['a']) if a)
    base = -sum(q * c for q, c in zip(p['q'], p['c5']))
    gain = [(p['p'][r] + p['c5'][r] - 2 * p['c1']) / 36 for r in range(m)]
    times = sorted({0, *p['t1']})
    railcap, ub, unit, wait = [], [], [], []
    for tr in K:
        railcap.append(min(dt * w / a for dt, w, a in zip(tr['t3'], p['w_36'], p['a']) if a))
        ub.append([max(0.0, min(demand[r], big, (p['t7'][r] - tr['t2'] - tr['t4']) / h))
                   if tr['l'][r] and tr['t2'] >= p['t1'][r] else 0.0 for r in range(m)])
        unit.append([g - (tr['c2'] * tr['d1'] / 36 if tr['mode'] == 2 else 0) for g in gain])
        wait.append([p['c6'] * (tr['t2'] - t) for t in p['t1']])

    def arcs(path):
        return zip(path, path[1:])

    def length(path, weights):
        return sum(weights[i][j] for i, j in arcs(path))

    def shortest(weights):
        dist, path, done = {o: 0}, {o: (o,)}, set()
        while True:
            i = min((v for v in dist if v not in done), key=dist.get)
            if i == d:
                return dist[i], path[i]
            done.add(i)
            for a, b in edges:
                if a == i and b not in done and dist[i] + weights[a][b] < dist.get(b, math.inf):
                    dist[b] = dist[i] + weights[a][b]
                    path[b] = path[i] + (b,)

    min_t, empty_path = shortest(T)
    min_d, _ = shortest(D)
    best = -math.inf

    def publish(theta, x, beta, paths):
        nonlocal best
        x = [[0.0 if q < 1e-8 else q for q in row] for row in x]
        delta = [[int(q > 0) for q in row] for row in x]
        gamma = int(any(delta[k3]))
        if not gamma:
            theta = 0
        paths = [path if delta[k3][r] else empty_path for r, path in enumerate(paths)]
        zeta, eta, iota = [], [], []
        for r, path in enumerate(paths):
            if theta + length(path, T) + h * x[k3][r] > p['t7'][r] + 1e-7:
                return
            zeta.append([int(i in path) for i in range(n)])
            eta.append([[0] * n for _ in range(n)])
            iota.append([1] * n)
            for pos, i in enumerate(path, 1):
                iota[-1][i] = pos
            for i, j in arcs(path):
                eta[-1][i][j] = 1
        value = base - p['c3'] * sum(beta) - p['c4'] * gamma
        value += math.fsum(unit[k][r] * x[k][r] - wait[k][r] * delta[k][r]
                           for k in range(k3) for r in range(m))
        value += math.fsum((gain[r] - p['c2ded'] * length(paths[r], D) / 36) * x[k3][r]
                           - p['c6'] * (theta - p['t1'][r]) * delta[k3][r] for r in range(m))
        if value <= best + 1e-5:
            return
        out = {
            'problem_id': 'P0353', 'schema_version': 'benchmark.template.v1',
            'instance_sha256': '28132a414a83444baead29e5f21ba2bbb2df11a613932a4368b96ac425acf59d',
            'objective': value,
            'decisions': {'theta': theta, 'alpha36': x, 'beta': beta, 'delta': delta,
                          'gamma': gamma, 'zeta': zeta, 'eta': eta, 'iota': iota},
        }
        temporary = destination.with_name(destination.name + '.tmp')
        temporary.write_text(json.dumps(out, allow_nan=False) + '\n', encoding='utf-8')
        os.replace(temporary, destination)
        best = value

    publish(0, [[0.0] * m for _ in range(k3 + 1)], [1] * len(reserved), [empty_path] * m)

    # Construct a feasible incumbent before loading the optimizer.
    for beta in itertools.product((1, 2, 3), repeat=len(reserved)):
        residual, room = demand.copy(), station
        fixed = [[0.0] * m for _ in K]
        for k, tr in enumerate(K):
            cap = min(railcap[k], tr['u2_36'] if k not in reserved else 36 * p['u3'] * beta[reserved.index(k)])
            for r in sorted(range(m), key=lambda r: (-unit[k][r], wait[k][r], p['t7'][r])):
                q = min(residual[r], room, cap, ub[k][r])
                if q * unit[k][r] > wait[k][r] and q > 0:
                    fixed[k][r] = q
                    residual[r] -= q
                    room -= q
                    cap -= q
        for theta in times:
            avail = [r for r in range(m) if p['t1'][r] <= theta]
            for order in itertools.permutations(avail):
                paths, qty = [empty_path] * m, [0.0] * m
                free = {(i, j): C[i][j] for i, j in edges}
                left = min(room, 36 * p['u2ded'])
                for r in order:
                    options = []
                    for path in two:
                        q = min(residual[r], left, big, (p['t7'][r] - theta - length(path, T)) / h,
                                *(free[e] for e in arcs(path)))
                        v = q * (gain[r] - p['c2ded'] * length(path, D) / 36)
                        if q > 0 and v > p['c6'] * (theta - p['t1'][r]):
                            options.append((v, q, path))
                    if options:
                        _, q, path = max(options)
                        qty[r], paths[r] = q, path
                        left -= q
                        for e in arcs(path):
                            free[e] -= q
                publish(theta, fixed + [qty], list(beta), paths)

    if time.monotonic() >= STOP:
        return
    try:
        import warnings
        import numpy as np
        from scipy.optimize import Bounds, LinearConstraint, milp
        from scipy.sparse import coo_matrix
    except ImportError:
        return

    def optimize(theta, kind, budget):
        if min(STOP - time.monotonic(), budget) < 0.08:
            return math.inf
        if any(theta + min_t > deadline for deadline in p['t7']):
            return -math.inf
        obj, lo, hi, integral = [], [], [], []
        ri, ci, val, lower, upper = [], [], [], [], []
        scale = 1e6

        def variable(maximum, profit=0, integer=0, minimum=0):
            j = len(obj)
            obj.append(-profit / scale)
            lo.append(minimum)
            hi.append(maximum)
            integral.append(integer)
            return j

        def row(terms, rhs, equality=False):
            for j, a in terms:
                if a:
                    ri.append(len(upper))
                    ci.append(j)
                    val.append(a)
            upper.append(rhs)
            lower.append(rhs if equality else -math.inf)

        b = {k: variable(3, -p['c3'], 1, 1) for k in reserved}
        g = variable(int(any(t <= theta for t in p['t1'])), -p['c4'], 1)
        x, service = {}, {}
        for k in range(k3 + 1):
            for r in range(m):
                if k == k3:
                    cap = min(demand[r], big, (p['t7'][r] - theta - min_t) / h) if theta >= p['t1'][r] else 0
                    profit = gain[r] - (p['c2ded'] * min_d / 36 if kind == 'relax' else 0)
                    waiting = p['c6'] * (theta - p['t1'][r])
                else:
                    limit = 108 * p['u3'] if k in b else K[k]['u2_36']
                    cap = min(ub[k][r], railcap[k], limit)
                    profit, waiting = unit[k][r], wait[k][r]
                if cap <= 0:
                    continue
                x[k, r] = q = variable(cap, profit)
                service[k, r] = s = variable(1, -waiting, 1)
                row([(q, 1), (s, -cap)], 0)
                if k in b or k == k3:
                    row([(s, 1), (g if k == k3 else b[k], -1)], 0)
        row([(j, 1) for j in x.values()], station)
        for r in range(m):
            row([(j, 1) for (k, rr), j in x.items() if rr == r], demand[r])
        for k in range(k3 + 1):
            total = [(j, 1) for (kk, r), j in x.items() if kk == k]
            if k == k3:
                row(total, 36 * p['u2ded'])
            elif k in b:
                row(total, railcap[k])
                row(total + [(b[k], -36 * p['u3'])], 0)
            else:
                row(total, min(railcap[k], K[k]['u2_36']))

        A = [e for e in edges if kind != 'two' or e[0] == o or e[1] == d]
        z, f = {}, {}
        if kind != 'relax':
            for r in range(m):
                q = x.get((k3, r))
                if q is None:
                    continue
                s = service[k3, r]
                for i, j in A:
                    u = min(hi[q], C[i][j])
                    z[r, i, j] = a = variable(1, integer=1)
                    f[r, i, j] = w = variable(u, -p['c2ded'] * D[i][j] / 36)
                    row([(w, 1), (a, -u)], 0)
                    row([(a, 1), (s, -1)], 0)
                for i in range(n):
                    out = [(i, j) for ii, j in A if ii == i]
                    inc = [(j, i) for j, ii in A if ii == i]
                    sign = int(i == o) - int(i == d)
                    row([(z[r, *e], 1) for e in out] + [(z[r, *e], -1) for e in inc]
                        + [(s, -sign)], 0, True)
                    row([(f[r, *e], 1) for e in out] + [(f[r, *e], -1) for e in inc]
                        + [(q, -sign)], 0, True)
                    if i in mids:
                        row([(z[r, *e], 1) for e in inc] + [(s, -1)], 0)
                row([(z[r, i, j], T[i][j]) for i, j in A] + [(q, h)], p['t7'][r] - theta)
            for i, j in A:
                row([(f[r, i, j], 1) for r in range(m) if (r, i, j) in f], C[i][j])

        matrix = coo_matrix((val, (ri, ci)), shape=(len(upper), len(obj))).tocsc()
        limit = min(budget, STOP - time.monotonic())
        if limit < 0.05:
            return math.inf
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore', message='Unrecognized options detected.*')
            res = milp(np.array(obj), integrality=np.array(integral), bounds=Bounds(lo, hi),
                       constraints=LinearConstraint(matrix, lower, upper),
                       options={'time_limit': limit, 'mip_rel_gap': 1e-9, 'threads': 2})
        if res.x is not None:
            quantities = [[max(0.0, float(res.x[x[k, r]])) if (k, r) in x else 0.0
                           for r in range(m)] for k in range(k3 + 1)]
            beta = [int(round(res.x[b[k]])) for k in reserved]
            paths = [empty_path] * m
            valid = True
            for r, q in enumerate(quantities[k3]):
                if q < 1e-8:
                    continue
                if kind == 'relax':
                    valid = False
                    break
                nxt = {i: j for i, j in A if res.x[z[r, i, j]] > 0.5}
                path = [o]
                while path[-1] != d and path[-1] in nxt and nxt[path[-1]] not in path:
                    path.append(nxt[path[-1]])
                if path[-1] != d:
                    valid = False
                    break
                paths[r] = tuple(path)
            if valid:
                publish(theta, quantities, beta, paths)
        dual = getattr(res, 'mip_dual_bound', None)
        if res.status == 2:
            return -math.inf
        return base - scale * dual if dual is not None and math.isfinite(dual) else math.inf

    bounds = {theta: optimize(theta, 'relax', 10) for theta in times}
    for theta in sorted(times, key=bounds.get, reverse=True):
        if bounds[theta] > best + 0.02:
            optimize(theta, 'two', 15)
    unresolved = [theta for theta in sorted(times, key=bounds.get, reverse=True) if bounds[theta] > best + 0.02]
    for i, theta in enumerate(unresolved):
        if bounds[theta] > best + 0.02:
            optimize(theta, 'full', (STOP - time.monotonic()) / (len(unresolved) - i))


if __name__ == '__main__':
    main()
