import gzip
import hashlib
import json
import math
import os
import sys
import time
from collections import deque


def main():
    start = time.monotonic()
    budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = start + max(0.0, budget - min(20.0, max(2.0, budget * 0.02)))
    for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
                'NUMEXPR_NUM_THREADS', 'BLIS_NUM_THREADS'):
        os.environ[key] = '2'

    ip, op = sys.argv[1:3]
    with open(ip, 'rb') as stream:
        raw = stream.read()
    digest = hashlib.sha256(raw).hexdigest()
    data = json.loads(gzip.decompress(raw) if raw.startswith(b'\x1f\x8b') else raw)
    if not isinstance(data.get('legs'), list):
        with gzip.open(os.path.join(os.path.dirname(ip), 'instance.json.gz'), 'rt') as stream:
            data = json.load(stream)

    legs, fleets, paths = data['legs'], data['aircraft'], data['paths']
    n, nf = len(legs), len(fleets)
    dep = [float(l['dep']) for l in legs]
    arr = [float(l['arr']) for l in legs]
    dist = [float(l['dist']) for l in legs]
    original = [l['original'] for l in legs]
    nc = [float(l['noncruise']) for l in legs]
    planned = [dep[i] - arr[i] + nc[i] for i in range(n)]
    turn = float(data['turn_minutes'])
    delay_cap = float(data['delay_cap'])
    delay_price = float(data['delay_price'])
    fuel_price = data['fuel_price'] + data['carbon_price'] * data['kappa']
    seats = [f['seats'] for f in fleets]
    coeff = [f['coeff'] for f in fleets]
    vmin = [dist[i] / legs[i]['base_time'] for i in range(n)]
    vmax = [v * data['upper_speed_factor'] for v in vmin]
    tmin = [dist[i] / vmax[i] for i in range(n)]
    tmax = [dist[i] / vmin[i] for i in range(n)]
    tol = 2e-8

    def records(i, f, v):
        q = 1.0 / v
        u, r = v * v, q * q
        h = r * q
        a, b, c, d = coeff[f]
        return q, u, r, h, dist[i] * (a*u + b*v + c*r + d*h)

    baseline = math.fsum(records(i, original[i], vmin[i])[-1] for i in range(n))
    fuel_cap = baseline + baseline * data['extra_emissions_cap_fraction']
    pairs = [(int(i), int(j), float(c)) for i, j, c in data['swap_pairs']]
    checks = [[i] for i in range(n)]
    for i, j, _ in pairs:
        checks[i].append(j)
        checks[j].append(i)
    chains = [p['legs'] for p in paths]
    first = [original[c[0]] for c in chains]
    last = [p['next_fleet'] for p in paths]
    owner = [0]*n
    position = [0]*n
    nxt = [-1]*n
    next_dep = [0.0]*n
    for k, chain in enumerate(chains):
        for p, i in enumerate(chain):
            owner[i], position[i] = k, p
            if p + 1 < len(chain):
                nxt[i] = chain[p+1]
                next_dep[i] = dep[nxt[i]]
            else:
                next_dep[i] = float(paths[k]['next_dep'])

    def assignments():
        # Each chain has at most one cut, with type fixed at both ends.
        # A swap on two chains without a type change affects only its cost.
        required = {k for k in range(len(chains)) if first[k] != last[k]}
        incident = [[] for _ in chains]
        optional = []
        for e, (i, j, c) in enumerate(pairs):
            a, b = owner[i], owner[j]
            if a == b or last[a] != original[j] or last[b] != original[i]:
                continue
            if any(seats[first[k] if p <= position[u] else last[k]] > seats[original[l]]
                   for k, u in ((a, i), (b, j)) for p, l in enumerate(chains[k])):
                continue
            if a in required or b in required:
                incident[a].append((c, e, b))
                incident[b].append((c, e, a))
            elif c < 0:
                optional.append((c, e, a, b))
        for entries in incident:
            entries.sort()
        optional.sort()
        used, chosen = set(), []

        def emit():
            cut = [len(c) for c in chains]
            for e in chosen:
                i, j, _ = pairs[e]
                cut[owner[i]], cut[owner[j]] = position[i], position[j]
            sel = [first[owner[i]] if position[i] <= cut[owner[i]] else last[owner[i]]
                   for i in range(n)]
            if all(seats[f] <= seats[original[i]] for i, f in enumerate(sel)):
                yield sel, tuple(chosen)

        def add_optional(r):
            while r < len(optional):
                _, e, a, b = optional[r]
                if a not in used and b not in used:
                    break
                r += 1
            if r == len(optional):
                yield from emit()
                return
            used.update((a, b))
            chosen.append(e)
            yield from add_optional(r+1)
            chosen.pop()
            used.difference_update((a, b))
            if time.monotonic() < deadline or not math.isfinite(best):
                yield from add_optional(r+1)

        def visit():
            remaining = required - used
            if not remaining:
                yield from add_optional(0)
                return
            a = min(remaining, key=lambda k: (sum(b not in used for _, _, b in incident[k]), k))
            used.add(a)
            for _, e, b in incident[a]:
                if b in used:
                    continue
                used.add(b)
                chosen.append(e)
                yield from visit()
                chosen.pop()
                used.remove(b)
                if math.isfinite(best) and time.monotonic() >= deadline:
                    break
            used.remove(a)

        yield from visit()

    best = math.inf

    def save(sel, swaps, solution):
        nonlocal best
        if solution is None or solution[0] >= best - 1e-9:
            return
        value, v, t, ell, fuel = solution
        decisions = {}
        names = ('z', 'ell', 'v', 't', 'q', 'U', 'R', 'H', 'B')
        for i, f in enumerate(sel):
            key = f'f_{i}_{i}'
            for g in range(nf):
                row = (1, ell[i], v[i], t[i], *fuel[i]) if g == f else (0,)*9
                for name, x in zip(names, row):
                    decisions[f'{name}[{key},{g}]'] = x
            late = planned[i] + ell[i] + t[i]
            decisions[f'A[{key}]'] = late
            decisions[f'D[{key}]'] = max(0.0, late)
            decisions[f's[{key}]'] = 0
            observed = legs[i]['observed_dep_delay']
            if observed >= data['disruption_threshold_minutes']:
                decisions[f'ell_scalar[{key}]'] = observed
        chosen = set(swaps)
        for e, (i, j, _) in enumerate(pairs):
            decisions[f'x[f_{i}_{i},f_{j}_{j}]'] = int(e in chosen)
            decisions[f'x[f_{j}_{j},f_{i}_{i}]'] = int(e in chosen)
        with open(op + '.tmp', 'w', encoding='utf-8') as stream:
            json.dump({'decisions': decisions, 'instance_sha256': digest, 'objective': value},
                      stream, allow_nan=False, separators=(',', ':'))
        os.replace(op + '.tmp', op)
        best = value

    def optimize(sel, swaps):
        departure_floor = [0.0]*n
        finish_limit = [math.inf]*n
        arc_map = {}
        fixed_ok = True

        def row(i, j, gap):
            nonlocal fixed_ok
            if i < 0:
                if j < 0:
                    fixed_ok = fixed_ok and gap >= -tol
                else:
                    departure_floor[j] = max(departure_floor[j], -gap)
            elif j < 0:
                finish_limit[i] = min(finish_limit[i], gap)
            else:
                arc_map[i, j] = min(arc_map.get((i, j), math.inf), gap)

        for a in range(n):
            j = nxt[a]
            sf = sel[j] if j >= 0 else last[owner[a]]
            nd = next_dep[a]
            for i in checks[a]:
                f = original[i]
                src = i if sel[i] == f else -1
                lhs = nd if sf == f else arr[i] + delay_cap + turn
                rhs = dep[i] + turn + nc[i] if src >= 0 else 0.0
                row(src, j if sf == f else -1, lhs - rhs)
            for f in range(nf):
                if f == original[a]:
                    continue
                src = a if sel[a] == f else -1
                lhs = nd if sf == f else 0.0
                rhs = dep[a] + turn + nc[a] if src >= 0 else 0.0
                row(src, j if sf == f else -1, lhs - rhs)
        if not fixed_ok:
            return

        arcs = [(i, j, g) for (i, j), g in arc_map.items()]
        followers = [[] for _ in range(n)]
        predecessors = [[] for _ in range(n)]
        for i, j, g in arcs:
            followers[i].append((j, g))
            predecessors[j].append((i, g))
        swap_cost = math.fsum(2.0 * pairs[e][2] for e in swaps)

        def earliest(t, floor):
            upper = [min(delay_cap, finish_limit[i]-t[i]) for i in range(n)]
            ell = floor[:]
            if any(ell[i] > upper[i] + tol for i in range(n)):
                return None
            work = deque(range(n))
            active = bytearray(b'\x01')*n
            length = [0]*n
            while work:
                i = work.popleft()
                active[i] = 0
                finish = ell[i] + t[i]
                for j, g in followers[i]:
                    need = finish - g
                    if need <= ell[j] + 1e-11:
                        continue
                    if need > upper[j] + tol:
                        return None
                    new = min(delay_cap, need)
                    if new <= ell[j] + 1e-11:
                        continue
                    ell[j] = new
                    length[j] = length[i] + 1
                    if length[j] >= n:
                        return None
                    if not active[j]:
                        active[j] = 1
                        work.append(j)
            if any(ell[i]+t[i]-ell[j] > g+tol for i, j, g in arcs):
                return None
            return ell

        fastest = earliest(tmin, departure_floor)
        if fastest is None:
            return

        def evaluate(times):
            speed = [min(vmax[i], max(vmin[i], dist[i]/times[i])) for i in range(n)]
            t = [dist[i]/speed[i] for i in range(n)]
            ell = earliest(t, departure_floor)
            if ell is None:
                return None
            fuel = [records(i, f, speed[i]) for i, f in enumerate(sel)]
            amount = math.fsum(r[-1] for r in fuel)
            if amount > fuel_cap + 1e-8:
                return None
            delay = math.fsum(max(0.0, planned[i]+ell[i]+t[i]) for i in range(n))
            value = math.fsum((delay_price*delay, fuel_price*(amount-baseline), swap_cost))
            return value, speed, t, ell, fuel

        local = None

        def accept(sol):
            nonlocal local
            if sol is not None and (local is None or sol[0] < local[0]):
                local = sol
                save(sel, swaps, sol)

        accept(evaluate(tmin))
        scaled = [(coeff[f][0]*dist[i]**3, coeff[f][1]*dist[i]**2,
                   coeff[f][2]/dist[i], coeff[f][3]/dist[i]**2) for i, f in enumerate(sel)]

        def fd(i, t):
            a, b, c, d = scaled[i]
            w = 1.0/t
            return ((a*w+b)*w+(c+d*t)*t*t, -(2*a*w+b)*w*w+(2*c+3*d*t)*t)

        # Backward propagation at maximum speed bounds departure delays in
        # every feasible schedule. Together with the earliest delays it also
        # bounds each cruise duration and identifies redundant timing rows.
        latest = [min(delay_cap, finish_limit[i]-tmin[i]) for i in range(n)]
        work = deque(range(n))
        active = bytearray(b'\x01')*n
        while work:
            j = work.popleft()
            active[j] = 0
            for i, g in predecessors[j]:
                candidate = max(fastest[i], latest[j]+g-tmin[i])
                if candidate < latest[i]-1e-10:
                    latest[i] = candidate
                    if not active[i]:
                        active[i] = 1
                        work.append(i)
        pad = 1e-8
        lb = [max(departure_floor[i], fastest[i]-pad) for i in range(n)]
        ub = [max(lb[i], min(delay_cap, latest[i]+pad)) for i in range(n)]
        hi = [min(tmax[i], finish_limit[i]-lb[i]+pad) for i in range(n)]
        for i, j, g in arcs:
            hi[i] = min(hi[i], g if i == j else g+ub[j]-lb[i]+pad)
        for i in range(n):
            a, b = tmin[i], max(tmin[i], hi[i])
            # Durations beyond the fuel minimum are dominated: shortening
            # them also relaxes every timing constraint and reduces delay.
            if fd(i, a)[1] >= 0.0:
                b = a
            elif fd(i, b)[1] > 0.0:
                for _ in range(48):
                    mid = (a+b)*0.5
                    if fd(i, mid)[1] < 0:
                        a = mid
                    else:
                        b = mid
            hi[i] = b
        accept(evaluate(hi))

        base_fuel = [fd(i, hi[i])[0] for i in range(n)]
        best_case_fuel = math.fsum(base_fuel)
        if best_case_fuel > fuel_cap + 1e-7:
            return
        lower_bound = (fuel_price*(best_case_fuel-baseline) + swap_cost + delay_price *
                       math.fsum(max(0.0, planned[i]+fastest[i]+tmin[i]) for i in range(n)))
        if lower_bound >= best - 1e-7 or time.monotonic() >= deadline:
            return

        try:
            import warnings
            import numpy as np
            from scipy.optimize import OptimizeWarning, linprog
            from scipy.sparse import coo_matrix
        except ImportError:
            if local is None:
                return
            for _ in range(6):
                previous = local[0]
                for i in range(n-1, -1, -1):
                    if time.monotonic() >= deadline:
                        return
                    lo, up = tmin[i], hi[i]
                    if up-lo <= 1e-9:
                        continue
                    times = local[2][:]
                    winner = local
                    for _ in range(21):
                        m, p = lo+0.382*(up-lo), up-0.382*(up-lo)
                        times[i] = m
                        a = evaluate(times)
                        times[i] = p
                        b = evaluate(times)
                        for trial in (a, b):
                            if trial is not None and trial[0] < winner[0]:
                                winner = trial
                        if b is None or (a is not None and a[0] <= b[0]):
                            up = p
                        else:
                            lo = m
                    local = winner
                save(sel, swaps, local)
                if previous-local[0] < 1e-5:
                    break
            return

        # Use duration increments over the fastest schedule so the fuel
        # epigraph row constants remain small. Tangents certify lower bounds;
        # secants provide feasible candidates when the emissions cap binds.
        widths = np.asarray(hi)-np.asarray(tmin)
        costs = np.zeros(4*n)
        costs[2*n:3*n] = delay_price
        costs[3*n:] = fuel_price
        offsets = [b-1e-8 for b in base_fuel]
        offset_sum = math.fsum(offsets)
        constant = fuel_price*(offset_sum-baseline)+swap_cost
        need_cap = math.fsum(max(fd(i, tmin[i])[0], base_fuel[i]) for i in range(n)) > fuel_cap-1e-7
        cap_rhs = fuel_cap-offset_sum
        rr, cc, vv, rhs = [], [], [], []

        def add(terms, bound):
            r = len(rhs)
            rhs.append(bound)
            for c, v in terms:
                if v:
                    rr.append(r)
                    cc.append(c)
                    vv.append(v)

        for i, j, g in arcs:
            if i != j and ub[i]+hi[i] > lb[j]+g-1e-9:
                add(((i, 1), (n+i, 1), (n+j, -1)), g-tmin[i])
        for i in range(n):
            if ub[i]+hi[i] > finish_limit[i]-1e-9:
                add(((i, 1), (n+i, 1)), finish_limit[i]-tmin[i])
            if ub[i]+hi[i]+planned[i] > 0.0:
                add(((i, 1), (n+i, 1), (2*n+i, -1)), -planned[i]-tmin[i])
        if need_cap:
            add(((3*n+i, 1) for i in range(n)), cap_rhs)
        mark = len(rr), len(rhs)
        bounds = list(zip(np.zeros(n), widths)) + list(zip(lb, ub)) + [(0.0, None)]*(2*n)
        knots = [{tmin[i]+k*(hi[i]-tmin[i])*0.25 for k in range(4)} | {hi[i]} for i in range(n)]

        def append_tangent(i, t):
            b, m = fd(i, t)
            add(((i, m), (3*n+i, -1)), offsets[i]-b+m*(t-tmin[i]))

        def run_lp(row, col, values, upper):
            remaining = deadline-time.monotonic()
            if remaining < 0.25:
                return None
            mat = coo_matrix((values, (row, col)), shape=(len(upper), 4*n)).tocsc()
            with warnings.catch_warnings():
                warnings.simplefilter('ignore', OptimizeWarning)
                return linprog(costs, A_ub=mat, b_ub=np.asarray(upper), bounds=bounds,
                               method='highs', options={'threads': 2, 'time_limit': max(0.1, remaining-0.1),
                               'primal_feasibility_tolerance': 1e-9,
                               'dual_feasibility_tolerance': 1e-9})

        def inner():
            nz, nr = mark
            r, c, v, u = rr[:nz], cc[:nz], vv[:nz], rhs[:nr]
            for i, points in enumerate(knots):
                ordered = sorted(points)
                if len(ordered) == 1:
                    ordered.append(ordered[0])
                for a, b in zip(ordered, ordered[1:]):
                    fa, da = fd(i, a)
                    slope = (fd(i, b)[0]-fa)/(b-a) if b-a > 1e-9 else da
                    k = len(u)
                    r.extend((k, k))
                    c.extend((i, 3*n+i))
                    v.extend((slope, -1.0))
                    u.append(offsets[i]-fa+slope*(a-tmin[i]))
            result = run_lp(r, c, v, u)
            if result is not None and result.x is not None:
                times = np.minimum(hi, np.maximum(tmin, np.asarray(tmin)+result.x[:n]))
                accept(evaluate(times))

        for i, points in enumerate(knots):
            for t in sorted(points):
                append_tangent(i, t)
        for iteration in range(48):
            result = run_lp(rr, cc, vv, rhs)
            if result is None or result.x is None:
                break
            t = np.minimum(hi, np.maximum(tmin, np.asarray(tmin)+result.x[:n]))
            actual = evaluate(t)
            accept(actual)
            if actual is None and local is not None:
                reference = local[2]
                for w in (1e-8, 1e-6, 1e-4, 0.001, 0.01, 0.1, 0.5):
                    sol = evaluate([(1-w)*t[i]+w*reference[i] for i in range(n)])
                    if sol is not None:
                        accept(sol)
                        break
            if result.success and result.fun+constant >= best-2e-6:
                break
            count = 0
            for i, x in enumerate(t):
                error = fd(i, x)[0]-offsets[i]-result.x[3*n+i]
                if error > 2e-10 and x not in knots[i]:
                    knots[i].add(float(x))
                    append_tangent(i, x)
                    count += 1
            if need_cap and actual is None and (iteration % 3 == 0 or not count):
                inner()
            if not count:
                break

    for sel, swaps in assignments():
        optimize(sel, swaps)
        if math.isfinite(best) and time.monotonic() >= deadline:
            break
    if not math.isfinite(best):
        raise RuntimeError('No feasible schedule was found')


if __name__ == '__main__':
    main()
