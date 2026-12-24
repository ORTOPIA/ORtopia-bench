import itertools
import json
import math
import os
import random
import sys
import time
import warnings
from fractions import Fraction


SHA = '1922f2f43572d7a98f99567e43c27ce5b96319aa8ac4fb5373abd1a20064d041'


def main():
    began = time.monotonic()
    try:
        seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    except KeyError:
        seconds = 3599
    stop = began + max(0.0, seconds - max(0.75, min(10.0, seconds * 0.015)))
    for name in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
                 'NUMEXPR_NUM_THREADS', 'BLIS_NUM_THREADS'):
        os.environ[name] = '1'
    with open(sys.argv[1], encoding='utf-8') as stream:
        d = json.load(stream)
    dest = sys.argv[2]
    durations = d['durations']
    ns, n = len(durations), len(d['services'])
    na, nr = len(d['providers']), len(d['rooms'])
    T, M = d['T'], d['M']
    ar, rr = d['ar'], d['rr']
    starts, ends, regular = d['start'], d['end'], d['regular']
    ia, oa = d['idle_a'], d['over_a']
    ir, ore = d['idle_r'], d['over_r']
    ww = d['wait']
    mass = ns * (1 - Fraction(str(d['gamma'])))
    tail_count = math.ceil(mass)
    last_weight = float(mass - tail_count + 1)
    inv_mass = 1.0 / float(mass)
    I, A, R = range(n), range(na), range(nr)
    teams = [tuple(a for a in ar[i] if regular[a] or d['call'][a]) for i in I]
    pairs = list(itertools.combinations(I, 2))
    floor = [max([0] + [starts[a] - M for a in ar[i]]) for i in I]

    # Any earliest schedule constructed here finishes by this bound, even
    # with all cases on one chain. This verifies that the reduced limits
    # omitted in the fast evaluator are redundant on this instance.
    finish_cap = T + max(map(sum, durations))
    assert finish_cap <= M
    assert all(0 <= s <= T for s in starts)
    assert min(ends) + M >= finish_cap

    def releases(team):
        return [max(floor[i], starts[team[i]]) for i in I]

    def flags(team, room):
        y = [int(not regular[a] and a in team) for a in A]
        v = [int(r in room) for r in R]
        return y, v

    def fixed_charge(y, v):
        return (sum(d['fa'][a] * y[a] for a in A) +
                sum(d['fr'][r] * v[r] for r in R))

    def graph(team, room, order):
        pred = [[] for _ in I]
        for k, j in enumerate(order):
            for i in order[:k]:
                if team[i] == team[j] or room[i] == room[j]:
                    pred[j].append(i)
        return tuple(tuple(p) for p in pred)

    best = math.inf

    def record(team, room, order, times, pred=None):
        nonlocal best
        times = [max(l, min(T, float(s))) for l, s in zip(releases(team), times)]
        if pred is None:
            pred = graph(team, room, order)
        y, v = flags(team, room)
        x = [[int(team[i] == a) for a in A] for i in I]
        z = [[int(room[i] == r) for r in R] for i in I]
        u = [[0] * n for _ in I]
        ancestors = [set() for _ in I]
        for j in order:
            for i in pred[j]:
                ancestors[j].add(i)
                ancestors[j].update(ancestors[i])
            for i in ancestors[j]:
                u[i][j] = 1
        qs, ws, aos, ros, ags, rgs, losses = [], [], [], [], [], [], []
        for dur in durations:
            q = times[:]
            for j in order:
                for i in pred[j]:
                    q[j] = max(q[j], q[i] + dur[i])
            finish = [q[i] + dur[i] for i in I]
            aot, rot = [0.0] * na, [0.0] * nr
            al, rl = [0] * na, [0] * nr
            for i in I:
                al[team[i]] += dur[i]
                rl[room[i]] += dur[i]
                for a in ar[i]:
                    aot[a] = max(aot[a], finish[i] - ends[a] - M * (1 - x[i][a] + y[a]))
                for r in rr[i]:
                    rot[r] = max(rot[r], finish[i] - T - M * (1 - z[i][r]))
            ag = [max(0.0, regular[a] * (ends[a] - starts[a] - al[a]) + aot[a]) for a in A]
            rg = [max(0.0, T * v[r] - rl[r] + rot[r]) for r in R]
            w = [q[i] - times[i] for i in I]
            loss = (sum(ia[a] * ag[a] + oa[a] * aot[a] for a in A) +
                    sum(ir[r] * rg[r] + ore[r] * rot[r] for r in R) +
                    sum(ww[i] * w[i] for i in I))
            qs.append(q)
            ws.append(w)
            aos.append(aot)
            ros.append(rot)
            ags.append(ag)
            rgs.append(rg)
            losses.append(loss)
        tau = sorted(losses, reverse=True)[tail_count - 1]
        eta = [max(0.0, loss - tau) for loss in losses]
        objective = fixed_charge(y, v) + tau + math.fsum(eta) * inv_mass
        if objective < best - 1e-8:
            best = objective
            alpha = [[[u[i][j] * x[i][a] * x[j][a] for a in A] for j in I] for i in I]
            beta = [[[u[i][j] * z[i][r] * z[j][r] for r in R] for j in I] for i in I]
            result = {
                'problem_id': d['topic'], 'schema_version': 'benchmark.template.v1',
                'instance_sha256': SHA, 'objective': objective,
                'decisions': {
                    'team': list(team), 'room': list(room), 'times': times,
                    'order': list(order), 'x': x, 'z': z, 'y': y, 'v': v,
                    'u': u, 'alpha': alpha, 'beta': beta,
                    'q': qs, 'w': ws, 'o_a': aos, 'o_r': ros, 'g_a': ags,
                    'g_r': rgs, 'tau': tau, 'eta': eta, 'loss': losses,
                    'indexing': {
                        'base': 0, 'time_unit': 'minute',
                        'order': 'topological surgery permutation; u gives precedence',
                        'x': ['surgery', 'provider'], 'z': ['surgery', 'room'],
                        'u': ['before', 'after'],
                        'alpha': ['before', 'after', 'provider'],
                        'beta': ['before', 'after', 'room'],
                        'q,w': ['scenario', 'surgery'],
                        'o_a,g_a': ['scenario', 'provider'],
                        'o_r,g_r': ['scenario', 'room']
                    }
                }
            }
            tmp = dest + '.tmp'
            with open(tmp, 'w', encoding='utf-8') as stream:
                json.dump(result, stream, separators=(',', ':'), allow_nan=False)
            os.replace(tmp, dest)
        return qs

    # Save a feasible solution before loading numerical libraries.
    team0 = tuple(min(t, key=lambda a: (not regular[a], starts[a])) for t in teams)
    room0 = tuple(min(r, key=lambda j: d['fr'][j]) for r in rr)
    order0 = tuple(I)
    record(team0, room0, order0, releases(team0))

    try:
        import numpy as np
        from scipy.optimize import OptimizeWarning, linprog
    except ImportError:
        rng = random.Random(87)
        while time.monotonic() < stop - 0.04:
            a = tuple(rng.choice(t) for t in teams)
            r = tuple(rng.choice(t) for t in rr)
            p = tuple(rng.sample(list(I), n))
            low = releases(a)
            pred = graph(a, r, p)
            q = record(a, r, p, low, pred)
            mid = [sorted(row[i] for row in q)[ns // 2] for i in I]
            record(a, r, p, mid, pred)
        return
    warnings.filterwarnings('ignore', category=OptimizeWarning)
    D = np.asarray(durations, dtype=float)
    W = np.asarray(ww, dtype=float)
    rows = np.arange(ns)

    # Only the occupied-room partition matters when operating rates agree.
    # Keep the cheapest eligible room labeling of each such partition.
    room_options = {}
    identical = len(set(ir)) == len(set(ore)) == 1
    for r in itertools.product(*rr):
        key = tuple(r.index(a) for a in r) if identical else r
        fee = sum(d['fr'][j] for j in set(r))
        if key not in room_options or fee < room_options[key][0]:
            room_options[key] = (fee, r)

    permutations = []
    for p in itertools.permutations(I):
        pos = [p.index(i) for i in I]
        bits = sum(1 << k for k, (i, j) in enumerate(pairs) if pos[i] < pos[j])
        permutations.append((p, bits))
    graphs = {}

    def orientations(mask):
        if mask in graphs:
            return graphs[mask]
        items = []
        seen = set()
        for p, bits in permutations:
            pattern = mask & bits
            if pattern in seen:
                continue
            seen.add(pattern)
            pred = [[] for _ in I]
            for k, (i, j) in enumerate(pairs):
                if (mask >> k) & 1:
                    if (pattern >> k) & 1:
                        pred[j].append(i)
                    else:
                        pred[i].append(j)
            items.append((p, tuple(tuple(pred[j]) for j in I)))
        graphs[mask] = items
        return items

    def make_context(a, r):
        y, v = flags(a, r)
        extra = fixed_charge(y, v)
        resources = []
        for j in A:
            idx = [i for i in I if a[i] == j]
            base = regular[j] * (ends[j] - starts[j])
            if idx and not y[j]:
                b = base - regular[j] * D[:, idx].sum(axis=1)
                resources.append((idx, ends[j], b, ia[j], oa[j]))
            else:
                extra += base * ia[j]
        for j in R:
            idx = [i for i in I if r[i] == j]
            if idx:
                resources.append((idx, T, T - D[:, idx].sum(axis=1), ir[j], ore[j]))
        return extra, resources, np.asarray(releases(a), dtype=float)

    def propagate(s, p, pred, origins=False):
        q = np.broadcast_to(s, (ns, n)).copy()
        if origins:
            src = np.broadcast_to(np.arange(n), (ns, n)).copy()
            for j in p:
                for i in pred[j]:
                    val = q[:, i] + D[:, i]
                    take = val > q[:, j]
                    q[take, j] = val[take]
                    src[take, j] = src[take, i]
            return q, src
        for j in p:
            for i in pred[j]:
                np.maximum(q[:, j], q[:, i] + D[:, i], out=q[:, j])
        return q

    def bound(context, q):
        extra, resources, _ = context
        c = q + D
        loss = np.maximum(q - T, 0.0) @ W
        for idx, end, base, idle, over in resources:
            overtime = np.maximum(c[:, idx].max(axis=1) - end, 0.0)
            loss += over * overtime + idle * np.maximum(base + overtime, 0.0)
        top = np.partition(loss, ns - tail_count)[ns - tail_count:]
        answer = extra + (top.sum() - (1.0 - last_weight) * top[0]) * inv_mass
        return float(answer)

    def cut(context, p, pred, s):
        extra, resources, _ = context
        q, src = propagate(s, p, pred, True)
        c = q + D
        loss = (q - s) @ W
        slopes = []
        for idx, end, base, idle, over in resources:
            choices = c[:, idx]
            loc = choices.argmax(axis=1)
            raw = choices[rows, loc] - end
            ot = np.maximum(raw, 0.0)
            remaining = base + ot
            loss += ot * over + np.maximum(remaining, 0.0) * idle
            slopes.append((src[rows, np.asarray(idx)[loc]],
                           (raw > 0.0) * (over + idle * (remaining > 0.0))))
        worst = np.argsort(loss)[-tail_count:]
        w = np.full(tail_count, inv_mass)
        w[0] *= last_weight
        val = float(extra + w @ loss[worst])
        grad = np.bincount(src[worst].ravel(), (w[:, None] * W).ravel(), minlength=n) - W
        for origin, slope in slopes:
            grad += np.bincount(origin[worst], w * slope[worst], minlength=n)
        return val, grad

    obj_vector = np.r_[np.zeros(n), 1.0]

    def solve_pattern(a, r, context, p, pred, lower, limit, initial=None):
        if lower >= best - 1e-7 or time.monotonic() >= stop:
            return True, lower, None
        e = propagate(context[2], p, pred)
        # Raising any planned start below this minimum cannot delay the
        # earliest recourse in any scenario, and can only reduce waiting.
        lo = np.minimum(e.min(axis=0), T)
        hi = np.full(n, float(T))
        lhs, rhs = [], []
        local_best, local_s = math.inf, None

        def sample(s):
            nonlocal local_best, local_s
            val, grad = cut(context, p, pred, s)
            lhs.append(np.r_[grad, -1.0])
            rhs.append(float(grad @ s - val))
            if val < local_best:
                local_best, local_s = val, s.copy()
                if val < best - 1e-7:
                    record(a, r, p, s, pred)

        if initial is not None:
            sample(np.clip(initial, lo, hi))
        sample(np.clip(np.median(e, axis=0), lo, hi))
        sample(lo)
        for iteration in range(limit):
            remain = stop - time.monotonic()
            if remain <= 0.12:
                break
            if lower >= min(best, local_best) - 1e-7:
                return True, lower, local_s
            lp = linprog(obj_vector, A_ub=lhs, b_ub=rhs,
                         bounds=list(zip(lo, hi)) + [(lower - 1e-8, None)],
                         method='highs-ds', options={
                             'threads': 1, 'time_limit': min(2.0, remain * 0.8),
                             'primal_feasibility_tolerance': 1e-8,
                             'dual_feasibility_tolerance': 1e-8})
            if not lp.success:
                break
            lower = max(lower, float(lp.fun) - 5e-8)
            if lower >= min(best, local_best) - 1e-7:
                return True, lower, local_s
            sample(np.clip(lp.x[:n], lo, hi))
        return False, lower, local_s

    # Find useful incumbents before enumerating the full set.
    rng = random.Random(87)
    warm = []
    for iteration in range(110):
        if time.monotonic() >= stop:
            return
        a = tuple(rng.choice(t) for t in teams)
        r = tuple(rng.choice(t) for t in rr)
        p = tuple(rng.sample(list(I), n))
        pred = graph(a, r, p)
        ctx = make_context(a, r)
        e = propagate(ctx[2], p, pred)
        lower = bound(ctx, e)
        if lower >= best:
            continue
        mid = np.minimum(T, np.median(e, axis=0))
        val, _ = cut(ctx, p, pred, mid)
        if val < best - 1e-7:
            record(a, r, p, mid, pred)
        warm.append((val, lower, a, r, p, pred, mid))
    warm.sort(key=lambda item: item[0])
    for _, lower, a, r, p, pred, mid in warm[:10]:
        if time.monotonic() >= stop:
            return
        solve_pattern(a, r, make_context(a, r), p, pred, lower, 35, mid)

    assignments = []
    for a in itertools.product(*teams):
        ach = sum(d['fa'][j] for j in set(a) if not regular[j])
        amask = sum(1 << k for k, (i, j) in enumerate(pairs) if a[i] == a[j])
        for fee, r in room_options.values():
            rmask = sum(1 << k for k, (i, j) in enumerate(pairs) if r[i] == r[j])
            assignments.append((ach + fee, a, r, amask | rmask))
    assignments.sort()
    cache = {}
    pending = []
    scan_end = min(stop, time.monotonic() + max(0.0, (stop - time.monotonic()) * 0.40))
    for index, (_, a, r, mask) in enumerate(assignments):
        if time.monotonic() >= scan_end:
            break
        ctx = make_context(a, r)
        options = orientations(mask)
        alive = False
        for k, (p, pred) in enumerate(options):
            lower = bound(ctx, propagate(ctx[2], p, pred))
            if lower < best - 1e-7:
                pending.append((lower, index, k))
                alive = True
        if alive:
            cache[index] = ctx
    pending.sort()
    unresolved = []
    for lower, index, k in pending:
        if time.monotonic() >= stop or lower >= best - 1e-7:
            break
        _, a, r, mask = assignments[index]
        p, pred = graphs[mask][k]
        done, lower, hint = solve_pattern(a, r, cache[index], p, pred, lower, 45)
        if not done and lower < best - 1e-7:
            unresolved.append((lower, index, k, hint))
    unresolved.sort(key=lambda item: item[:3])
    for lower, index, k, hint in unresolved:
        if time.monotonic() >= stop or lower >= best - 1e-7:
            break
        _, a, r, mask = assignments[index]
        p, pred = graphs[mask][k]
        solve_pattern(a, r, cache[index], p, pred, lower, 240, hint)


if __name__ == '__main__':
    main()
