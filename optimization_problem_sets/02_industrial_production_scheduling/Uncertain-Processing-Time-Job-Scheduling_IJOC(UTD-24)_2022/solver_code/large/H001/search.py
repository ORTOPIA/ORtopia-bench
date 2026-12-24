import numpy as np
from functools import lru_cache
from itertools import combinations, permutations

def verify(d, a, s):
    starts = s['starts']
    x = s['assignment']
    beta = s['beta']
    t = a['processing']
    sc, m, n = t.shape
    if np.any((x < 0) | (x >= m)) or np.any((starts < a['release']) | (starts > d['last_start'])):
        return dict(passed=False, objective=0.0)
    jobs = np.arange(n)
    ends = starts + t[:, x, jobs]
    actual = ends.max(axis=1)
    ok = bool(np.all(beta >= actual - 1e-05))
    for i in range(m):
        chosen = np.flatnonzero(x == i)
        if not len(chosen):
            continue
        occ = np.zeros((sc, d['last_start'] + int(t.max()) + 1), dtype='i4')
        rows = np.arange(sc)[:, None]
        weights = a['use'][i, chosen]
        np.add.at(occ, (rows, starts[:, chosen]), weights)
        np.add.at(occ, (rows, ends[:, chosen]), -weights)
        if np.any(occ.cumsum(axis=1) > a['capacity'][i]):
            ok = False
    return dict(passed=ok, objective=float(beta @ a['probability']), expected_actual_makespan=float(actual @ a['probability']))

def solve(d, a):
    R = a['release']
    T = a['processing']
    U = a['use']
    C = a['capacity']
    P = a['probability']
    S, M, N = T.shape
    rank = np.argsort(-R)

    def expected(x):
        return float(x @ P)

    @lru_cache(None)
    def jobs(mask):
        return tuple((i for i in range(N) if mask >> i & 1))

    @lru_cache(None)
    def machine(i, mask):
        if mask == 0:
            return np.zeros(S, 'i2')
        members = jobs(mask)
        lb = np.zeros(S, 'i2')
        for j in members:
            submask = mask ^ 1 << j
            np.maximum(lb, machine(i, submask), out=lb)
        early = min((R[j] for j in members))
        load = np.sum(T[:, i, members] * U[i, list(members)], axis=1, dtype='i2')
        cap = int(C[i])
        np.maximum(lb, early + (load + cap - 1) // cap, out=lb)
        if all((U[i, x] + U[i, y] > cap for x, y in combinations(members, 2))):
            np.maximum(lb, early + np.sum(T[:, i, members], axis=1, dtype='i2'), out=lb)
        return lb

    def profile(masks):
        return np.maximum.reduce([machine(i, bits) for i, bits in enumerate(masks)])

    def alter(masks, i, j):
        return masks[:i] + (masks[i] | 1 << j,) + masks[i + 1:]

    def greedy():
        masks = (0,) * M
        for j in rank:
            choices = [alter(masks, i, int(j)) for i in range(M)]
            masks = min(choices, key=lambda b: (expected(profile(b)), max(map(int.bit_count, b))))
        return masks

    def make_schedule(masks):
        x = np.zeros(N, 'i2')
        st = np.zeros((S, N), 'i2')
        sr = np.arange(S)
        for i, bits in enumerate(masks):
            occ = np.zeros((S, 80), 'i2')
            for j in sorted(jobs(bits), key=lambda k: R[k]):
                x[j] = i
                pos = np.maximum(R[j], st.max(axis=1) * 0)
                valid = occ + U[i, j] <= C[i]
                index = np.arange(valid.shape[1])
                if 'prev' in locals() and prev[0] == i:
                    pos = np.maximum(pos, prev[1])
                start = (valid & (index[None, :] >= pos[:, None])).argmax(axis=1)
                st[:, j] = start
                end = start + T[:, i, j]
                prev = (i, start)
                occ += ((index >= start[:, None]) & (index < end[:, None])) * int(U[i, j])
        beta = (st + T[:, x, np.arange(N)]).max(axis=1)
        return dict(assignment=x, starts=st, beta=beta)

    def score(s):
        z = verify(d, a, s)
        return z['objective'] if z['passed'] else np.inf
    init = greedy()
    sol = make_schedule(init)
    opt = score(sol)
    best = init
    nodes = [0] * (N + 1)
    cut = [0] * (N + 1)
    leaves = []
    frontier = np.inf

    def visit(k, b):
        nonlocal best, opt, sol, frontier
        nodes[k] += 1
        lower = expected(profile(b))
        if lower >= opt:
            frontier = min(frontier, lower)
            cut[k] += 1
            return
        if k == N:
            s = make_schedule(b)
            candidate = score(s)
            if candidate < opt:
                best = b
                opt = candidate
                sol = s
            leaves.append((lower, b))
            return
        for child in sorted([alter(b, i, int(rank[k])) for i in range(M)], key=lambda x: expected(profile(x))):
            visit(k + 1, child)
    visit(0, (0,) * M)
    keep = [(v, b) for v, b in leaves if v < opt]

    @lru_cache(None)
    def exact(i, bits):
        best_end = np.full(S, 32767, 'i2')
        best_start = np.zeros((S, N), 'i2')
        for order in permutations(jobs(bits)):
            begin = np.zeros((S, N), 'i2')
            end = np.zeros((S, len(order)), 'i2')
            last = np.zeros(S, 'i2')
            for j, x in enumerate(order):
                start = np.maximum(last, int(R[x]))
                if j:
                    while True:
                        active = end[:, :j] > start[:, None]
                        bad = active @ U[i, list(order[:j])] + U[i, x] > C[i]
                        if not np.any(bad):
                            break
                        start[bad] = np.where(active[bad], end[bad, :j], 32767).min(axis=1)
                begin[:, x] = start
                end[:, j] = start + T[:, i, x]
                last = start
            finish = end.max(axis=1, initial=0)
            use = (last <= d['last_start']) & (finish < best_end)
            best_end[use] = finish[use]
            best_start[use] = begin[use]
        return (best_end, best_start)
    for v, b in sorted(keep):
        rec = [exact(i, q) for i, q in enumerate(b)]
        beta = np.maximum.reduce([z[0] for z in rec])
        assert beta.max() < 32767
        assignment = np.empty(N, 'i2')
        for i, jset in enumerate(b):
            assignment[list(jobs(jset))] = i
        s = dict(assignment=assignment, starts=sum((z[1] for z in rec)), beta=beta)
        z = score(s)
        assert np.isfinite(z) and z >= v
        if z < opt:
            best = b
            opt = z
            sol = s
    lo = min(frontier, opt)
    assert lo == opt and sum((c * 4 ** (N - k) for k, c in enumerate(cut))) + len(leaves) == M ** N
    return (sol, opt)
