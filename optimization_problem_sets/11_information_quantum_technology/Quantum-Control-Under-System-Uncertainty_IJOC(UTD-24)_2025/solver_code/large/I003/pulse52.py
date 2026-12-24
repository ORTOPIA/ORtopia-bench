import hashlib, json, math
from fractions import Fraction as F
import numpy as np
DIGEST = '3a1caccb92ddcd1a5ff1b8b3eab656e491ededb5bfd93821e618297b6165d295'
SCALE = 10 ** 13

def facts(raw):
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    d = json.loads(raw, parse_float=F)
    n = d['T']
    dt = d['Delta_t']
    axes = [d['H^(j)']['1'][0][1]['real'], d['H^(j)']['2'][1][0]['imag'], d['H^(0)'][0][0]['real']]
    A = [[n * dt * (1 + e) * a for e, a in zip(row, axes)] for row in d['pulse_grid']['scenario_offsets']]
    t = [F(x) * (1 - F(1, 10 ** 14)) for x in ['-0.9802062800885', '0.15234816008940985', '0.08345557337885926', '-0.094978175727072595']]
    assert sum((x * x for x in t)) <= 1
    w, x, y, z = t
    approx = [[(w, -z), (-y, -x)], [(y, -x), (w, z)]]
    err = sum(((c['real'] - a) ** 2 + (c['imag'] - b) ** 2 for r, s in zip(d['X_targ'], approx) for c, (a, b) in zip(r, s)))
    assert err <= 2 * F(1, 10 ** 13) ** 2
    assert max((sum((x * x for x in row)) for row in A)) <= 25
    assert all((0 < y <= F(22, 10) for x, y, z in A))
    assert all((x >= y for x, y, z in A))
    a = max((x * x + z * z for x, y, z in A)) / (2 * n)
    b = max((y * y for x, y, z in A)) / (2 * n * n)
    assert 0 < a < a + b * n < 1
    excess = 1 / (1 - a) - 1
    slope = b / (1 - a - b * n) ** 2
    cost = d['theta'] - slope
    assert cost > 0
    factor = 1 - F(22, 10) ** 2 / (2 * n * cost)
    assert factor > 0
    debit = excess + (1 + excess + slope * n) * F(1, 10 ** 13) + F(125, 3 * n * n)
    assert d['alpha'] > 0 and d['alpha'] < 1 and (sum(d['p']) == 1) and (0 < d['eta'] <= 1)
    return (d, A, t, factor, debit)

def positive(B):
    H = B.tolist()
    assert all((type(x) == int for row in H for x in row))
    n = len(H)
    last = 1
    for k in range(n):
        pivot = H[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(i, n):
                num = H[i][j] * pivot - H[k][i] * H[k][j]
                H[i][j] = num // last
        last = pivot
    return True

def correction(B, den):
    assert np.array_equal(B, B.T)
    n = len(B)
    H = B * SCALE // den
    e = np.linalg.eigvalsh(H.astype(float))[0]
    trial = max(0, math.ceil(-e) + 2)
    while not positive(H + trial * np.eye(n, dtype=object)):
        trial = max(1, trial * 2)
    return F(trial + n, SCALE)

def blockcheck(cert, A, t, d):
    ids = cert['ids']
    m = len(ids)
    aug = m == 3
    sg = 1 if aug else -1
    n = 1 + 4 * m + int(aug)
    K = cert['parts']
    r = cert['degree']
    assert K >= 1 and r >= 1
    p = d['p']
    q = [F(x, SCALE) for x in cert['w']]
    assert len(q) == 3 and sum(q) == 1
    assert all((d['alpha'] * b <= a <= d['alpha'] * b + (1 - d['alpha']) * b / d['eta'] for a, b in zip(q, p)))
    P = np.asarray(cert['P'], dtype=object)
    assert P.shape == (K * r + 1, n, n) and np.array_equal(P, P.transpose(0, 2, 1))
    L = np.asarray(cert['lam'], dtype=object)
    M = 2 * K * (r + 1)
    assert L.shape == ((M + 1) * m + int(aug),)
    assert all((type(x) == int for x in P.flat)) and all((type(x) == int for x in L))

    def equality(row):
        B = np.zeros((n, n), dtype=object)
        for j in range(m):
            c = L[m * row + j]
            B[0, 0] -= c
            for k in range(1 + 4 * j, 5 + 4 * j):
                B[k, k] += c
        return B
    den = math.lcm(2, *(x.denominator for row in A for x in row))
    gen = []
    for u in [0, 1]:
        B = np.zeros((n, n), dtype=object)
        for i, j in enumerate(ids):
            a, b, c = [int(x * den) for x in A[j]]
            a *= u
            b *= 1 - u
            k = 1 + 4 * i
            B[k:k + 4, k:k + 4] = [[0, -a, -b, -c], [a, 0, -c, b], [b, c, 0, -a], [c, -b, a, 0]]
        if aug:
            B[-1, 0] = (2 * u - 1) * (den // 2)
        gen.append(B)
    total = F(0)
    index = 0
    for j in range(K):
        for k in range(r + 1):
            h = j * r + k
            D = (2 * k - r) * P[h]
            if k:
                D = D - k * P[h - 1]
            if k < r:
                D = D + (r - k) * P[h + 1]
            pads = []
            for B in gen:
                Y = P[h] @ B
                R = (D + equality(index)) * (den * K) + Y + Y.T
                pads.append(correction(R, SCALE * den * K))
                index += 1
            total += max(pads) / (r + 1)
    T = np.zeros((n, n), dtype=object)
    for i, j in enumerate(ids):
        T[0, 0] += q[j]
        for k, v in enumerate(t):
            g = 1 + 4 * i + k
            T[0, g] = T[g, 0] = -sg * q[j] * v / 2
    if aug:
        y0, y1 = [F(x, 1000) - F(1, 2) for x in cert['range']]
        v = F(L[-1], SCALE)
        assert v >= 0 and -F(1, 2) <= y0 < y1 <= F(1, 2)
        T[0, 0] += v * y0 * y1
        T[-1, 0] = T[0, -1] = -v * (y0 + y1) / 2
        T[-1, -1] += v
    denom = math.lcm(SCALE, *(x.denominator for x in T.flat))
    B = (equality(index) - P[-1]) * (denom // SCALE) + np.array([[int(x * denom) for x in row] for row in T], dtype=object)
    total += correction(B, denom)
    start = [0] + [1 + 4 * i for i in range(m)]
    value = F(sum((P[0, j, k] for j in start for k in start)), SCALE)
    lower = value - total * (1 + m + F(int(aug), 4))
    return lower

def refine(d, A, c, lower):
    n = d['T']
    top = F(c.get('range', [0, 1000])[1], 1000)
    q = [F(x, SCALE) for x in c['w']]
    excess = drift = power = F(0)
    for weight, (x, y, z) in zip(q, A):
        a = (x * x * top + y * y * (1 - top) + z * z) / (2 * n)
        b = y * y / (2 * n)
        assert 0 < a < a + b < 1 and x >= y
        excess += weight * a / (1 - a)
        drift += weight * b / (1 - a - b) ** 2
        power += weight * y * y
    factor = 1 - F(1001, 1000) * 2 * power / (4 * n * d['theta'])
    assert factor > 0
    deduction = excess + 1001 * drift ** 2 / (4 * n * d['theta']) + (1 + excess + drift) * F(1, 10 ** 13) + F(125, 3 * n * n)
    return (factor * lower - deduction, factor, deduction)

def initial_grid(raw, parts=8, deg=3):
    import pulse42
    d = json.loads(raw)

    def run(ids, seg=None):
        kw = {}
        m = 3 if seg else 1
        K, r = (parts, deg) if seg else (3, 2)
        if seg:
            a, b = seg
            kw.update(extra=True, width=(b - a) / 2000.0, center=(a + b) / 2000.0)
        score, P, w, g = pulse42.runsdp(d, 1 if seg else -1, K, r, ids, tol=1e-08, **kw)
        p = np.array(d['p'])
        for eps in [1e-07, 1e-06, 1e-05, 0.0001, 0.001, 0.01, 0.1, 1.0]:
            z = (1.0 - eps) * w + eps * p
            z = z / z.sum()
            if np.all(z > d['alpha'] * p + 1e-11) and np.all(z < d['alpha'] * p + (1 - d['alpha']) * p / d['eta'] - 1e-11):
                break
        P = (P + P.transpose(0, 2, 1)) / 2.0

        def pack(x):
            assert np.isfinite(x).all() and np.max(np.abs(x)) < 8e+18 / SCALE
            return np.rint(x * SCALE).astype('i8').tolist()
        weights = pack(z)
        weights[-1] = SCALE - sum(weights[:-1])
        doc = dict(parts=K, degree=r, ids=ids, w=weights, P=pack(P), lam=pack(g))
        if seg:
            doc['range'] = seg
        return doc
    data = [run([j]) for j in range(3)]
    grid = [0, 400, 500, 530, 550, 570, 600, 650, 1000]
    data += [run([0, 1, 2], [a, b]) for a, b in zip(grid, grid[1:])]
    return data

def run(raw, seg, parts=15, deg=4):
    import pulse42
    d = json.loads(raw)
    ids = [0, 1, 2]
    kw = {}
    m = 3 if seg else 1
    K, r = (parts, deg) if seg else (3, 2)
    if seg:
        a, b = seg
        kw.update(extra=True, width=(b - a) / 2000.0, center=(a + b) / 2000.0)
    score, P, w, g = pulse42.runsdp(d, 1 if seg else -1, K, r, ids, tol=2e-09, **kw)
    p = np.array(d['p'])
    for eps in [1e-07, 1e-06, 1e-05, 0.0001, 0.001, 0.01, 0.1, 1.0]:
        z = (1.0 - eps) * w + eps * p
        z = z / z.sum()
        if np.all(z > d['alpha'] * p + 1e-11) and np.all(z < d['alpha'] * p + (1 - d['alpha']) * p / d['eta'] - 1e-11):
            break
    P = (P + P.transpose(0, 2, 1)) / 2.0

    def pack(x):
        assert np.isfinite(x).all() and np.max(np.abs(x)) < 8e+18 / SCALE
        return np.rint(x * SCALE).astype('i8').tolist()
    weights = pack(z)
    weights[-1] = SCALE - sum(weights[:-1])
    doc = dict(parts=K, degree=r, ids=ids, w=weights, P=pack(P), lam=pack(g))
    if seg:
        doc['range'] = seg
    return doc

def build(raw):
    certs = initial_grid(raw)
    old = {tuple(c['range']): c for c in certs[3:]}
    grid = [0, 400, 500, 530, 542, 545, 549, 552, 557, 570, 600, 650, 1000]
    data = certs[:3]
    for lo, hi in zip(grid, grid[1:]):
        if (lo, hi) in old:
            data.append(old[lo, hi])
            continue
        parts, degree = {(530, 542): (9, 4), (542, 545): (12, 4), (545, 549): (16, 4), (549, 552): (14, 4), (552, 557): (10, 4), (557, 570): (9, 4)}[lo, hi]
        c = run(raw, [lo, hi], parts, degree)
        data.append(c)
    return data

def compute_lower_bound(raw):
    certs = build(raw)
    d, A, t, _, _ = facts(raw)
    assert [c['ids'] for c in certs[:3]] == [[0], [1], [2]]
    x = 0
    for c in certs[3:]:
        assert c['ids'] == [0, 1, 2] and c['range'][0] == x
        x = c['range'][1]
    assert x == 1000
    stats = []
    for cert in certs:
        low = blockcheck(cert, A, t, d)
        bound, factor, debit = refine(d, A, cert, low)
        stats.append(bound)
    rawbound = min(stats)
    lower = F(rawbound * 10 ** 12 // 1, 10 ** 12)
    return lower
