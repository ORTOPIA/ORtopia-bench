"""Compute an Euler objective lower bound using piecewise semidefinite certificates.
Usage: python lower_bound.py instance.json
Requires NumPy, SciPy, Clarabel and the repository's pulse_train module.
"""

from pathlib import Path

from fractions import Fraction as F
import sys, hashlib, json, math, os

for key in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[key] = "1"
import numpy as np

DIGEST = "278c9bd0c66fd2caa194b16325758708e6ea99504b5a15aa440f9eb6134a6729"
SCALE = 10**13


def facts(raw):
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    d = json.loads(raw, parse_float=F)
    n = d["T"]
    dt = d["Delta_t"]
    axes = [
        d["H^(j)"]["1"][0][1]["real"],
        d["H^(j)"]["2"][1][0]["imag"],
        d["H^(0)"][0][0]["real"],
    ]
    A = [
        [n * dt * (1 + e) * a for e, a in zip(row, axes)]
        for row in d["pulse_grid"]["scenario_offsets"]
    ]
    t = [
        F(x) * (1 - F(1, 10**14))
        for x in [
            "-0.7430789364596543",
            "-0.09363400515439924",
            "0.54026989455516745",
            "0.38363369026466243",
        ]
    ]
    assert sum(x * x for x in t) <= 1
    w, x, y, z = t
    approx = [[(w, -z), (-y, -x)], [(y, -x), (w, z)]]
    err = sum(
        (c["real"] - a) ** 2 + (c["imag"] - b) ** 2
        for r, s in zip(d["X_targ"], approx)
        for c, (a, b) in zip(r, s)
    )
    assert err <= 2 * F(1, 10**13) ** 2
    assert max(sum(x * x for x in row) for row in A) <= 25
    assert all(0 < x <= y for x, y, z in A)
    assert 0 < d["alpha"] < 1 and sum(d["p"]) == 1 and 0 < d["eta"] <= 1
    return d, A, t, None, None


def positive(B):
    # Fraction-free symmetric elimination. Positive leading principal minors
    # prove strict positive definiteness; no rounding or eigensolver trust.
    H = B.tolist()
    assert all(type(x) == int for row in H for x in row)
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
    # Apply floor rounding per entry at SCALE, using n/SCALE diagonal
    # safety below. The spectral norm of the rounding error is <= n/SCALE.
    n = len(B)
    H = (B * SCALE) // den
    e = np.linalg.eigvalsh(H.astype(float))[0]
    trial = max(0, math.ceil(-e) + 2)
    while not positive(H + trial * np.eye(n, dtype=object)):
        trial = max(1, trial * 2)
    return F(trial + n, SCALE)


def blockcheck(cert, A, t, d):
    ids = cert["ids"]
    m = len(ids)
    aug = m == 3
    sg = 1 if aug else -1
    n = 1 + 4 * m + int(aug)
    K = cert["parts"]
    r = cert["degree"]
    assert K >= 1 and r >= 1
    p = d["p"]
    q = [F(x, SCALE) for x in cert["w"]]
    assert len(q) == 3 and sum(q) == 1
    assert all(
        d["alpha"] * b <= a <= d["alpha"] * b + (1 - d["alpha"]) * b / d["eta"]
        for a, b in zip(q, p)
    )
    P = np.asarray(cert["P"], dtype=object)
    assert P.shape == (K * r + 1, n, n) and np.array_equal(P, P.transpose(0, 2, 1))
    L = np.asarray(cert["lam"], dtype=object)
    M = 2 * K * (r + 1)
    assert L.shape == ((M + 1) * m + int(aug),)
    assert all(type(x) == int for x in P.flat) and all(type(x) == int for x in L)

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
            B[k : k + 4, k : k + 4] = [
                [0, -a, -b, -c],
                [a, 0, -c, b],
                [b, c, 0, -a],
                [c, -b, a, 0],
            ]
        if aug:
            B[-1, 0] = (2 * u - 1) * (den // 2)
        gen.append(B)
    # Local time s in [0,1], P(s) in Bernstein basis degree r. The HJB
    # derivative at either control endpoint has Bernstein coefficients
    # below. Arbitrary controls interpolate the two endpoint matrices.
    # Integrals of all r+1 Bernstein basis functions equal 1/(r+1).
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
    # Verify the terminal support for this weight vector. On a positive
    # branch all signed traces are positive. A negative branch keeps only
    # that one scenario's loss (every other continuous unit loss >=0).
    # A nonnegative multiplier of (y-lo)*(y-hi)<=0 is added to the PSD test.
    T = np.zeros((n, n), dtype=object)
    for i, j in enumerate(ids):
        T[0, 0] += q[j]
        for k, v in enumerate(t):
            g = 1 + 4 * i + k
            T[0, g] = T[g, 0] = -sg * q[j] * v / 2
    if aug:
        y0, y1 = [F(x, 1000) - F(1, 2) for x in cert["range"]]
        v = F(L[-1], SCALE)
        assert v >= 0 and -F(1, 2) <= y0 < y1 <= F(1, 2)
        T[0, 0] += v * y0 * y1
        T[-1, 0] = T[0, -1] = -v * (y0 + y1) / 2
        T[-1, -1] += v
    denom = math.lcm(SCALE, *(x.denominator for x in T.flat))
    B = (equality(index) - P[-1]) * (denom // SCALE) + np.array(
        [[int(x * denom) for x in row] for row in T], dtype=object
    )
    total += correction(B, denom)
    start = [0] + [1 + 4 * i for i in range(m)]
    value = F(sum(P[0, j, k] for j in start for k in start), SCALE)
    # Full augmented vector consists of 1, m unit quaternions and possibly
    # y=int_0^t (u-1/2) ds, where |y|<=1/2.
    lower = value - total * (1 + m + F(int(aug), 4))
    return lower, dict(
        branch=cert.get("range", "negative-" + str(ids[0])),
        hjb_start=float(value),
        safe_lower=float(lower),
        verified_psd_blocks=M + 1,
    )


from scipy.sparse import csc_matrix, coo_matrix
import clarabel as cl


def sk(x):
    a, b, c = x
    return np.array([[0, -a, -b, -c], [a, 0, -c, b], [b, c, 0, -a], [c, -b, a, 0.0]])


def data(d):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    import pulse_train as pt

    _, steps, _, target, p = pt.pulse_inputs(d)
    v = steps * d["T"]
    return (v, target, p)


def runsdp(
    d,
    sgn=1,
    parts=5,
    deg=3,
    ids=(0, 1, 2),
    tol=2e-08,
    verbose=False,
    extra=False,
    width=0.0,
    center=0.5,
    tracking=1.0,
    adjust=False,
):
    v, target, p = data(d)
    m = len(ids)
    n = 1 + 4 * m + int(bool(extra))
    z = np.r_[1, np.tile([1.0, 0.0, 0.0, 0.0], m), np.zeros(int(bool(extra)))]
    U = np.eye(n)
    for k in range(1, m):
        j = 4 * k + 1
        U[j : j + 4, 1:5] = np.eye(4)
        U[j : j + 4, j : j + 4] *= tracking * (0.6 if k == 1 else 0.16)
    V = np.linalg.inv(U)
    z = V @ z
    ij = np.triu_indices(n)
    ij = (ij[0][np.lexsort(ij)], ij[1][np.lexsort(ij)])
    scale = np.where(ij[0] == ij[1], 1.0, np.sqrt(2.0))
    L = len(scale)
    I = np.eye(L)

    def sv(a):
        return a[..., ij[0], ij[1]] * scale

    def unsv(a):
        x = np.zeros(a.shape[:-1] + (n, n))
        x[..., ij[0], ij[1]] = a / scale
        x[..., ij[1], ij[0]] = a / scale
        return x

    def add(z, k, l, a):
        for s in range(4):
            z[1 + 4 * k + s, 1 + 4 * l + s] += a

    G = []
    T = []
    rates = []
    for k, j in enumerate(ids):
        h = np.zeros((n, n))
        h[0, 0] = -1
        add(h, k, k, 1.0)
        G.append(sv(U.T @ h @ U))
        h = np.zeros((n, n))
        h[0, 0] = 1
        h[0, 1 + 4 * k : 5 + 4 * k] = -0.5 * sgn * target
        h[1 + 4 * k : 5 + 4 * k, 0] = -0.5 * sgn * target
        T.append(sv(U.T @ h @ U))
    G = np.array(G).T
    T = np.array(T).T
    for x in [0.0, 1.0]:
        A = np.zeros((n, n))
        for k, j in enumerate(ids):
            A[1 + 4 * k : 5 + 4 * k, 1 + 4 * k : 5 + 4 * k] = sk(v[j] * [x, 1 - x, 1.0])
        if extra:
            A[-1, 0] = x - 0.5
        A = V @ A @ U
        B = unsv(I) @ A
        rates.append(sv(B + B.transpose(0, 2, 1)).T / parts)
    K = parts * deg + 1
    nv = K * L
    nu = nv + 3
    ng = nu
    aa = []
    rr = []
    cc = []
    b = []
    blocks = []

    def append(off, mat):
        i, j = np.nonzero(mat)
        rr.extend(i + len(b))
        cc.extend(j + off)
        aa.extend((-mat[i, j]).tolist())

    def finish(vec, cone):
        b.extend(vec)
        blocks.append(cone)

    lo = d["alpha"] * p
    up = lo + (1.0 - d["alpha"]) * p / d["eta"]
    append(nv, np.ones((1, 3)))
    finish([-1], cl.ZeroConeT(1))
    append(nv, np.r_[np.eye(3), -np.eye(3)])
    finish(np.r_[-lo, up], cl.NonnegativeConeT(6))
    for j in range(parts):
        for k in range(deg + 1):
            for R in rates:
                off = (j * deg + k) * L
                if k:
                    append(off - L, -k * I)
                append(off, R + (2 * k - deg) * I)
                if k < deg:
                    append(off + L, (deg - k) * I)
                append(ng, G)
                ng += m
                finish(np.zeros(L), cl.PSDTriangleConeT(n))
    append(nv - L, -I)
    append(nv, T @ np.eye(3)[list(ids)])
    append(ng, G)
    ng += m
    if extra and width > 0.0:
        C = np.zeros((n, n))
        C[0, 0] = (center - 0.5) ** 2 - width**2
        C[-1, -1] = 1
        C[-1, 0] = C[0, -1] = 0.5 - center
        append(ng, sv(C)[:, None])
        ng += 1
    finish(np.zeros(L), cl.PSDTriangleConeT(n))
    if extra and width > 0.0:
        append(ng - 1, np.ones((1, 1)))
        finish([0], cl.NonnegativeConeT(1))
    P = csc_matrix((ng, ng))
    q = np.zeros(ng)
    q[:L] = -sv(np.outer(z, z))
    if extra and adjust:
        eps = (
            (v[:, 0] ** 2 - v[:, 1] ** 2) * (center - width) + v[:, 1] ** 2 + v[:, 2] ** 2
        ) / (2 * d["T"])
        q[nv:nu] = eps / (1 - eps) + ((v[:, 0] ** 2 + v[:, 1] ** 2) / 4) * 0.0036 / (
            2 * d["T"] * d["theta"]
        )
    A = coo_matrix((aa, (rr, cc)), shape=(len(b), ng)).tocsc()
    b = np.array(b)
    opts = cl.DefaultSettings()
    opts.verbose = verbose
    opts.tol_feas = tol
    opts.tol_gap_abs = tol
    opts.tol_gap_rel = tol
    opts.max_threads = 1
    opts.max_iter = 80
    opts.chordal_decomposition_enable = False
    sol = cl.DefaultSolver(P, q, A, b, blocks, opts).solve()
    X = np.array(sol.x)
    raw = -sol.obj_val
    return (raw, V.T @ unsv(X[:nv].reshape(-1, L)) @ V, X[nv:nu], X[nu:])


def run(raw, seg, parts=15, deg=4, index=0):
    d = json.loads(raw)
    ids = [0, 1, 2] if seg else [index]
    kw = {}
    m = 3 if seg else 1
    K, r = (parts, deg) if seg else (3, 2)
    if seg:
        a, b = seg
        kw.update(extra=True, width=(b - a) / 2000.0, center=(a + b) / 2000.0)
    score, P, w, g = runsdp(
        d,
        1 if seg else -1,
        K,
        r,
        ids,
        tol=2.0e-10,
        adjust=bool(seg and seg[0] > 0 and seg[1] < 1000),
        **kw
    )
    p = np.array(d["p"])
    for eps in [1.0e-7, 1.0e-6, 1.0e-5, 1.0e-4, 0.001, 0.01, 0.1, 1.0]:
        z = (1.0 - eps) * w + eps * p
        z = z / z.sum()
        if np.all(z > d["alpha"] * p + 1.0e-11) and np.all(
            z < d["alpha"] * p + (1 - d["alpha"]) * p / d["eta"] - 1.0e-11
        ):
            break
    P = (P + P.transpose(0, 2, 1)) / 2.0

    def pack(x):
        assert np.isfinite(x).all() and np.max(np.abs(x)) < 8.0e18 / SCALE
        return np.rint(x * SCALE).astype("i8").tolist()

    weights = pack(z)
    weights[-1] = SCALE - sum(weights[:-1])
    doc = dict(parts=K, degree=r, ids=ids, w=weights, P=pack(P), lam=pack(g))
    if seg:
        doc["range"] = seg
    return doc


def make(u, K=16, r=4):
    n = K * r + 1
    m = 6 * n + 1
    x, y, z = map(float, u)
    vec = np.array([x, y, 0.0]) / 2
    I, J = np.triu_indices(3)
    order = np.argsort(3 * J + I)
    I = I[order]
    J = J[order]
    mult = np.where(I == J, 1.0, math.sqrt(2))

    def sv(P):
        return P[..., I, J] * mult

    def inv(v):
        P = np.zeros(v.shape[:-1] + (3, 3))
        P[..., I, J] = v / mult
        P[..., J, I] = v / mult
        return P

    B = sv(np.outer(vec, vec)) / K
    rates = []
    for c in [0, 1]:
        p = x * c
        q = y * (1 - c)
        M = 2 * np.array([[0.0, -z, q], [z, 0.0, -p], [-q, p, 0.0]])
        T = inv(np.eye(6)) @ M
        rates.append(sv(T + T.transpose(0, 2, 1)).T / K)
    rr = []
    cc = []
    vv = []
    rhs = []
    cones = []

    def add(j, A):
        i, k = np.nonzero(A)
        rr.extend(i + len(rhs))
        cc.extend(k + j)
        vv.extend(-A[i, k])

    def done(b):
        rhs.extend(b)
        cones.append(cl.PSDTriangleConeT(3))

    E = np.eye(6)
    for j in range(K):
        for k in range(r + 1):
            for rate in rates:
                t = 6 * (j * r + k)
                if k:
                    add(t - 6, k * E)
                add(t, (r - 2 * k) * E - rate)
                if k < r:
                    add(t + 6, -(r - k) * E)
                done(-B)
    add(6 * (n - 1), E)
    done(np.zeros(6))
    add(0, -E)
    add(m - 1, sv(np.eye(3))[:, None])
    done(np.zeros(6))
    q = np.zeros(m)
    q[-1] = 1.0
    opts = cl.DefaultSettings()
    opts.verbose = False
    opts.max_threads = 1
    opts.tol_feas = 1e-10
    opts.tol_gap_abs = 1e-10
    A = coo_matrix((vv, (rr, cc)), shape=(len(rhs), m)).tocsc()
    out = cl.DefaultSolver(csc_matrix((m, m)), q, A, np.array(rhs), cones, opts).solve()
    P = inv(np.array(out.x[:-1]).reshape(-1, 6))

    return dict(K=K, r=r, P=np.rint(P * SCALE).astype("i8").tolist())


def check(u, c):
    x, y, z = u
    K = c["K"]
    r = c["r"]
    P = np.array(c["P"], dtype=object)
    assert P.shape == (K * r + 1, 3, 3) and np.array_equal(P, P.transpose(0, 2, 1))
    den = math.lcm(2, *(2 * w.denominator for w in u))
    vec = np.array([int(x * den / 2), int(y * den / 2), 0], dtype=object)
    B = np.outer(vec, vec)
    T = []
    for j in [0, 1]:
        p = int(x * j * den)
        q = int(y * (1 - j) * den)
        s = int(z * den)
        T.append(2 * np.array([[0, -s, q], [s, 0, -p], [-q, p, 0]], dtype=object))
    total = F(0)
    for j in range(K):
        for k in range(r + 1):
            t = j * r + k
            D = (r - 2 * k) * P[t]
            if k:
                D += k * P[t - 1]
            if k < r:
                D -= (r - k) * P[t + 1]
            pads = []
            for M in T:
                Y = P[t] @ M
                A = D * K * den * den - (Y + Y.T) * den - B * SCALE
                pads.append(correction(A, SCALE * K * den * den))
            total += max(pads) / (r + 1)
    total += correction(P[-1], SCALE) + correction(-P[0], SCALE)
    return total


def improved(c, lower, d, A, cov):
    n = d["T"]
    top = F(c.get("range", [0, 1000])[0], 1000)
    q = [F(x, SCALE) for x in c["w"]]
    excess = drift = power = F(0)
    R = []
    for i, (weight, (x, y, z)) in enumerate(zip(q, A)):
        a = (x * x * top + y * y * (1 - top) + z * z) / (2 * n)
        b = (x * x + y * y) / (4 * n)
        assert 0 < a < a + b < 1 and x <= y
        excess += weight * a / (1 - a)
        drift += weight * b / (1 - a - b) ** 2
        power += weight * cov[i]
        R.append(a / (1 - a))
    # ||U_perturbed - U_projected|| <= sqrt(cov)*s + (x^2+y^2)*s^2/8
    # L<=2, so weighted second-order deviation <= max((x^2+y^2)/4)*s^2 <=6*s^2.
    # Direct normalized Euler differs by a further 125/(3*n^2).
    # Factor 1+max excess applies to deviations, 1+min excess applies to L.
    scale = 1 + max(R)
    assert scale <= F(1002, 1000)
    assert max((x * x + y * y) / 4 for x, y, z in A) <= 6
    budget = n * d["theta"] - 6 * scale
    factor = 1 + min(R) - F(1001, 1000) * 2 * scale**2 * power / (4 * budget)
    deduction = (
        excess
        + 1001 * drift**2 / (4 * budget)
        + (1 + excess + drift) * F(1, 10**13)
        + scale * F(125, 3 * n * n)
    )
    assert budget > 0 and factor > 0
    return factor * lower - deduction


# Split the projected mean amplitude finely around its low-cost interval.
def lower_bound(source):
    raw = source.read_bytes()
    d, A, t, _, _ = facts(raw)
    cov = [check(row, make(row)) for row in A]
    segments = [0, 400, 425, 432, 436, 438, 445, 453, 463, 480, 1000]
    parts = [4, 10, 12, 15, 14, 14, 14, 14, 12, 6]
    estimates = []
    for i in range(3):
        cert = run(raw, None, index=i)
        low, _ = blockcheck(cert, A, t, d)
        estimates.append(improved(cert, low, d, A, cov))
    for i, K in enumerate(parts):
        cert = run(raw, segments[i : i + 2], K, 3 if i == 0 else 4)
        low, _ = blockcheck(cert, A, t, d)
        estimates.append(improved(cert, low, d, A, cov))
    return (min(estimates) * 10**8 // 1) / 10**8


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required for exact certificate checks")
    print(lower_bound(Path(sys.argv[1])))
