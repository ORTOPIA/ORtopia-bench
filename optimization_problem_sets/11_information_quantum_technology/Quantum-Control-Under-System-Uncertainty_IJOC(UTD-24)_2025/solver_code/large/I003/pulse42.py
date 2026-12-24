import numpy as np
from scipy.sparse import csc_matrix, coo_matrix
import clarabel as cl

def sk(x):
    a, b, c = x
    return np.array([[0, -a, -b, -c], [a, 0, -c, b], [b, c, 0, -a], [c, -b, a, 0.0]])

def data(d):
    from pathlib import Path
    import sys
    for folder in Path(__file__).resolve().parents:
        if (folder / 'pulse_train.py').is_file():
            sys.path.insert(0, str(folder))
            break
    import pulse_train as pt
    _, steps, _, target, p = pt.pulse_inputs(d)
    v = steps * d['T']
    return (v, target, p)

def runsdp(d, sgn=1, parts=5, deg=3, ids=(0, 1, 2), tol=2e-08, verbose=False, extra=False, width=0.0, center=0.5, tracking=1.0):
    v, target, p = data(d)
    m = len(ids)
    n = 1 + 4 * m + int(bool(extra))
    z = np.r_[1, np.tile([1.0, 0.0, 0.0, 0.0], m), np.zeros(int(bool(extra)))]
    U = np.eye(n)
    for k in range(1, m):
        j = 4 * k + 1
        U[j:j + 4, 1:5] = np.eye(4)
        U[j:j + 4, j:j + 4] *= tracking * (0.6 if k == 1 else 0.16)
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
        h[0, 1 + 4 * k:5 + 4 * k] = -0.5 * sgn * target
        h[1 + 4 * k:5 + 4 * k, 0] = -0.5 * sgn * target
        T.append(sv(U.T @ h @ U))
    G = np.array(G).T
    T = np.array(T).T
    for x in [0.0, 1.0]:
        A = np.zeros((n, n))
        for k, j in enumerate(ids):
            A[1 + 4 * k:5 + 4 * k, 1 + 4 * k:5 + 4 * k] = sk(v[j] * [x, 1 - x, 1.0])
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
    lo = d['alpha'] * p
    up = lo + (1.0 - d['alpha']) * p / d['eta']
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
        C[0, 0] = (center - 0.5) ** 2 - width ** 2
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
