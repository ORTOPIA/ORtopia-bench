"""GP posterior and exact positive-definite factorization from the audited input family."""
import hashlib
import json
import math
from fractions import Fraction


F = Fraction


def rat(x):
    return F(str(x))


def vec(xs):
    return [rat(x) for x in xs]


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def digest(obj):
    data = json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False).encode('utf-8')
    return hashlib.sha256(data).hexdigest()


def root_upper(x):
    need(x >= 0, 'negative square root argument')
    scale = 1 << 32
    s = math.isqrt(int(x*scale*scale))
    return F(s + int(F(s*s, scale*scale) < x), scale)


def nominal(c, b, h, u):
    return dot(b, u)-dot(c, h)


def kernel(x, y, alpha, L):
    a, b = L[0]
    d = L[1][1]
    h, u = x[0]-y[0], x[1]-y[1]
    return alpha*math.exp(-(d*h*h-2*b*h*u+a*u*u)/(2*(a*d-b*b)))


def prepare_gp(case, c, b):
    gp, derived = case['gp'], case['derived']
    n = gp['n']
    rows, g = gp['a'], gp['g']
    records = gp['training_records']
    need(n >= 1 and gp['n_a'] == 2 and len(rows) == 2 and len(g) == 1 and all(len(r) == n for r in rows+g) and len(records) == n, 'GP sample layout')
    art = gp['artifact']
    ap = case['arx']['provenance']
    prov = gp['provenance']
    need(digest(art) == prov['artifact_sha256'] and digest(records) == art['training_data_sha256'], 'GP artifact digest')
    need(art['arx_artifact_sha256'] == ap['artifact_sha256'] and prov['arx_artifact_id'] == ap['artifact_id'] and prov['sampling_interval'] == case['T'], 'GP plant or interval binding')
    need(all(art[key] == gp[key] for key in ('sigma_squared', 'L', 'sigma_f_squared')) and art['prior_mean'] == 0 and art['kernel'] == 'squared_exponential', 'GP parameter binding')
    a, t = rat(gp['sigma_f_squared']), rat(gp['sigma_squared'])
    L = gp['L']
    need(len(L) == 2 and all(len(r) == 2 for r in L), 'metric shape')
    l, off = vec(L[0])
    off2, d = vec(L[1])
    need(a > 0 and t > 0 and off == off2 and l > 0 and l*d > off*off, 'GP admissibility')
    points, y = list(zip(*rows)), g[0]
    seen = {}
    ids = set()
    for j, rec in enumerate(records):
        h, u = vec(rec['hv_lags']), vec(rec['last_av_lags'])
        ti = rec['target_time']
        need(rec['sample_id'] not in ids and ti == rec['input_time']+1 and len(h) == len(u) == 4, 'training record times or id')
        ids.add(rec['sample_id'])
        pred = nominal(c, b, h, u)
        need(list(points[j]) == [rec['hv_lags'][0], rec['last_av_lags'][0]] and pred == rat(rec['nominal_hv_velocity']) and rat(y[j]) == rat(rec['measured_hv_velocity'])-pred, 'training discrepancy')
        for lag in range(4):
            key = (rec['trajectory_id'], ti-1-lag)
            pair = (h[lag], u[lag])
            need(seen.setdefault(key, pair) == pair, 'overlapping training histories')
    need(derived['g_col'] == [[v] for v in y] and derived['I'] == [[int(i == j) for j in range(n)] for i in range(n)], 'posterior operands')
    alpha, tau = float(a), float(t)
    K = [[kernel(x, z, alpha, L) for z in points] for x in points]
    cached = derived['K_aa']
    need(len(cached) == n and all(len(row) == n for row in cached) and all(math.isclose(K[i][j], cached[i][j], rel_tol=2e-14, abs_tol=1e-16) for i in range(n) for j in range(n)), 'stored kernel matrix')
    A = [[K[i][j]+(tau if i == j else 0) for j in range(n)] for i in range(n)]
    C = [[0.0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            value = A[i][j]-sum(C[i][s]*C[j][s] for s in range(j))
            C[i][j] = math.sqrt(value) if i == j else value/C[j][j]
    def linear(rhs):
        x = list(rhs)
        for i in range(n):
            x[i] = (x[i]-sum(C[i][j]*x[j] for j in range(i)))/C[i][i]
        for i in reversed(range(n)):
            x[i] = (x[i]-sum(C[j][i]*x[j] for j in range(i+1, n)))/C[i][i]
        residual = max(abs(dot(row, x)-v) for row, v in zip(A, rhs))
        need(residual <= 1e-11*(1+max(map(abs, rhs))), 'GP solve residual')
        return x, residual
    beta, res = linear(y)
    def posterior(pair):
        q = [kernel(z, pair, alpha, L) for z in points]
        gamma, residual = linear(q)
        mean, variance = dot(q, beta), alpha-dot(q, gamma)
        need(math.isfinite(mean) and 0 < variance <= alpha*(1+1e-12), 'numerical posterior outside supported precision')
        return mean, variance, residual
    meta = {'training_system_shape': [n,n], 'likelihood_grid_evaluations_in_artifact': len(art['fit_grid']),
            'cholesky_diagonal_in_order': [C[i][i] for i in range(n)], 'mean_solve_max_residual': res,
            'training_kernel_entries_recomputed': n*n, 'linear_solve_residual_rule': '1e-11*(1+maxabs(rhs))'}
    return posterior, a, root_upper(a*dot(vec(y), vec(y))/t), meta


def factor(A):
    # Exact unit-lower LDL^T. Store lower coefficients and positive pivots separately.
    n = len(A)
    L = [[F(0)]*i for i in range(n)]
    D = []
    for i in range(n):
        for j in range(i):
            value = A[i][j]-sum(L[i][s]*D[s]*L[j][s] for s in range(j) if L[i][s] and L[j][s])
            L[i][j] = value/D[j]
        pivot = A[i][i]-sum(x*x*d for x, d in zip(L[i], D) if x)
        need(pivot > 0, 'nonpositive exact quadratic pivot')
        D.append(pivot)
    return L, D


def linear_exact(ld, rhs):
    L, D = ld
    x = list(rhs)
    for i, row in enumerate(L):
        x[i] -= sum(v*x[j] for j, v in enumerate(row) if v)
    x = [v/d for v, d in zip(x, D)]
    for i in reversed(range(len(x))):
        x[i] -= sum(L[j][i]*x[j] for j in range(i+1, len(x)) if L[j][i])
    return x
