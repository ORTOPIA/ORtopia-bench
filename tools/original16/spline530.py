"""P0530 control barriers by cubic Bernstein inequalities over rectangular cells."""

import numpy as np
from scipy.sparse import csr_matrix, kron, vstack
from scipy.interpolate import BSpline
from hjb import one


def axes(d, j, i, N, delta=0.0):
    p = d["parameters"]
    r = p["discount_rate"]
    a, b = np.sqrt(np.diag(p["derived"]["covariance_matrix"]))[[0, j]]
    c = p["action_cost_coefficients"]
    h = p["holding_cost_coefficients"]
    root = (0, 1.19, 0.72)[i]
    leaf = one(0.0, h[j], c[j], b * b, r, d["hi"][j])[1] + delta * b

    def knots(t, s, top):
        step = min(t / (N - 1), s / N)
        x = t * np.linspace(0, 1, N + 1) ** 1.5
        y = t + step * np.cumsum(1.37 ** np.arange(40))
        return np.r_[x, y[y < top * s], top * s]

    return knots(root, a, 24), knots(leaf, b, 24)


def basis(x, z):
    t = np.r_[[x[0]] * 3, x, [x[-1]] * 3]
    w = np.diff(x)
    B = BSpline(t, np.eye(len(x) + 2), 3)
    # Value and first derivative at each knot determine cubic Bezier coefficients.
    u = B(x)
    m = B(x, 1)
    v = np.stack(
        [u[:-1], u[:-1] + w[:, None] * m[:-1] / 3, u[1:] - w[:, None] * m[1:] / 3, u[1:]], axis=1
    )
    D = np.array([[-3, 3, 0, 0], [-1, -1, 2, 0], [0, -2, 1, 1], [0, 0, -3, 3]])
    A = csr_matrix(v.reshape(-1, v.shape[-1]))
    h = kron(csr_matrix(np.diag(1 / w)), csr_matrix(D), format="csr")
    return (A, h @ A, h @ (h @ A)), B(z)


def bound(d, i, j, N, up, verbose=0, delta=0.0, env=None):
    import gurobipy as gp

    p = d["parameters"]
    r = p["discount_rate"]
    v = np.array(p["derived"]["covariance_matrix"])
    w = -p["derived"]["reflection_matrix"][j][0]
    h = p["holding_cost_coefficients"]
    c = p["action_cost_coefficients"]
    h0, h1 = h[0] * w, h[j]
    c0, c1 = c[0] * w, c[j]
    u0, u1 = d["hi"][0], d["hi"][j]
    x, y = axes(d, j, i, N, delta)
    (bx, dx, ddx), sx = basis(x, p["initial_state"][0])
    (by, dy, ddy), sy = basis(y, p["initial_state"][j])
    V = kron(bx, by, format="csr")
    X = kron(dx, by, format="csr")
    Y = kron(bx, dy, format="csr")
    op = (
        0.5 * v[0, 0] * kron(ddx, by, format="csr")
        + 0.5 * v[j, j] * kron(bx, ddy, format="csr")
        + v[0, j] * kron(dx, dy, format="csr")
        - r * V
    )
    xx, yy = [(a[:-1, None] + np.diff(a)[:, None] * np.linspace(0, 1, 4)).ravel() for a in (x, y)]
    cost = (xx[:, None] * h0 + yy * h1).ravel()
    idx = np.arange(len(cost)).reshape(len(xx), len(yy))
    edge = np.r_[idx[-1, :], idx[:-1, -1]]
    mats = [(X - w * Y)[idx[0, :]], Y[idx[:, 0]]]
    rhs = [np.zeros(len(xx) + len(yy))]
    # Stop each comparison at first exit. Use a uniform bound for all continuations.
    ceiling = (
        h0 * (x[-1] + np.sqrt(v[0, 0] / (2 * r)))
        + h1 * (y[-1] + np.sqrt(v[j, j] / (2 * r)))
        + u0 * c0
        + u1 * c1
    ) / r
    mats.append(-V[edge])
    rhs.append(np.full(len(edge), ceiling if up else 0.0))
    if up:
        px = np.broadcast_to(np.arange(len(xx))[:, None] >= 4 * N, idx.shape).ravel() * u0
        py = np.broadcast_to(np.arange(len(yy)) >= 4 * N, idx.shape).ravel() * u1
        mats.append(op - X.multiply(px[:, None]) - Y.multiply(py[:, None]))
        rhs.append(cost + c0 * px + c1 * py)
    else:
        for a in (0, u0):
            for b in (0, u1):
                mats.append(op - a * X - b * Y)
                rhs.append(cost + c0 * a + c1 * b)
    A = vstack(mats, format="csr")
    f = np.concatenate(rhs)
    m = gp.Model(env=env)
    m.Params.OutputFlag = verbose
    m.Params.Threads = 1
    m.Params.Method = 2
    m.Params.Crossover = 0
    m.Params.Presolve = 0
    m.Params.PreDual = 0
    m.Params.BarConvTol = 1.0e-8
    m.Params.FeasibilityTol = 1.0e-8
    m.Params.OptimalityTol = 1.0e-9
    sign = 1 if up else -1
    A.data[np.abs(A.data) < 1.0e-10] = 0.0
    A.eliminate_zeros()
    z = m.addMVar(A.shape[0])
    obj = np.outer(sx, sy).ravel()
    # dual of min sign*obj @ coeff subject to sign*(A @ coeff+f)<=0
    m.setObjective(-sign * (f @ z))
    eq = m.addMConstr(A.T, z, "=", -obj)
    m.optimize()
    if m.SolCount == 0:
        raise ValueError(str(m.Status))
    coeff = sign * eq.Pi
    ans = obj @ coeff
    violations = (A @ coeff + f) * sign
    print(
        "pair",
        i,
        j,
        N,
        up,
        len(x),
        len(y),
        ans,
        violations.max(),
        violations.min(),
        m.Status,
        m.Runtime,
        flush=True,
    )
    m.dispose()
    return dict(
        j=j, upper=up, knots=[x, y], switch=N, coeff=coeff.reshape(len(sx), len(sy)), raw=ans
    )


def generate(d, i):
    import gurobipy as gp

    n = 13 if i == 1 else 10
    items = []
    trials = [0.0, 0.06, 0.12] if i == 1 else [0.0, 0.05]
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag", 0)
        env.start()
        for j in range(1, d["d"]):
            group = [bound(d, i, j, n, True, delta=delta, env=env) for delta in trials]
            items.append(min(group, key=lambda z: z["raw"]))
            items.append(bound(d, i, j, n, False, env=env))
    return items
