"""Switching-time search and smoothed CVaR optimization for two Pauli drives.
Usage: python solve.py instance.json solution.json
Requires NumPy, SciPy, Numba and the repository's pulse_train module.
"""

import os, sys, json, hashlib
from pathlib import Path

for name in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[name] = "1"
source, target = map(Path, sys.argv[1:])
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

import numpy as np, itertools
from scipy.optimize import minimize
import numba as nb

from pulse_train import pulse_inputs, pulse_control, pulse_pack, pulse_check, pulse_risk

d = json.loads(source.read_bytes())
orig = dict(input_sha256=hashlib.sha256(source.read_bytes()).hexdigest())
_, steps, _, tq, p = pulse_inputs(d)


@nb.njit
def sim(u, steps, tq):
    n = u.shape[1]
    l = np.zeros(3)
    g = np.zeros((3, 2, n))
    t = np.empty((n, 4))
    for i in range(3):
        sx, sy, z = steps[i]
        a, b, c, d = 1.0, 0.0, 0.0, 0.0
        for j in range(n):
            t[j, 0] = a
            t[j, 1] = b
            t[j, 2] = c
            t[j, 3] = d
            x = sx * u[0, j]
            y = sy * u[1, j]
            a, b, c, d = (
                a - x * b - y * c - z * d,
                b + x * a + y * d - z * c,
                c + y * a + z * b - x * d,
                d + z * a + x * c - y * b,
            )
        r = a * tq[0] + b * tq[1] + c * tq[2] + d * tq[3]
        l[i] = 1 - abs(r)
        a, b, c, d = -np.sign(r) * tq
        for j in range(n - 1, -1, -1):
            A, B, C, D = t[j]
            g[i, 0, j] = sx * (-a * B + b * A - c * D + d * C)
            g[i, 1, j] = sy * (-a * C + b * D + c * A - d * B)
            x = -sx * u[0, j]
            y = -sy * u[1, j]
            a, b, c, d = (
                a - x * b - y * c + z * d,
                b + x * a + y * d + z * c,
                c + y * a - z * b - x * d,
                d - z * a + x * c - y * b,
            )
    return l, g


wts = []
for perm in itertools.permutations([1.0, 2.0, 3.0]):
    wts.append(pulse_risk(d, np.array(perm))[-1])
wts = np.array(wts)
n = d["T"]
theta = d["theta"]
best = float("inf")
chosen = None


def obj(w, mu, track=True):
    global best, chosen
    l, g = sim(w, steps, tq)
    scores = wts @ l
    mx = scores.max()
    x = np.exp((scores - mx) / mu)
    z = w.sum(axis=0) - 1
    val = mx + theta * z @ z
    if val < best - 1e-13 and track and w.min() >= 0 and w.max() <= 1:
        t = orig.copy()
        t["pulse_schedule"] = pulse_pack(w)
        tau, ex, _, _ = pulse_risk(d, l)
        t.update(objective_value=float(val), risk_threshold=tau, risk_excess=ex.tolist())

        actual = pulse_check(d, t)
        if actual["passed"] and actual["objective_recomputed"] < best:
            best = actual["objective_recomputed"]
            t["objective_value"] = best
            chosen = t
    weighted = (x / x.sum()) @ wts
    grad = np.einsum("i,ijk->jk", weighted, g) + 2 * theta * z
    return mx + theta * z @ z + mu * np.log(x.sum()), grad


# Represent a pulse by sorted switching times and optimize a risk epigraph.


def build(x):
    z = np.clip(x[:, None] - np.arange(n)[None, :], 0, 1)
    a = z[::2].sum(axis=0) - z[1::2].sum(axis=0)
    return np.stack((a, 1 - a))


def local(x):
    w = build(x)
    l, g = sim(w, steps, tq)
    obj(w, 1e-12)
    return wts @ l, (wts @ (g[:, 0] - g[:, 1])[:, np.minimum(n - 1, x.astype(int))]) * (
        1 - 2 * (np.arange(len(x)) % 2)
    )


rng = np.random.default_rng(804)
for mode in range(22):
    x0 = np.array([1160, 3359, 4270, 4373, 4757], float)
    x0 += rng.uniform(-90, 90, 5)
    x0 = np.sort(x0)
    for _ in range(1 + mode % 4):
        y = rng.uniform(180.0, 5330.0)
        x0 = np.sort(np.r_[x0, y, y + rng.uniform(1, 134)])
    x0 = np.array(x0, dtype="f8")
    N = len(x0)

    def fun(t):
        a, gr = local(t[:-1] * n)
        return (t[-1] - a) * 1e3

    def jac(t):
        a, gr = local(t[:-1] * n)
        return np.column_stack((-n * gr, np.ones(len(a)))) * 1e3

    y = np.r_[x0 / n, max(local(x0)[0])]
    from scipy.optimize import LinearConstraint

    cons = LinearConstraint(np.diff(np.eye(N + 1), axis=0)[:-1], 0.0, np.inf)
    res = minimize(
        lambda z: z[-1] * 1e3,
        y,
        method="SLSQP",
        bounds=[(0.0, 1.0)] * N + [(-0.01, 0.08)],
        constraints=[dict(type="ineq", fun=fun, jac=jac), cons],
        options={"maxiter": 42, "ftol": 1e-12},
    )
# Polish the best schedule, first complementary and then with independent amplitudes.
init = pulse_control(d, chosen)

for mu in [3e-9, 3e-11, 3e-13]:

    def funi(a):
        bz = np.vstack((a, 1 - a))
        j, g = obj(bz, mu)
        return j, g[0] - g[1]

    R = minimize(
        funi,
        init[0],
        method="L-BFGS-B",
        jac=True,
        bounds=[(0.0, 1.0)] * n,
        options={"maxiter": 220, "maxcor": 16, "ftol": 1e-16, "gtol": 1e-12, "maxls": 45},
    )
    init = np.vstack((R.x, 1 - R.x))
w = pulse_control(d, chosen).copy()
for mu in [1e-9, 1e-11, 1e-13]:

    def f(x):
        value, gr = obj(x.reshape(2, n), mu)
        return value, gr.ravel()

    ans = minimize(
        f,
        w.ravel(),
        method="L-BFGS-B",
        bounds=[(0.0, 1.0)] * (2 * n),
        jac=True,
        options={"gtol": 1e-11, "ftol": 1e-15, "maxiter": 230, "maxcor": 16, "maxls": 35},
    )
    w = ans.x.reshape(2, n)
target.write_text(json.dumps(chosen, allow_nan=False), encoding="utf8")
