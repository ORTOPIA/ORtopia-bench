"""Directional travel inequalities and workload-controlled stationary evaluation."""

from math import atan, cos, sin, pi, exp
import numpy as np
from scipy.integrate import quad
from paired527 import mean_box, draw, endpoints, bound, moments, prices
from triple527 import mesh, triples, triple_stats, combine, upgrade
from direction527 import cells
from spacetime527 import recover
from search527 import trials
from workload527 import means, draws, inputs
from reuse_bounds import lower

START = [
    [
        16.0,
        0.6694015892822754,
        0.8539637153817505,
        -0.036869368602099564,
        0.09447504231165282,
        0.01832623606628187,
        0.003856743582047493,
        1.1174459811362012,
        -0.004257870201952806,
    ],
    [
        17.0,
        0.5074154371737931,
        0.5733756346702569,
        -0.20781043482445008,
        -0.25678758501489707,
        0.0025459052887601462,
        -0.018188797885291944,
        0.9333593644617365,
        -0.03278724593672792,
    ],
    [
        15.0,
        0.44772920795410265,
        0.1587647101696948,
        -0.13123688018199375,
        -0.6958886664258886,
        0.011014661743400078,
        -0.011302171556542596,
        0.9220753981845073,
        -0.0707819018111493,
    ],
]


def policy(d, i, blocks=8192):
    pars = inputs(d)
    seed = 32556100 + 100000 * i
    K = [3, 5, 7][i]
    rng = np.random.default_rng(seed)
    base = np.array(START[i])
    candidates = [np.r_[base, 0, 1.0, 0.0, 0.0, 0.0, 0.0], np.r_[base, K, 1.0, 0.0, 0.0, 0.0, 0.0]]
    for j in range(16):
        z = np.r_[
            base,
            K,
            rng.uniform(0.65, 1.55),
            rng.uniform(0.05, 1.25),
            rng.uniform(-0.55, 0.1),
            rng.uniform(-0.02, 0.04),
            rng.uniform(-0.025, 0.025),
        ]
        if j % 2:
            z[7:9] = [rng.uniform(0.87, 1.10), rng.uniform(-0.07, 0.045)]
        candidates.append(z)
    candidates = np.array(candidates)
    trials(seed + 29000, 1, pars, candidates)
    costs = trials(seed + 20000, 112, pars, candidates).mean(0)
    top = np.r_[0, np.argsort(costs[1:])[:4] + 1]
    scores = trials(seed + 21000, 480, pars, candidates[top])
    j = 1 + int(scores.mean(0)[1:].argmin())
    selected = candidates[top[j]]
    check = trials(seed + 22000, 1024, pars, candidates[top[[0, j]]])
    gain = check[:, 0] - check[:, 1]
    # Freeze a policy before using a separate stationary sample.
    w = selected if gain.mean() > 0 else candidates[0]
    rows = draws(pars, w, seed, blocks)

    cap = [71.85371030356106, 106.9990469234708, 119.85315979690327][i]
    coef = [0.69, 0.32, 0.12][i]
    c1, c2 = means(d)
    y = cap - np.minimum(rows[:, 0], cap) + rows[:, 1] + coef * rows[:, 2]
    return cap - lower(y) + c1 + coef * c2 + 0.00011, w


def hidden(d, pair, extra, h, seed, g=16, n=262144, risk=1.0e-9):
    # Equation (18) uses unobserved service marks before service.
    p, s = map(np.asarray, (d["service_probabilities"], d["service_times"]))
    a, b = d["sides"]
    lam = d["arrival_rate"]
    rho = lam * (p @ s)
    center = 4 * mean_box(a / 2, b / 2) / (a * b)
    base = p @ s + (rho * pair + (1 - rho) * center + lam * (p @ (s * s)) / 2) / (1 - rho)
    x, y, radial = mesh(d, g)
    q = -np.expm1(-lam * h)
    prob = 1 / (1 + q)
    m = moments(x, y, draw(d, n, seed), h, lam, np.zeros_like(s), np.ones_like(s))
    z = triple_stats(x, y, triples(d, n // 2, seed + 1), lam, h, np.ones_like(s), np.zeros_like(s))
    ep = endpoints(m, n, risk / 2)
    tri = endpoints(z, n // 2, risk / 2)
    add = (1 - q) * q * prob * max(0.0, min(tri) - 12 * q * (a + b) / (32 * g * g))

    def spatial(r):
        pad = (8 * q * prob + 2 * r) * (a + b) / (32 * g * g)
        free = max(0.0, np.min(r * radial + prob * ep[1:]) - pad)
        return (1 - r) * extra + rho * prob * ep[0] + (1 - rho) * free

    value = max(map(spatial, np.linspace(0, 1, 101)))
    return base + (value + add) / (1 - rho) - 3.0e-6


def solve527(d, i, folder):
    U, w = policy(d, i)
    a, b = d["sides"]

    def radial(theta):
        c, u = cos(theta), sin(theta)
        l = min(a / c, b / u)
        return 4 / (a * b) ** 2 * (a * b * l**3 / 3 - (a * u + b * c) * l**4 / 4 + c * u * l**5 / 5)

    pair = quad(radial, 0, pi / 2, points=[atan(b / a)], epsabs=1.0e-12)[0]
    h = [1.0, 0.96, 0.91][i]
    # An occupation bound may use any limit above the feasible upper endpoint.
    limit = [1.686770072272102, 2.4421885854905203, 2.7350860519234392][i]
    assert U <= limit
    extra = recover(d, limit, n=144, steps=132)
    f = folder / "moments.npy"
    trial = bound(
        d,
        dict(travel_bound=dict(mean_pair=pair), score=[0.0, U]),
        h,
        2**20,
        20,
        1770520 + 100 * i,
        0.18,
        5.0e-10,
        extra,
        f,
    )
    values = np.load(f)
    L = max(combine(d, trial, values, extra, r) for r in np.linspace(0.0, 1.0, 101))
    L += upgrade(d, h, 16, 2**18, 7918250 + i, folder / "triple.npy", 1.0e-9)["improvement"]
    ht = [1.1, 0.88, 1.1][i]
    Q = hidden(d, pair, extra, ht, [8720603, 8720700, 8720803][i])
    p, s = map(np.asarray, (d["service_probabilities"], d["service_times"]))
    lam = d["arrival_rate"]
    rho = lam * (p @ s)
    for k, t in enumerate((h, ht)):
        m = cells(
            draw(d, 262144, 9230040 + 2 * i + k),
            t,
            lam,
            s if not k else 0 * s,
            prices(p, s, lam) if not k else np.ones_like(s),
            a,
            b,
            20,
        )
        ep = endpoints(m, 262144, 5.0e-10) / 100.0
        change = (
            (rho * ep[-1] + (1 - rho) * min(ep[:-1]))
            / (2.0 - exp(-lam * t))
            / (1.0 - rho if k else 1.0)
        )
        if k:
            Q += max(0.0, change - 1.0e-7)
        else:
            L += max(0.0, change - 1.0e-7)
    return dict(
        method="directional pair bound + workload control",
        score=[L, U],
        weights=w,
        hidden_duration=dict(score=[Q, U], assumptions="unknown service duration until service"),
    )
