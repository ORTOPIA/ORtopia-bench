"""Regenerate the comparison problems and trajectory policy from the continuous inputs."""

import numpy as np
from center526 import many, upper
from hazard526 import waiting, sample
from fleet526 import inputs
from trajectory526 import extend
from trajectory_fit526 import compare
from duration526 import law as envelope
from interpolate526 import law as refine
from joint526 import joint
from release526 import masses
from workload526 import sample as training
from corridor526 import profiles, solve, check
from tariff526 import coeff
from reuse_bounds import lower


def fit(a, i):
    # The comparator column is never ranked. All candidates share the arrival stream.
    seed = 175100000 + 1000000 * i
    rng = np.random.default_rng(seed)
    H = a[0][0] - 2.6 / np.log(a[0][3])
    z = np.array([1.0, 0.0, 0.75, 0.7, 0.15, 0.0, 0.1, 0.15, 0.03, 0.0, 0.0, 0.015, 0.04, 0.0, 1.0])
    scales = np.array(
        [0.9, 0.6, 0.65, 0.55, 0.22, 0.035, 0.45, 0.5, 0.08, 0.25, 0.3, 0.06, 0.09, 0.05, 0.6]
    )
    mu = z.copy()
    sd = scales.copy()
    shortlist = [z.copy()]
    for j in range(6):
        pop = np.vstack([mu, shortlist[-1], rng.normal(mu, sd, (20, len(z)))])
        pop[:, 4] = np.clip(pop[:, 4], 0.0, 1.0)
        pop[:, 14] = np.clip(pop[:, 14], 0.1, 5.0)
        scores = compare(a, pop, z, H, seed + 1000 * j, 448).mean(0)
        elite = pop[np.argsort(scores[1:])[:5]]
        shortlist.append(elite[0].copy())
        mu = 0.25 * mu + 0.75 * elite.mean(0)
        sd = np.maximum(0.15 * scales, 0.2 * sd + 0.8 * elite.std(0))
    pool = np.array(shortlist + [mu])
    y = compare(a, pool, z, a[0][0] - 4.0 / np.log(a[0][3]), seed + 11000, 4096)
    k = np.argmin(y.mean(0)[1:])

    return pool[k]


def solve526(d, i):
    a = inputs(d)
    p = d["parameters"]
    H = float(p["horizon"])
    cut = min(H, -7.0 / np.log(a[0][3]))
    lo, hi, step, far = envelope(a, p, 110)
    hi = refine(a, p, 70, 196, dict(lo=lo, hi=hi, step=step, far=far))
    mats = joint(d, masses(d))
    dim = (len(a[2]), 4, len(a[8]) + 1)
    size = int(np.prod(dim))
    train = training(
        a,
        lo,
        hi,
        step,
        far,
        np.eye(size).reshape((size,) + dim),
        H,
        cut,
        141720000 + 100000 * i,
        4096,
    )
    dist = train.mean(0).reshape(dim)
    dist -= dist[0, 0, 0]
    base, depart = coeff(a, cut, 44)
    par, _ = solve(a, profiles(a, 30, 10, 16, True), dist, base * 1.4, depart * 1.1, steps=1600)
    prof = profiles(a, 215, 92, 80, False)
    A, cost = map(np.asarray, zip(*(check(a, mats, prof, z, base, depart) for z in par)))
    del prof
    P, shift, offset = waiting(a, A, far, cut)
    obs = sample(a, lo, hi, step, far, P, shift, H, cut, 164000000 + 1000000 * i, 262144)
    lows = np.array([lower(x, 1.0e-9 / len(A)) - 1.0e-5 for x in obs.T]) - cost - offset
    a = extend(a)
    w = fit(a, i)
    end = min(H, int(np.ceil(-10.0 / np.log(a[0][3]))))
    data = many(a, w, float(end), 180100000 + 1000000 * i, 262144)
    pending = a[0][9] * a[0][3] ** end
    high = upper(d, data, end).min() + pending
    return dict(
        score=[max(lows), high],
        weights=w,
        candidate_lower=lows,
        pending_allowance=pending,
        method="release hazard and return trajectory",
    )
