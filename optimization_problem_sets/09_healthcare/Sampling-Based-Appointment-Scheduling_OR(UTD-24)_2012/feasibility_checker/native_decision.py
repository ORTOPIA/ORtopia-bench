"""Replay the submitted policy independently of its optimality claim."""

from fractions import Fraction
import numpy as np


def evaluate(x, p):
    w = p["witness"]
    A = w["appointments"]
    n = len(x["u"])
    maxima = np.asarray(x["maxima"])
    if len(A) != n + 1 or any(type(a) is not int for a in A):
        raise ValueError("Expected n+1 integer appointments")
    r = np.random.Generator(np.random.PCG64(x["seed"]))
    new = r.integers(0, maxima + 1, (x["extra_histories"], n)).astype(np.int16)
    new[r.integers(2, size=len(new)) == 1] = maxima
    obs = np.concatenate((np.array(x["original_history"], dtype=np.int16), new))
    vals, freq = np.unique(obs, axis=0, return_counts=True)
    N = len(obs)
    nu = 1 << (n + 1)
    occ = np.zeros(nu, dtype=np.int64)
    linear = np.zeros(n + 1, dtype=np.int64)
    # Prefix totals give S_i = cumulative duration + max_j(A_j - cumulative_duration_before_j).
    prefix = np.zeros(len(vals), dtype=np.int64)
    mx = prefix.copy()
    face = np.ones(len(vals), dtype=np.int64)
    obj = 0
    prefix_count = 0
    sep = np.zeros(len(vals) - 1, dtype=bool)
    for i, t in enumerate(vals.T):
        sep |= t[1:] != t[:-1]
        prefix_count += int(np.sum(sep)) + 1
        prefix += t
        y = A[i + 1] - prefix.astype(object)
        gap = y - mx
        u = x["u"][i]
        o = x["o"][i]
        obj += int(np.dot(freq, np.where(gap >= 0, u * gap, -o * gap)))
        face = np.where(y > mx, 1 << (i + 1), np.where(y == mx, face | (1 << (i + 1)), face))
        mx = np.maximum(mx, y)
        g = o + u - (x["u"][i + 1] if i + 1 < n else 0)
        if g < 0:
            return {"passed": False}
        occ += g * np.bincount(face, weights=freq, minlength=nu).astype(np.int64)
        linear[i] -= N * u
        linear[i + 1] += N * (u - g)
    # Derivative of a set includes a max-term exactly when its active face intersects the set.
    total = int(occ.sum())
    labels = np.arange(nu, dtype=np.int64)
    gain = np.zeros(nu, dtype=np.int64)
    for i, co in enumerate(linear):
        bit = 1 << i
        yes = (labels & bit) != 0
        occ[yes] += occ[labels[yes] ^ bit]
        gain[yes] += co
    least = int(np.min(total + gain - occ[(nu - 1) ^ labels]))
    cost = Fraction(obj, N)
    nv = n + prefix_count
    nc = prefix_count
    return decision(
        float(cost),
        A[0] == 0,
        least == 0,
        least == w["minimum_binary_direction"] and cost == Fraction(w["empirical_exact"]),
        nv,
        nc,
        "Expected first appointment at time zero",
    )


def decision(value, feasible, optimal, consistent, variables, constraints, violation, optimum=None):
    return dict(
        attained=value,
        feasible=bool(feasible),
        consistent=bool(consistent),
        optimal=None if optimal is None else bool(optimal),
        variables=variables,
        constraints=constraints,
        violation=violation,
        optimum=optimum,
    )
