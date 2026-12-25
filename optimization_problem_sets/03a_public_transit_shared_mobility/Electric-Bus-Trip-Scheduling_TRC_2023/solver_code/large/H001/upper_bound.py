"""Compute the H001 profit upper bound using a time-expanded fleet relaxation.

Run with the path of instance.json as argument. SciPy proposes dual prices.
Each variable pays its full positive reduced-cost residual at its upper limit,
so numerical optimality of the relaxation is not required.
"""

import hashlib
import json
import sys
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

instance = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(instance.parents[3] / "feasibility_checker"))
import bus274

d = json.loads(instance.read_bytes())
data = instance.with_name("data.npz")
if hashlib.sha256(data.read_bytes()).hexdigest() != d["array_sha256"]:
    raise ValueError("Wrong data file for the selected instance")
a = dict(np.load(data, allow_pickle=False))
U, V, kind, ref, tick, drive, pay = bus274.network(d, a)
K, T, n = d["buses"], d["horizon"], d["stops"]
act, cap, se, em = (
    a[f] for f in ("activation", "battery", "service_rate", "empty_rate")
)
D = len(a["approach"])
if a["approach"].min() < 1:
    raise ValueError("Each depot leg must consume at least one tick")


def model():
    # Each active vehicle needs at least two empty travel ticks (out and back).
    # For each nonnegative price, maximize a weighted sum over its battery budget.
    empty = np.arange(int(np.max(cap // em)) + 1)
    slack = cap[:, None] - em[:, None] * empty
    window = T - a["trip"] - d["dwell_ticks"] + 1
    ll = window // a["max_gap"]
    hh = (window - 1) // a["min_gap"] + 1
    N = len(U)
    cm = np.r_[pay, -act].astype(np.int64)
    llp = np.zeros(len(cm), np.int64)
    hhp = np.r_[np.where(kind == 0, 0, np.where(kind == 4, 1, K)), np.ones(K, int)]
    rec = []
    rows = []
    cols = []
    rhs = []
    sign = []

    def add(ix, vals, r=0, equal=False):
        if len(ix) == 0:
            return
        rows.extend([len(rhs)] * len(ix))
        cols.extend(ix)
        rec.extend(vals)
        rhs.append(r)
        sign.append(equal)

    for i in range(n * (T + 1)):
        js = np.where(U == i)[0]
        ks = np.where(V == i)[0]
        add(np.r_[js, ks], [1] * len(js) + [-1] * len(ks), equal=True)
    for i in range(D):
        ix = np.where((ref == i) & ((kind == 1) | (kind == 2)))[0]
        add(ix, np.where(kind[ix] == 1, 1, -1), equal=True)
    js = np.where(kind == 1)[0]
    add(np.r_[js, N + np.arange(K)], [1] * len(js) + [-1] * K, equal=True)
    for i in range(len(a["origin"])):
        ix = np.where((kind == 4) & (ref == i))[0]
        assert np.array_equal(tick[ix], np.arange(len(ix)))
        for t, l in [(1, int(a["min_gap"][i])), (-1, int(a["max_gap"][i]))]:
            for u0 in range(len(ix) - l + 1):
                add(ix[u0 : u0 + l], [t] * l, t)
        add(ix, [1] * len(ix), hh[i])
        add(ix, [-1] * len(ix), -ll[i])
    # use a small set of price inequalities plus exact depot k and flow
    for j in [0, 10, 12, 14, 16, 18, 20, 22, 26, 30, 35, 40, 50, 70, 90]:
        gains = 100 * (slack // se[:, None]) + (40 + j) * empty
        gains[(slack < 0) | (empty < 2)] = -1
        ix = np.where(drive != 0)[0]
        add(
            np.r_[ix, N + np.arange(K)],
            np.r_[drive[ix] * np.where(kind[ix] == 4, 100, 40 + j), -gains.max(axis=1)],
        )
    A = sparse.csr_matrix(
        (np.array(rec, dtype="int64"), (rows, cols)), shape=(len(rhs), len(cm))
    )
    return cm, A, np.array(rhs), np.array(sign), llp, hhp


def upper_bound():
    c, A, b, eq, l, h = model()
    res = linprog(
        -c, A[~eq], b[~eq], A[eq], b[eq], bounds=list(zip(l, h)), method="highs-ds"
    )
    if not res.success:
        raise RuntimeError(res.message)
    y0 = np.zeros(len(b))
    y0[eq] = -res.eqlin.marginals
    y0[~eq] = np.maximum(0, -res.ineqlin.marginals)
    Q = 10**8
    y = np.rint(y0 * Q).astype(np.int64)
    assert (y[~eq] >= 0).all() and abs(y).max() < 10**11
    assert (
        int(np.abs(A).sum(axis=0).max()) * int(abs(y).max()) + Q * int(abs(c).max())
        < 2**63
    )
    rem = c * Q - A.T @ y
    ans = sum(int(x) * int(v) for x, v in zip(y, b)) + sum(
        int(z) * (int(hi) if z > 0 else int(lo)) for z, lo, hi in zip(rem, l, h)
    )
    # Integral profit permits downward rounding after the complete correction.
    return ans // Q


if __name__ == "__main__":
    print(upper_bound())
