"""Compute the H001 lower bound from hourly crane-capacity prices.

Run python lower_bound.py INSTANCE_JSON. Requires NumPy and SciPy.
"""

import json, math, sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

p = Path(sys.argv[1])
d = json.loads(p.read_bytes())
with np.load(p.with_name(d["data_file"]), allow_pickle=False) as data:
    a = dict(data)

n, H, B, Q = [d[k] for k in ("ships", "hours", "berths", "cranes")]
assert (n, H, B, Q) == (400, 455, 12, 32)
work = a["work"]
m = a["qmin"]
M = a["qmax"]
due = a["due"]
w = a["weight"] * (1 + 2 * a["shore"] + a["scrubber"])


# Compute arrival ceilings using the exact binary values in the instance.
def release(i):
    departure = F(a["ETA"][i])
    for j in range(a["distance"].shape[1]):
        distance = F(a["distance"][i, j])
        vmax = F(a["vmax"][i, j])
        v0 = F(a["v0"][i, j])
        assert 0 < v0 <= vmax and distance > 0
        departure += distance * (1 / vmax - 1 / v0)
    return math.ceil(departure)


r = np.array([release(i) for i in range(n)])
slots = (work + M - 1) // M


def plan(L):
    # nonincreasing hourly capacity prices, remove duplicate pre-due hours
    first = np.maximum(due, r + slots)
    i, c = np.nonzero((np.arange(1, L + int(slots.max()) + 1)[None, :] >= first[:, None]))
    c += 1
    costs = w[i] * (c - due[i])
    row = np.arange(len(i))
    rows = [row]
    cols = [i]
    co = [np.ones(len(i))]
    for j in range(int(slots.max())):
        y = np.clip(work[i] - j * M[i], 0, M[i])
        t = c - j - 1
        gap = np.maximum(0, m[i] - (work[i] - (slots[i] - 1) * M[i]))
        y += np.where(j == slots[i] - 1, gap, np.where(j == slots[i] - 2, -gap, 0))
        ids = (y > 0) & (t < L)
        rows.append(row[ids])
        cols.append(t[ids] + n)
        co.append(-y[ids])
    rows.extend([len(i) + np.arange(L - 1)] * 2)
    cols.extend([n + np.arange(L - 1), n + np.arange(1, L)])
    co.extend([-np.ones(L - 1), np.ones(L - 1)])
    A = sparse.coo_matrix(
        (np.concatenate(co), (np.concatenate(rows), np.concatenate(cols))),
        shape=(len(i) + L - 1, n + L),
    ).tocsc()
    z = linprog(
        np.r_[-np.ones(n), np.r_[np.zeros(r.min()), np.full(L - r.min(), Q)]],
        A_ub=A,
        b_ub=np.r_[costs, np.zeros(L - 1)],
        method="highs-ipm",
    )
    if not z.success:
        raise ArithmeticError(z.message)
    return z.x[n:]


# With nonincreasing hourly prices, move each ship's work as late as possible
# at every candidate completion time. Then subtract the aggregate crane budget.
scale = 10**8
prices = plan(310)
pi = np.zeros(H, dtype="i8")
pi[: len(prices)] = np.rint(scale * prices).astype("i8")
pi[: int(min(r))] = 0
assert min(pi) >= 0 and max(pi) < 100 * scale and np.diff(pi[int(min(r)) :]).max() <= 0
total = 0
for i in range(n):
    weights = [int(M[i])] * (slots[i] - 1) + [int(work[i] - (slots[i] - 1) * M[i])]
    if weights[-1] < m[i]:
        weights[-2] -= int(m[i]) - weights[-1]
        weights[-1] = int(m[i])
    assert min(weights) >= m[i] and max(weights) <= M[i] and sum(weights) == work[i]

    def cost(c):
        return int(w[i]) * max(0, c - int(due[i])) * scale + sum(
            y * int(pi[c - j - 1]) for j, y in enumerate(weights)
        )

    total += min(cost(c) for c in range(int(r[i] + slots[i]), H + 1))
res = total - Q * sum(map(int, pi))
print(json.dumps(dict(lower_bound=math.ceil(F(res, scale)))))
