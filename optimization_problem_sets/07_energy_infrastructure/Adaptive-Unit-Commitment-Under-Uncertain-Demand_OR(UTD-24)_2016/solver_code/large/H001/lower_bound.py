"""Certify a lower bound by an exact dual audit of hourly relaxations.
Usage: python lower_bound.py instance.json
Requires NumPy and SciPy. No stored multipliers or search tree are needed.
"""

import os

for k in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np, sys, json
from pathlib import Path
from scipy.optimize import milp, Bounds, LinearConstraint, linprog
from scipy.sparse import coo_matrix

source = Path(sys.argv[1])
instance = source.with_name(json.loads(source.read_bytes())["data_file"])
z = dict(np.load(instance, allow_pickle=False))
globals().update(z)
T, B = load.shape
M = len(bus)
sub = []
for mask in range(1, 1 << B):
    nodes = [i for i in range(B) if mask >> i & 1]
    if sum(parent[i] not in nodes for i in nodes) != 1:
        continue
    out = [i for i in range(1, B) if (i in nodes) != (int(parent[i]) in nodes)]
    units = [int(j) for j in range(M) if bus[j] in nodes]
    peaks = np.max(np.abs(impact[:, :, nodes].sum(axis=2)), axis=0)
    sub.append((nodes, out, units, peaks))


def block(first, last, estimate=False):
    lo = []
    hi = []
    ii = []
    jj = []
    kk = []
    lb = []
    ub = []
    cost = []
    varint = []

    def row(terms, l=-np.inf, h=np.inf):
        i = len(lo)
        lo.append(l)
        hi.append(h)
        for j, v in terms:
            if v:
                ii.append(i)
                jj.append(j)
                kk.append(v)

    def var(c, l=0, u=np.inf, binary=False):
        cost.append(c)
        lb.append(l)
        ub.append(u)
        varint.append(int(binary))
        return len(cost) - 1

    on = {}
    p = {}
    r = {}
    fm = {}
    ff = {}
    for t in range(first, last):
        for j in range(M):
            w = on[t, j] = var(fixed[j], 0, 1, True)
            x = p[t, j] = var(energy[j], 0, pmax[j])
            y = r[t, j] = var(0, 0, (pmax[j] - pmin[j]) / 2 if estimate else 100.0)
            row([(x, 1), (y, 1), (w, -pmax[j])], h=0)
            row([(x, 1), (y, -1), (w, -pmin[j])], l=0)
            if t == 0 and estimate:
                # Hour zero uses a separate startup relaxation to set the branching target.
                # Its objective is not used as a certified bound.
                a1 = var(startup[j], 0, 1)
                a2 = var(0, 0, 1)
                row([(w, 1), (a1, -1), (a2, 1)], initial[j], initial[j])
                row([(w, -1), (a1, 1)], h=0)
                row([(w, 1), (a2, 1)], h=1)
                row([(x, 1), (a1, -startup_ramp[j])], h=p0[j] + initial[j] * rampup[j])
                row([(x, -1), (a2, -shutdown_ramp[j]), (w, -rampdown[j])], h=-p0[j])
                row([(x, 1), (y, 1), (w, -pmax[j]), (a1, pmax[j] - startup_ramp[j])], h=0)
            if t == 0 and not estimate:
                if initial[j]:
                    row([(x, 1), (y, 1)], h=p0[j] + rampup[j] + 1.0e-9)
                    row([(x, 1), (y, -1), (w, -(p0[j] - rampdown[j] - 1e-9))], l=0)
                else:
                    row([(x, 1), (y, 1), (w, -startup_ramp[j])], h=0)
        for i in range(1, B):
            f = ff[t, i] = var(0, -line[i - 1], line[i - 1])
            h = fm[t, i] = var(0, 0, line[i - 1])
            for sg in [1, -1]:
                row([(f, sg), (h, 1)], h=line[i - 1])
        for i in range(B):
            terms = (
                [(p[t, j], 1) for j in range(M) if bus[j] == i]
                + [(ff[t, k], 1) for k in range(1, B) if parent[k] == i]
                + ([(ff[t, i], -1)] if i else [])
            )
            row(terms, load[t, i], load[t, i])
        for nodes, edges, units, req in sub:
            row(
                [(r[t, j], 1) for j in units] + [(fm[t, i], 1) for i in edges],
                l=req[t] if estimate else req[t] - 1e-8,
            )
            need = load[t, nodes].sum() + req[t] - sum(line[i - 1] for i in edges)
            if len(nodes) == 1:
                for mask in range(0, 7):
                    if (
                        sum(pmax[j] for k, j in enumerate(units) if mask >> k & 1)
                        < need - 1e-7
                    ):
                        row(
                            [(on[t, j], 1) for k, j in enumerate(units) if not mask >> k & 1],
                            l=1,
                        )
            required = 0
            amount = 0.0
            for q in sorted(pmax[units], reverse=True):
                if amount < need - 1e-7:
                    required += 1
                    amount += q
                else:
                    break
            if required > len(nodes):
                row([(on[t, j], 1) for j in units], l=required)
    mat = coo_matrix((kk, (ii, jj)), shape=(len(lo), len(cost))).tocsr()

    low = np.isfinite(lo)
    high = np.isfinite(hi)
    from scipy.sparse import vstack

    A = vstack([-mat[low], mat[high]], format="csr")
    b = np.r_[-np.array(lo)[low], np.array(hi)[high]]
    return np.array(cost), A, b, np.array(lb), np.array(ub), np.nonzero(varint)[0]


import warnings

warnings.filterwarnings("ignore", message="Unrecognized options.*")
from scipy.sparse import hstack

S = 1 << 110
D = S**3


def scale(v):
    x = math.ldexp(float(v), 110)
    assert math.isfinite(x) and x.is_integer()
    return int(x)


import math


def generate(m, target):
    cost, A, b, lb, ub, indices = m
    terms = []
    soft = hstack([A, -np.ones((A.shape[0], 1))], format="csr")

    def walk():
        res = linprog(
            np.r_[cost, 1e4],
            soft,
            b,
            bounds=np.r_[np.c_[lb, ub], [[0, np.inf]]],
            method="highs-ds",
            options={"threads": 1},
        )
        assert res.success
        binval = res.x[indices]
        frac = np.minimum(binval, 1 - binval)
        if res.fun >= target - 1e-7 or frac.max() < 1e-6:
            z = np.minimum(res.ineqlin.marginals, 0.0)
            terms.append([[int(j), float(z[j])] for j in np.nonzero(z)[0]])
            return
        ix = indices[np.argmax(frac)]
        assert lb[ix] == 0 and ub[ix] == 1
        terms.append(int(ix))
        ub[ix] = 0
        walk()
        ub[ix] = 1
        lb[ix] = 1
        walk()
        lb[ix] = 0

    walk()
    return terms


def verify(m, terms):
    cost, A, b, lb, ub, indices = m
    c = [scale(v) * S for v in cost]
    h = [scale(v) for v in b]
    v = [scale(t) for t in A.data]
    lower = [scale(t) for t in lb]
    upper = [scale(t) for t in ub]
    walk_terms = iter(terms)

    def walk():
        row = next(walk_terms)
        if isinstance(row, int):
            i = row
            assert i in indices and lower[i] == 0 and upper[i] == S
            upper[i] = 0
            left = walk()
            upper[i] = S
            lower[i] = S
            right = walk()
            lower[i] = 0
            return min(left, right)
        resid = c[:]
        base = 0
        for i, w in row:
            p = scale(w)
            assert p <= 0 and 0 <= i < len(b)
            base += p * h[i]
            for k in range(A.indptr[i], A.indptr[i + 1]):
                resid[A.indices[k]] -= p * v[k]
        return base * S + sum(r * (u if r < 0 else l) for r, l, u in zip(resid, lower, upper))

    result = walk()
    assert next(walk_terms, None) is None
    return result


def lower():
    # A numerical target only decides where to stop branching.
    # The integer audit bounds every leaf independently of this target.
    total = 0
    for hour in range(T):
        m = block(hour, hour + 1)
        cost, A, b, lb, ub, indices = block(hour, hour + 1, True)
        integrality = np.zeros(len(cost), int)
        integrality[indices] = 1
        guess = milp(
            cost,
            integrality=integrality,
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(A, -np.inf, b),
            options={"mip_rel_gap": 1e-5, "threads": 1},
        )
        if not guess.success:
            raise ArithmeticError(guess.message)
        tree = generate(m, guess.mip_dual_bound - 0.03)
        total += verify(m, tree)
    return total // D


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required for integer audit")
    print(lower())
