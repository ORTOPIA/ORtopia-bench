import os
import time

START = time.monotonic()
SECONDS_LEFT = int(os.environ["ORTOPIA_SECONDS_LEFT"])
DEADLINE = START + SECONDS_LEFT

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "2"

import json
import sys
import warnings
from collections import Counter
from fractions import Fraction
from pathlib import Path

from scipy.optimize import OptimizeWarning, linprog
from scipy.sparse import coo_matrix


def q(value):
    return Fraction(str(value))


def recover_exact(sol, residuals, rows, rhs, budget, total, tolerance):
    """Find a rational point on the numerically identified active face."""
    if time.monotonic() > DEADLINE - 1.0:
        return None
    zero = {j for j, value in enumerate(sol) if abs(value) <= tolerance}
    pivots = {}

    def insert(coefficients, value):
        row = {j: a for j, a in coefficients.items() if a and j not in zero}
        while row:
            j = max(row)
            a = row.pop(j)
            if j not in pivots:
                pivots[j] = ({k: v / a for k, v in row.items()}, value / a)
                return True
            other, constant = pivots[j]
            value -= a * constant
            for k, v in other.items():
                entry = row.get(k, 0) - a * v
                if entry:
                    row[k] = entry
                else:
                    row.pop(k, None)
        return value == 0

    if not insert(budget, total):
        return None
    active = sorted(
        (i for i, s in enumerate(residuals) if abs(s) <= tolerance),
        key=lambda i: abs(residuals[i]),
    )
    for position, i in enumerate(active):
        if position % 64 == 0 and time.monotonic() > DEADLINE - 1.0:
            return None
        if not insert(rows[i], rhs[i]):
            return None

    vector = [Fraction(0)] * len(sol)
    for j, value in enumerate(sol):
        if j in pivots:
            row, constant = pivots[j]
            vector[j] = constant - sum(a * vector[k] for k, a in row.items())
        elif j not in zero:
            vector[j] = Fraction(float(value)).limit_denominator(10**8)
    return vector


def main():
    source, target = map(Path, sys.argv[1:3])
    data = json.loads(source.read_text(encoding="utf-8"))
    recourse = source.parent / "recourse.md"
    if recourse.is_file():
        recourse.read_text(encoding="utf-8")

    n = len(data["sku_ids"])
    b, c, lower, upper = (
        list(map(q, data[key])) for key in ("b", "c", "lower", "upper")
    )
    d, theta = q(data["d"]), q(data["theta"])
    scenarios = [tuple(map(q, row)) for row in data["u"]]
    counts = Counter(scenarios)
    S = len(scenarios)

    bounds, cost = [], []
    rows, rhs = [], []

    def var(nonnegative=False, weight=0):
        j = len(bounds)
        bounds.append((0, None) if nonnegative else (None, None))
        cost.append(float(weight))
        return j

    def vec(nonnegative=False):
        return [var(nonnegative) for _ in range(n)]

    def mat(nonnegative=False):
        return [vec(nonnegative) for _ in range(n)]

    def le(terms, bound=0):
        row = {}
        for j, a in terms:
            if a:
                row[j] = row.get(j, Fraction(0)) + a
        rows.append({j: a for j, a in row.items() if a})
        rhs.append(Fraction(bound))

    xidx = [var(True, -bi) for bi in b]
    betaidx = var(True, theta)
    budget = dict(zip(xidx, c))
    blocks = {}

    # A single recourse witness suffices for identical observations.
    # Alpha is unweighted inside the block; its price includes multiplicity / S.
    for u, count in counts.items():
        hi = [upper[j] - u[j] for j in range(n)]
        lo = [u[j] - lower[j] for j in range(n)]
        alpha = var(weight=Fraction(count, S))
        v = vec()  # v_i = y^0_i + sum_j Y_ij u_j
        yv = vec(True)
        w1 = var(True)
        e1, e2 = vec(True), vec(True)
        Y = mat()

        le([(alpha, -1), *zip(v, b), *zip(e1, hi), *zip(e2, lo)])
        le([(betaidx, -1), (w1, 1), *zip(yv, b)])
        for j in range(n):
            for sign in (-1, 1):
                le([(w1, -1), (e1[j], -sign), (e2[j], sign)]
                   + [(Y[i][j], sign * b[i]) for i in range(n)])

        groups = []
        for h in (0, 1):
            A, B = mat(True), mat(True)
            groups.append((h, A, B))
            for i in range(n):
                le([(v[i], -1), (xidx[i], h), *zip(A[i], hi), *zip(B[i], lo)],
                   h * u[i])
                for j in range(n):
                    for sign in (-1, 1):
                        # w2 and w3 can each be set to their upper bound yv.
                        le([(yv[i], -1), (Y[i][j], sign),
                            (A[i][j], sign), (B[i][j], -sign)],
                           -sign * h * int(i == j))
        blocks[u] = (hi, lo, e1, e2, Y, groups)

    def evaluate(vector):
        # Recompute the required epigraph values and common allowance
        # with exact arithmetic, using the proposed recourse witnesses.
        def nn(j):
            return max(Fraction(0), vector[j])

        allocation = [nn(j) for j in xidx]
        difference = d - sum(ci * xi for ci, xi in zip(c, allocation))
        if difference:
            candidates = [i for i in range(n) if c[i] and
                          allocation[i] + difference / c[i] >= 0]
            if not candidates:
                return None
            i = max(candidates, key=lambda k: abs(c[k]) * allocation[k])
            allocation[i] += difference / c[i]

        allowance = Fraction(0)
        appraisal = {}
        for u, (hi, lo, e1, e2, Yidx, groups) in blocks.items():
            a = [nn(j) for j in e1]
            z = [nn(j) for j in e2]
            Y = [[vector[j] for j in row] for row in Yidx]
            w1 = max(abs(sum(b[i] * Y[i][j] for i in range(n)) -
                         a[j] + z[j]) for j in range(n))
            v = [None] * n
            yv = [Fraction(0)] * n
            for h, Aidx, Bidx in groups:
                for i in range(n):
                    A = [nn(j) for j in Aidx[i]]
                    B = [nn(j) for j in Bidx[i]]
                    need = h * (allocation[i] - u[i]) + sum(
                        A[j] * hi[j] + B[j] * lo[j] for j in range(n)
                    )
                    v[i] = need if v[i] is None else max(v[i], need)
                    yv[i] = max(yv[i], max(
                        abs(Y[i][j] + A[j] - B[j] + h * int(i == j))
                        for j in range(n)
                    ))
            allowance = max(allowance, w1 + sum(b[i] * yv[i] for i in range(n)))
            appraisal[u] = (sum(bi * vi for bi, vi in zip(b, v)) +
                            sum(a[j] * hi[j] + z[j] * lo[j]
                                for j in range(n))) / S

        rho = [appraisal[u] for u in scenarios]
        objective = -sum(bi * xi for bi, xi in zip(b, allocation))
        objective += theta * allowance + sum(rho)
        return objective, allocation, allowance, rho

    best = None

    def consider(vector):
        nonlocal best
        candidate = evaluate(vector)
        if candidate is not None and (best is None or candidate[0] < best[0]):
            best = candidate

    # A simple feasible backup: zero Y and offsets, then reconstruct v and yv.
    if not d:
        consider([Fraction(0)] * len(bounds))
    else:
        for i, ci in enumerate(c):
            if ci and d / ci >= 0:
                initial = [Fraction(0)] * len(bounds)
                initial[xidx[i]] = d / ci
                consider(initial)

    ri, ci, entries = [], [], []
    for i, row in enumerate(rows):
        for j, value in row.items():
            ri.append(i)
            ci.append(j)
            entries.append(float(value))
    Aub = coo_matrix((entries, (ri, ci)), shape=(len(rows), len(bounds))).tocsc()
    Aeq = coo_matrix(([float(a) for a in c], ([0] * n, xidx)),
                     shape=(1, len(bounds))).tocsc()
    bub = list(map(float, rhs))

    for method in ("highs-ds", "highs-ipm"):
        limit = DEADLINE - time.monotonic() - 3.0
        if limit <= 0:
            break
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", OptimizeWarning)
            result = linprog(
                cost, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=[float(d)],
                bounds=bounds, method=method,
                options={"threads": 2, "time_limit": limit,
                         "primal_feasibility_tolerance": 1e-9,
                         "dual_feasibility_tolerance": 1e-9,
                         "ipm_optimality_tolerance": 1e-11},
            )
        if result.x is None:
            continue
        sol = result.x
        scale = 10**13
        consider([Fraction(round(float(value) * scale), scale) for value in sol])
        if result.success:
            for tolerance in (2e-10, 3e-9, 2e-8):
                exact = recover_exact(sol, result.ineqlin.residual, rows, rhs,
                                      budget, d, tolerance)
                if exact is not None:
                    consider(exact)
            if time.monotonic() < DEADLINE - 1.0:
                for denominator in (10**4, 10**6, 10**8):
                    consider([Fraction(float(value)).limit_denominator(denominator)
                              for value in sol])
            break

    if best is None:
        raise RuntimeError("No feasible allocation obtained")
    objective, allocation, allowance, rho = best
    output = {
        "problem_id": data["problem_id"],
        "schema_version": "benchmark.template.v1",
        "instance_sha256": "41e33ae92882a3c09f6a0dc681f69be762e7e8290eb3d953faa259c77029dd89",
        "decisions": {
            "x": [str(value) for value in allocation],
            "beta": str(allowance),
            "rho": [str(value) for value in rho],
        },
        "objective": float(objective),
    }
    target.write_text(json.dumps(output, separators=(",", ":"), allow_nan=False),
                      encoding="utf-8")


if __name__ == "__main__":
    main()
