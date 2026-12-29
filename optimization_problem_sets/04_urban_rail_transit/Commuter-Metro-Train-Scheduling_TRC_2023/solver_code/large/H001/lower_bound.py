"""Compute the P0154 large-case lower bound from the timetable and section lengths.

Usage: python lower_bound.py INSTANCE_JSON [OUTPUT_JSON]
Requires NumPy and SciPy. Only integer arithmetic is used to price the final bound.
"""

import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def separation(runtime, length, moving, data):
    """Minimum departure lags for all ordered pairs of trains in one direction."""
    n = len(runtime)
    times = np.column_stack((np.zeros(n, dtype=np.int64), runtime.cumsum(axis=1)))
    clearance = data["clearance"]
    gap = np.full((n, n), data["hmin"], dtype=np.int64)
    fixed = np.flatnonzero(~moving)
    for s in fixed:
        # A reversed order would require the follower to clear this section
        # before the leader enters it. Rule it out before extending the lag.
        reverse = gap + times[None, :, s + 1] + clearance - times[:, None, s]
        if reverse.min() <= 0:
            raise ValueError("The data allow changes of order on a fixed section")
        gap = np.maximum(gap, times[:, None, s + 1] + clearance - times[None, :, s])

    brake = Fraction(str(data["emergency"]))
    for s in fixed:
        if s + 1 == len(moving) or moving[s + 1]:
            continue
        # The leader's exit from s+1 precedes the follower's exit from s.
        # During overlap, cruise speed is at least length divided by runtime.
        # Without overlap the whole runtime separates the two exits.
        numerator = brake.denominator * length[s]
        denominator = brake.numerator * runtime[:, s]
        braking = clearance + (numerator + denominator - 1) // denominator
        guard = np.minimum(braking, runtime[:, s])
        gap = np.maximum(gap, times[:, None, s + 2] + guard - times[None, :, s + 1])
    return gap


def departure_bound(gap):
    """Choose node potentials with a linear program and certify their value."""
    n = len(gap)
    if n <= 1:
        return 0
    i, j = np.where(~np.eye(n, dtype=bool))
    u, k = np.indices((n, n)).reshape(2, -1)
    a = np.arange(len(i))
    b = np.arange(len(k)) + len(i)
    # Variables are potentials p, row minima m and assignment duals x, y.
    # m[i] <= gap[i,j] + p[j] - p[i].  x[i] + y[k] <= k * m[i].
    matrix = coo_matrix(
        (
            np.r_[np.ones(2 * len(i)), -np.ones(len(i)), np.ones(2 * len(k)), -k],
            (np.r_[a, a, a, b, b, b], np.r_[i, n + i, j, 2 * n + u, 3 * n + k, n + u]),
        ),
        shape=(len(i) + len(k), 4 * n),
    ).tocsr()
    cost = np.r_[np.ones(n), np.zeros(n), -np.ones(2 * n)]
    bounds = [(0, None)] * n + [(None, None)] * (2 * n) + [(0, 0)] + [(None, None)] * (n - 1)
    lp = linprog(
        cost, matrix, np.r_[gap[i, j], np.zeros(len(k))], bounds=bounds, method="highs-ds"
    )
    if not lp.success:
        raise RuntimeError(lp.message)

    # Every potential vector gives a valid bound. Round it first, then recompute
    # all row minima exactly. The smallest adjusted gaps get the highest weights.
    p = [round(float(v)) for v in lp.x[:n]]
    rows = [min(int(gap[i, j]) + p[j] - p[i] for j in range(n) if i != j) for i in range(n)]
    return n * min(p) - sum(p) + sum((n - 1 - i) * v for i, v in enumerate(sorted(rows)))


def lower_bound(source):
    info = json.loads(source.read_bytes())
    with np.load(source.with_name(info["data_file"]), allow_pickle=False) as arrays:
        runtime = arrays["runtime"].astype(np.int64)
        direction = arrays["direction"]
        length = arrays["length"].astype(np.int64)
        moving = arrays["moving"].astype(bool)
    total = int(runtime.sum())
    for group in np.unique(direction):
        total += departure_bound(separation(runtime[direction == group], length, moving, info))
    return total


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    source = Path(sys.argv[1])
    result = json.dumps({"lower_bound": lower_bound(source)})
    if len(sys.argv) == 3:
        output = Path(sys.argv[2])
        if source.resolve() == output.resolve():
            raise ValueError("Use a separate output path")
        output.write_text(result + "\n", encoding="utf-8")
    else:
        print(result)
