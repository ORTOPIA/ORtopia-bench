"""Continuous price upper bound for the two-period P0518 instances.

Run with python upper_bound.py INSTANCE_JSON [OUTPUT_JSON].
For each possible first product, optimize its price and each subsequent quote
on a grid. Catalog weights stay mixed after observing the product and purchase
bit. Rounded-up grid revenue plus a uniform interpolation error bounds every
continuous policy on the same information structure.
"""

import json
import sys
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction
from pathlib import Path

import numpy as np


def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def catalog(data):
    n = data["products"]
    rng = np.random.default_rng(data["seed"])
    for _ in range(1000):
        base = rng.permutation(n) % 3
        sign = rng.choice([-1, 1], size=n)
        labels = np.stack([base, (base + sign) % 3, (base - sign) % 3])
        partitions = [frozenset(tuple(np.flatnonzero(row == j)) for j in range(3))
                      for row in labels]
        if all(len(set(row)) == 3 for row in labels) and len(set(partitions)) == 3:
            break
    else:
        raise ValueError("Catalog reconstruction failed")
    context = rng.uniform(-1, 1, (2, n))
    visits = rng.uniform(.75, 1.25, n)
    return labels, context, visits / visits.sum()


def upper_bound(data):
    if (data["periods"] != 2 or data["price_interval"] != [1, 7]
            or data["latent_prior"] != [.23, .32, .45]
            or data["cluster_parameters"] != [[1.2, .65, -.43], [2.1, -.8, -.67], [.3, .9, -.29]]):
        raise ValueError("Unsupported pricing model")
    labels, context, visits = catalog(data)
    n = data["products"]
    scale, weight_scale, steps = 2**25, 2**32, 16
    prior = np.array([23, 32, 45], dtype=np.int64)
    prices = np.arange(steps, 7 * steps + 1, dtype=np.int64)
    count = len(prices)
    weights = np.array([ceil_fraction(Fraction(float(x)) * weight_scale) + 1 for x in visits],
                       dtype=np.int64)
    mass = Fraction(int(weights.sum()), weight_scale)
    if not (1 <= mass <= Fraction(1000001, 1000000)
            and 10 * scale * int(weights.sum()) < 2**63 and 8 * 100 * scale**2 < 2**63):
        raise ValueError("Probability scaling or overflow check failed")

    # Enclose each purchase probability on a dyadic grid. For |logit| < 8
    # the decimal rounding allowance exceeds the arithmetic error by many
    # orders of magnitude. The extra unit also covers the complement.
    prob = np.empty((2, 3, n, count), dtype=np.int64)
    with localcontext() as ctx:
        ctx.prec = 45
        params = [tuple(Decimal(str(x)) for x in row) for row in data["cluster_parameters"]]
        grid = [Decimal(int(x)) / steps for x in prices]
        for t in range(2):
            for k in range(3):
                for j in range(n):
                    a, b, slope = params[labels[k, j]]
                    intercept = a + b * Decimal(float(context[t, j]))
                    for i, price in enumerate(grid):
                        y = intercept + slope * price
                        if abs(y) >= 8:
                            raise ValueError("Logit outside rounding range")
                        padded = scale / (1 + (-y).exp()) + Decimal("1e-25")
                        prob[t, k, j, i] = int(padded.to_integral_value(rounding=ROUND_CEILING))

    terminal = ((prob[1] * prices + steps - 1) // steps).reshape(3, n * count)
    denom = 100 * scale
    total = 0
    for j in range(n):
        purchase = prob[0, :, j, :].T
        revenue = ((purchase @ prior) * prices + 100 * steps - 1) // (100 * steps)
        for likelihood in (purchase, scale + 1 - purchase):
            # Maximize after summing over catalogs. Each terminal quote is
            # shared across all catalogs consistent with this observation.
            future = ((likelihood * prior) @ terminal).reshape(count, n, count).max(axis=-1)
            per_product = (future + denom - 1) // denom
            revenue += (per_product @ weights + weight_scale - 1) // weight_scale
        total += int(weights[j]) * int(revenue.max())

    # For purchase probability s, |s'| <= .67/4 and |s''| <= .67^2/4.
    # With fixed terminal actions the initial payoff is s(p)(p+B1-B0)+B0,
    # |B1-B0| <= 7*mass. Terminal quotes add curvature from p*s(p).
    # The weighted sum is below 3.1, so interpolation costs at most 3.1 h²/8.
    # A maximum over actions preserves this upper chord inequality.
    slope = Fraction(67, 100)
    curvature = (mass * (slope / 2 + (7 + 7 * mass) * slope**2 / 4)
                 + mass**2 * (slope / 2 + 7 * slope**2 / 4))
    if curvature >= Fraction(31, 10):
        raise ArithmeticError("Insufficient interpolation allowance")
    bound = Fraction(total, scale * weight_scale) + Fraction(31, 80 * steps**2)
    return ceil_fraction(bound * 10**12) / 10**12


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    source = Path(sys.argv[1])
    value = upper_bound(json.loads(source.read_bytes()))
    result = json.dumps({"upper_bound": value}, allow_nan=False)
    if len(sys.argv) == 3:
        target = Path(sys.argv[2])
        if source.resolve() == target.resolve():
            raise ValueError("Use a separate file for the bound")
        target.write_text(result + "\n", encoding="utf8")
    else:
        print(result)
