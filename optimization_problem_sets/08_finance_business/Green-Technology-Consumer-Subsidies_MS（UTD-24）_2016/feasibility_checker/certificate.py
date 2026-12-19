"""Validate continuous, cyclic subsidy certificates without rounding the policy."""

import math
import numpy as np


def require(condition):
    if not condition:
        raise ValueError("Invalid cyclic subsidy certificate")


def verify(d, a, sol):
    require(set(sol) == {"cut", "centers", "length", "den", "rad"})
    require(all(v.dtype.kind in "iu" for v in sol.values()))
    require(all(sol[k].shape == () for k in ("cut", "den", "rad")))
    cut, scale, radius = (int(sol[k].item()) for k in ("cut", "den", "rad"))
    n = d["markets"]
    q = d["price_quantity_scale"]
    require(q == 1 << 20 and d["noise_scale"] == 32 and n == d["coverage_rows"] == d["subsidy_decisions"])
    require(0 <= cut < n and q <= scale <= 1 << 52 and scale % q == 0 and 0 < radius < scale)
    length, centers = sol["length"], sol["centers"]
    require(length.ndim == 1 and length.shape == centers.shape and 0 < len(length) <= n)
    require(length.min() >= 1 and length.max() <= n and sum(map(int, length)) == n)
    factor = scale // q
    unit = 1 << 76
    intercept, cost, noise1, noise2, quotas = (a[k] for k in (
        "intercept_ticks", "unit_cost", "shock_linear", "shock_quadratic", "quota_ticks"))
    require(all(x.shape == (n,) for x in (intercept, cost, noise1, noise2, quotas)))
    lower = upper = 0
    i = cut
    for chain, count in enumerate(length):
        v = int(centers[chain])
        left = right = lam_min = lam_max = 0
        for j in range(int(count)):
            # Successive sales are affine functions of a chain's first sale.
            c0 = int(cost[i])
            c = c0 * scale
            price = v + c
            intercept_i = int(intercept[i]) * factor
            a1, a2 = int(noise1[i]), int(noise2[i])
            h, b = 3 * (a1 + 2 * a2), 4 * a2
            require(v >= radius and c > 0 and a1 > 0 and a2 > 0)
            require(32 * (intercept_i - c) >= 12 * (a1 + a2) * scale)
            require(4 * h + 12 * b < 384 * c0 and 2 * h < 384 * c0)
            require(c + 2 * (v - radius) >= intercept_i and h >= b > 0)
            num = v * ((c + 2 * v - intercept_i) * 192 * price**3
                       + scale * c**2 * (h * price - b * c))
            value = num * unit // (192 * price**3 * scale**2)
            lower += value
            upper += value + 1

            def derivative(y):
                p = c + y
                raw = ((c - intercept_i + 4*y) * 192 * p**4
                       + scale * c**2 * (h*p*(p-2*y) - b*c*(p-3*y)))
                return raw * unit // (scale * 192 * p**4)

            lo, hi = derivative(v - radius), derivative(v + radius) + 1
            if j % 2 == 0:
                left += lo + 1
                right += hi - 1
            else:
                left -= hi - 1
                right -= lo + 1
            lam_min, lam_max = lo - lam_max, hi - lam_min
            quota = int(quotas[i]) * factor
            if j + 1 < count:
                require(lam_min > 0)
                v = quota - v
            else:
                following = int(centers[(chain + 1) % len(centers)])
                require(v + following - quota > 2 * radius)
            i = (i + 1) % n
        # Strict convexity, opposite derivative signs, positive active multipliers
        # and strict inactive slack establish the continuous KKT certificate.
        require(left < 0 < right)
        lower -= ((right - left + 2 * int(count)) * radius + scale - 1) // scale
    require(i == cut and 0 <= lower <= upper and upper - lower < unit // 10**9)
    return dict(passed=True, feasibility_passed=True, official_replay=False,
                category="certificate_verified", verification_scope="published_certificate",
                objective=math.nextafter(upper / unit, math.inf), objective_kind="certified_upper_bound",
                objective_sense="min", objective_interval=[math.nextafter(lower / unit, -math.inf),
                                                         math.nextafter(upper / unit, math.inf)])
