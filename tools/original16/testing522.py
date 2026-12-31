"""Two least-distinguishable revenue peaks and a feedback-uniform testing bound."""


def certify(p, values):
    from fractions import Fraction as F
    from math import isqrt, factorial

    l, a, b, c, d = map(F, values)
    x = int(p["initial_inventory"])
    alpha = F(str(p["demand_slope_lower"])) / x
    beta = F(str(p["demand_slope_upper"])) / x
    peak = F(str(p["minimum_peak_revenue_rate"])) / x
    cap = F(str(p["demand_rate_bound"])) / x
    assert 5 < l < 10 and 0 < a < c <= 1 and 0 < d < b <= 1 and 10 * b > l * a and l * c > 10 * d
    assert min(10 * b, l * c) >= peak
    m = (1 / b - 1 / a) / (10 - l)
    n = (1 / d - 1 / c) / (10 - l)
    for u, v, s in [(a, b, m), (c, d, n)]:
        assert alpha <= s * v * v <= s * u * u <= beta
        assert u + alpha * (l - 5) <= cap and u >= l * alpha
    # sqrt(A) - sqrt(B) increases to the right of l. On the left
    # the curves have the same additive slope, decreasing separation.
    assert n * n * c**3 >= m * m * a**3 and n * n * d**3 >= m * m * b**3
    # Prior giving equal weighted losses at the two optimal prices.
    u = 1 - l * a / (10 * b)
    w = 1 - 10 * d / (l * c)
    r = w / (u + w)
    R = max(b / d, c / a)

    def rootlo(q):
        return F(isqrt(q.numerator * 10**32 // q.denominator), 10**16)

    K = x * max(a + c - 2 * rootlo(a * c), b + d - 2 * rootlo(b * d))
    assert 0 < K < 4
    # Integrated Gaussian overlap. Even Taylor truncation is an upper
    # bound on exp(-z). The elementary pi lower bound is 3.14159.
    series = sum((-K / 2) ** j / (factorial(j) * (2 * j + 1) * (j + F(3, 2))) for j in range(17))
    assert series > 0
    integral = 1 - (rootlo(2 * K / F("3.14159")) + F(1, 10**16)) * series
    remainder = R * R * (R - 1) / 6
    bound = r * u * (integral - remainder)
    assert 0 < bound < 1
    L = bound.numerator * 10**13 // bound.denominator
    return dict(
        knots=values,
        x=x,
        peak=[str(10 * b), str(l * c)],
        weight=str(r),
        ratio=str(R),
        variation=str(K),
        gaussian=float(integral),
        remainder=float(remainder),
        lower=L / 10**13,
        numerator=str(bound.numerator),
        denominator=str(bound.denominator),
    )
