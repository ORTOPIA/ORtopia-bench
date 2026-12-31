"""Additional continuous-domain relaxations and feasible policies."""

from math import exp, sqrt, pi, log
from scipy.integrate import quad
from scipy.special import ndtr, log_ndtr
from scipy.optimize import brentq, minimize_scalar
from diffusion import solve531


def inventory(d, i):
    p = d["parameters"]
    lag = p["lead_time"]
    mu = p["brownian_drift"]
    var = p["brownian_variance_rate"]
    r = p["discount_rate"]
    up, down = p["upward_unit_cost"], p["downward_unit_cost"]
    pos, neg = [p["holding_cost"][key + "_slope"] for key in ("positive", "negative")]
    a = r * up * exp(r * lag)
    assert a < neg and down > 0
    profile = p["initial_profile"]
    opening = profile["initial_content"]
    receipts = profile["receipts"]
    assert all(0 < item["due_time"] <= lag for item in receipts)
    x = opening + sum(q["amount"] for q in receipts)
    alpha = (sqrt(mu * mu + 2 * r * var) - mu) / var
    beta = (sqrt(mu * mu + 2 * r * var) + mu) / var
    sd = sqrt(lag * var)

    def smooth(z):
        # E[(z+W_lag+M)^+] and its derivative for independent M~Exp(alpha).
        m = z + mu * lag
        v = m / sd
        prob = ndtr(v) + exp(alpha * m + 0.5 * (alpha * sd) ** 2 + log_ndtr(-v - alpha * sd))
        return m * ndtr(v) + sd * exp(-0.5 * v * v) / sqrt(2 * pi) + prob / alpha, prob

    def evaluate(c, barrier=None):
        b = brentq(lambda z: (neg + c) * smooth(z)[1] - neg + a, -80.0, 80.0)
        if barrier is not None:
            b = barrier

        def future(y):
            return (neg + c) * smooth(y)[0] - neg * (y + mu * lag + 1 / alpha)

        def tail(y):
            distance = max(y - b, 0.0)
            p_hit = exp(-beta * distance)
            u = max(b - y, 0.0) + p_hit / beta
            integral = quad(
                lambda n: beta * exp(-beta * n) * future(y - n), 0, distance, epsabs=1.0e-11
            )[0]
            return exp(-r * lag) / r * (integral + p_hit * future(b) + a * u)

        times = sorted({0.0, lag, *[q["due_time"] for q in receipts]})

        def first(removal):
            cost = 0.0
            for t0, t1 in zip(times, times[1:]):
                level = (
                    opening - removal + sum(q["amount"] for q in receipts if q["due_time"] <= t0)
                )

                def g(t):
                    m = level + mu * t
                    s = sqrt(var * t)
                    return exp(-r * t) * (
                        (neg + c) * (m * ndtr(m / s) + s * exp(-0.5 * (m / s) ** 2) / sqrt(2 * pi))
                        - neg * m
                    )

                cost += quad(g, t0, t1, epsabs=1.0e-11)[0]
            return cost

        def total(z):
            return down * z + first(z) + tail(x - z)

        if c < pos:
            return total(0), b, 0.0
        if opening < 0:
            return total(0), b, 0.0
        v = minimize_scalar(total, bounds=(0.0, max(1.0, x + 5)), method="bounded")
        return min((total(0), b, 0.0), (v.fun, b, v.x))

    assert r * down < pos
    lo, low_barrier, _ = evaluate(r * down)
    h = log((pos + neg) / (pos - r * down)) / beta

    def cost(b):
        hi, b, z = evaluate(pos, b)

        def saving(v):
            return (pos - r * down - (pos + neg) * exp(-beta * v)) * smooth(max(b, x - z) - v)[1]

        hi -= exp(-r * lag) / r * quad(saving, h, 80.0, epsabs=1.0e-11)[0]
        return hi, b, z

    if x < 0:
        opt = minimize_scalar(lambda t: cost(t)[0], bounds=(-2.0, 0.0), method="bounded")
        hi, b, z = cost(opt.x)
    else:
        hi, b, z = cost(None)

    evidence = dict(barrier=low_barrier)
    from scipy.optimize import minimize

    if x < 0:
        assert x <= low_barrier

        def priced(z):
            t, A = z
            m = lag * mu
            q = ndtr(t) * exp(-r * lag)
            A = (
                A
                * 0.99999
                * min(
                    (neg + r * down) / (1 - q),
                    (pos - r * down) / q,
                    (a + r * down - 0.01) / (ndtr(t) - q),
                )
            )
            c = r * down + A * q
            assert c <= pos + 1e-8 and c - A >= -neg

            def fn(y):
                v = (-y - m) / sd
                j = min(v, t)
                lt = exp(alpha * (y + m) + 0.5 * (alpha * sd) ** 2 + log_ndtr(j - alpha * sd))
                pp = ndtr(t) - ndtr(j)
                norm = lambda z: exp(-0.5 * z * z) / sqrt(2 * pi)
                value = (y + m) * pp + sd * (norm(j) - norm(t)) + (pp + lt) / alpha
                return (value, pp + lt)

            b = brentq(lambda z: (neg + c) * smooth(z)[1] - A * fn(z)[1] - neg + a, -20.0, 20.0)
            if b < x:
                return 0, 0
            val = (
                (neg + c) * smooth(b)[0]
                - A * fn(b)[0]
                - neg * (b + mu * lag + 1 / alpha)
                + a * (b - x + 1 / beta)
            )

            def gradcost(y):
                return (
                    (neg + r * down) * smooth(y)[0]
                    - neg * (y + mu * lag + 1 / alpha)
                    + a * (y - x + 1 / beta)
                )

            return exp(-r * lag) / r * (val - gradcost(low_barrier)), b

        v = minimize(lambda z: -priced(z)[0], [-1.0, 0.95], bounds=[(-4.0, 0.5), (0.0, 1.0)])
        gain, bar = priced(v.x)
        if gain > 0:
            q = ndtr(v.x[0]) * exp(-r * lag)
            amplitude = (
                v.x[1]
                * 0.99999
                * min(
                    (neg + r * down) / (1 - q),
                    (pos - r * down) / q,
                    (a + r * down - 0.01) / (ndtr(v.x[0]) - q),
                )
            )
            lo += gain
            evidence = dict(
                barrier=bar, standard_cut=v.x[0], amplitude=amplitude, high=r * down + amplitude * q
            )
    baseline = solve531(d, i)
    policy = dict(
        rule="discard at 0, order to lower barrier ignoring later disposal, reflect down from lag",
        discard=z,
        barrier=b,
        upper_from_lag=h,
    )
    if baseline["score"] < hi:
        hi = baseline["score"]
        policy = baseline["policy"]
    if opening >= h:
        # At each receipt remove the entire amount immediately. The remaining
        # path is a Brownian upper reflection, started above the barrier.
        alt = down * (opening + sum(q["amount"] * exp(-r * q["due_time"]) for q in receipts))
        # The cumulative upper regulator at an independent exponential time
        # includes the Brownian maximum after the initial removal.
        alt += down / alpha
        alt += ((pos - r * down) * h - pos / beta + (neg + pos) * exp(-beta * h) / beta) / r
        if alt < hi:
            hi = alt
            policy = dict(rule="discard receipts and reflect down from time 0", upper=h)
    assert 0 < lo <= hi
    return dict(
        kind="inventory_bounds_numeric",
        score=[lo - 1e-7, hi + 1e-7],
        policy=policy,
        dual=evidence,
        impulse_cost=baseline["score"],
    )
