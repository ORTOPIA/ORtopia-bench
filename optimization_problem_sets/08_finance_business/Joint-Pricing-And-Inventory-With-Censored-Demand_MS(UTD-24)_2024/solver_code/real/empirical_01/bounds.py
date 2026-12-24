from fractions import Fraction as F

def compute_bounds(instance):
    num = lambda x: F(str(x))
    C = instance
    fit = C['fit']
    a, b, w = [num(fit[k]) for k in ['intercept', 'decrease', 'residual_abs_median']]
    g, h, pl, ph = [num(C[k]) for k in ['lost_sales_penalty', 'holding_cost', 'price_lower', 'price_upper']]

    def Q(t):
        return F(1, 2) - 3 * t / (4 * w) + t ** 3 / (4 * w ** 3)

    def L(t):
        return 0 if t >= w else -t if t <= -w else 3 * w / 16 - t / 2 + 3 * t ** 2 / (8 * w) - t ** 4 / (16 * w ** 3)

    def P(t):
        return (a - L(t)) / (2 * b)

    def phi(t):
        return (P(t) + h + g) * Q(t) - h

    def reward(t, v):
        return v * (a - b * v) - h * t - (v + g + h) * L(t)
    assert pl < P(-w) < P(w) < ph and pl + g > h and (pl + g + h > w / (2 * b))
    lo, hi = (F(0), w)
    for _ in range(92):
        mid = (lo + hi) / 2
        if phi(mid) > 0:
            lo = mid
        else:
            hi = mid
    ub = 12 * (reward(lo, P(lo)) + (hi - lo) * (ph + g + h))
    price, stock = (P(lo), a - b * P(lo) + lo)
    v2 = 12 * reward(lo, price)
    return {'lower_bound': v2, 'upper_bound': ub}
