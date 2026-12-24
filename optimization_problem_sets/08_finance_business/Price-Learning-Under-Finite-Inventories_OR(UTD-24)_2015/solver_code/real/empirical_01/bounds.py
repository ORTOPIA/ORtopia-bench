import math
from decimal import Decimal as D, localcontext

def logistic(z):
    if z >= 0.0:
        e = math.exp(-z)
        return 1.0 / (1.0 + e)
    e = math.exp(z)
    return e / (1.0 + e)

def optimum_price(beta0, beta1, continuation):
    """Maximize logistic(beta0+beta1*p) * (p-continuation) on [pl, ph]."""
    lo, hi = optimum_price.bounds

    def gain(price):
        return logistic(beta0 + beta1 * price) * (price - continuation)

    def derivative(price):
        q = logistic(beta0 + beta1 * price)
        return q + beta1 * q * (1.0 - q) * (price - continuation)
    d_lo = derivative(lo)
    d_hi = derivative(hi)
    if d_lo <= 0.0:
        return lo
    if d_hi >= 0.0:
        return hi
    left, right = (lo, hi)
    for _ in range(90):
        mid = (left + right) * 0.5
        if derivative(mid) > 0.0:
            left = mid
        else:
            right = mid
    return (left + right) * 0.5

def solve(instance):
    C = int(instance['C'])
    S = int(instance['S'])
    T = int(instance['T'])
    pl = float(instance['p_l'])
    ph = float(instance['p_h'])
    true_beta0, true_beta1 = map(float, instance['environment']['beta_true'])
    beta0 = (float(instance['beta_l'][0]) + float(instance['beta_u'][0])) * 0.5
    beta1 = (float(instance['beta_l'][1]) + float(instance['beta_u'][1])) * 0.5
    optimum_price.bounds = (pl, ph)
    value = [[0.0 for _ in range(S + 2)] for _ in range(C + 1)]
    prices = [[pl for _ in range(S + 1)] for _ in range(C + 1)]
    for s in range(S, 0, -1):
        for c in range(1, C + 1):
            continuation = value[c][s + 1] - value[c - 1][s + 1]
            price = optimum_price(beta0, beta1, continuation)
            q = logistic(beta0 + beta1 * price)
            prices[c][s] = price
            value[c][s] = value[c][s + 1] + q * (price - continuation)
    expected = 0.0
    state_mass = {C: 1.0}
    action_table = []
    for season in range(1, T + 1):
        state_mass = {C: 1.0}
        for s in range(1, S + 1):
            next_mass = {}
            for c, mass in state_mass.items():
                price = prices[c][s] if c > 0 else pl
                action_table.append({'season_period': s, 'inventory': c, 'price': price})
                if c == 0:
                    next_mass[0] = next_mass.get(0, 0.0) + mass
                    continue
                q = logistic(true_beta0 + true_beta1 * price)
                expected += mass * q * price
                next_mass[c - 1] = next_mass.get(c - 1, 0.0) + mass * q
                next_mass[c] = next_mass.get(c, 0.0) + mass * (1.0 - q)
            state_mass = next_mass
    return action_table

def compute_bounds(instance):
    with localcontext() as ctx:
        ctx.prec = 60
        C = instance
        a, b = map(lambda k: D(str(k)), C['environment']['beta_true'])
        prices = {(x['season_period'], x['inventory']): D(str(x['price'])) for x in solve(C)}

        def sale(p):
            return 1 / (1 + (-a - b * p).exp())
        V = [D(0)] * 4
        U = [D(0)] * 4
        for j in range(8, 0, -1):
            newU = U.copy()
            newV = V.copy()
            for i in range(1, 4):
                l = D(str(C['p_l']))
                u = D(str(C['p_h']))
                pp = prices.get((j, i), l)
                assert l <= pp <= u
                newV[i] = V[i] + sale(pp) * (pp + V[i - 1] - V[i])
                for _ in range(120):
                    mid = (l + u) / 2
                    if 1 + b * (1 - sale(mid)) * (mid + U[i - 1] - U[i]) > 0:
                        l = mid
                    else:
                        u = mid
                newU[i] = U[i] + sale(l) * max(0, u + U[i - 1] - U[i])
            U = newU
            V = newV
        return {'lower_bound': V[-1] * 4, 'upper_bound': U[-1] * 4}
