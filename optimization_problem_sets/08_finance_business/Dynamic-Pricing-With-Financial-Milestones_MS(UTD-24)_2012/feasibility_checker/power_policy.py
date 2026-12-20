"""Replay a submitted constant-price policy for power-law demand.

After stockout the price is p_bar, so sales are a capped thinned Poisson
process. The cap bounds revenue by C*p_bar on every path. All shortfall
penalties are nonnegative. The global bound does not assert optimality.
"""
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, localcontext
from fractions import Fraction
import hashlib
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def num(x):
    require(type(x) in (int, float, Decimal), "Expected a finite number")
    return Fraction(str(x))


def exp_bounds(mu):
    """Enclose exp(-mu). Decimal.exp is correctly rounded to nearest."""
    with localcontext() as ctx:
        ctx.prec = 72
        ctx.rounding = ROUND_FLOOR
        lower = Decimal(-mu.numerator) / mu.denominator
        ctx.rounding = ROUND_CEILING
        upper = Decimal(-mu.numerator) / mu.denominator
        return Fraction(lower.exp().next_minus()), Fraction(upper.exp().next_plus())


def verify(path, row):
    data = json.loads(path.read_bytes(), parse_float=Decimal)
    require(row.get("status") == "certified_global_interval", "Missing global interval")
    require(set(row) == {"status", "policy", "certificate", "objective", "absolute_gap_upper"},
            "Unexpected policy fields")
    cert, policy = row["certificate"], row["policy"]
    require(set(cert) == {"input_sha256", "policy_upper"} and
            cert["input_sha256"] == hashlib.sha256(path.read_bytes()).hexdigest(),
            "Missing certificate or instance mismatch")
    require(set(policy) == {"format", "price"} and policy["format"] == "constant_price",
            "Expected a constant price")
    price, limit = num(policy["price"]), num(data["p_bar"])
    capacity = data["C"]
    exponent, horizon, rate = data["F"]["exponent"], num(data["T"]), num(data["Lambda"])
    require(data["F"]["family"] == "power" and type(exponent) is int and exponent > 0,
            "Power demand requires a positive integer exponent")
    require(type(capacity) is int and capacity > 0 and min(rate, horizon, limit) > 0,
            "Invalid demand or stock data")
    require(0 <= price <= limit, "Price outside demand domain")
    purchase_rate = rate * (1 - (price / limit) ** exponent)

    def expectation(t, reward):
        # E[h(min(N,C))] = h(C) + exp(-mu) * sum_{j<C} (h(j)-h(C))*mu^j/j!
        mu, end = purchase_rate * t, reward(capacity)
        factor, total = Fraction(1), Fraction(0)
        for j in range(capacity):
            total += factor * (reward(j) - end)
            factor *= mu / (j + 1)
        a, b = exp_bounds(mu)
        return end + min(total*a, total*b), end + max(total*a, total*b)

    lo, hi = expectation(horizon, lambda j: price*j)
    for times_key, target_key, beta_key, units in (
        ("sales_target_times", "xi", "beta_1", 1),
        ("revenue_target_times", "zeta", "beta_2", price),
    ):
        times = list(map(num, data[times_key]))
        targets = list(map(num, data[target_key]))
        betas = list(map(num, data[beta_key]))
        require(len(times) == len(betas) == len(targets)-1 and targets[0] == 0,
                "Inconsistent target vectors")
        previous = 0
        for t, target, beta in zip(times, targets[1:], betas):
            require(previous < t <= horizon and min(target, beta) >= 0, "Invalid target or penalty")
            previous = t
            a, b = expectation(t, lambda j: beta*max(0, target - units*j))
            lo, hi = lo - b, hi - a
    obj = row["objective"]
    require(set(obj) == {"lower", "upper"}, "Expected lower and upper bounds")
    values = [obj["lower"], cert["policy_upper"], obj["upper"], row["absolute_gap_upper"]]
    require(all(type(v) in (str, int, float) for v in values), "Invalid interval numbers")
    lower, policy_upper, global_upper, gap = map(lambda v: Fraction(str(v)), values)
    require(lower <= lo <= hi <= policy_upper <= global_upper, "Policy interval mismatch")
    require(policy_upper - lower <= Fraction(1, 10**6), "Policy interval is too wide")
    require(global_upper == capacity * limit and gap == global_upper - lower,
            "Incorrect all-policy upper bound or global gap")
    return {"passed": True, "scope": "constant price until stockout, power demand",
            "verified_objective_interval": [str(lo), str(hi)],
            "global_lower": str(lower), "policy_upper": str(policy_upper),
            "global_upper": str(global_upper), "absolute_gap_upper": str(gap)}
