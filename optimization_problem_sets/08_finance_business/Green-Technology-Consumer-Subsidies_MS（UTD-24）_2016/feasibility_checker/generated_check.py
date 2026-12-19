"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    require(set(s) in ({"subsidy"}, {"subsidy","price","stock"}), "Submit the subsidy vector and optional supplier prices and stocks")
    r = s["subsidy"].astype("f8")
    require(r.shape == (d["markets"],) and r.min() >= 0, "Invalid subsidy vector")
    c = a["unit_cost"].astype("f8")
    amount, b1, b2, weight = (a[k] for k in ("nominal_at_cost","decay_1","decay_2","weight"))
    noise = [a[k].astype("f8")/d["noise_scale"] for k in ("shock_linear","shock_quadratic","shock_cubic")]

    def response(price):
        # Optimal stock is demand plus the (1-c/p) quantile of the noise.
        u = 1-c/price
        error, mean = 0., 0.
        for j, coefficient in enumerate(noise,1):
            level = coefficient * (u**j-1/(j+1))
            error += level
            mean += coefficient*(u**(j+1)-u)/(j+1) + (1-u)*level
        x = price-c-r
        first = amount*weight*np.exp(-b1*x)
        second = amount*(1-weight)*np.exp(-b2*x)
        sales = first + second + mean
        derivative = sales - (price-c)*(b1*first+b2*second)
        return derivative, sales, first+second+error

    # The generated curvature certificate confines each supplier maximizer to
    # [c, c+1/b1]. The reduced profit derivative changes sign once there.
    left, right = c.copy(), c+1/b1
    for _ in range(48):
        mid = (left+right)/2
        positive = response(mid)[0] > 0
        left = np.where(positive,mid,left)
        right = np.where(positive,right,mid)
    prices = (left+right)/2
    derivative, sales, stocks = response(prices)
    require(np.isfinite(sales).all() and np.all(np.abs(derivative) <= 1e-8*np.maximum(1.,sales)), "Supplier response failed")
    require(np.all(sales >= 0) and np.all(stocks >= 0), "Negative supplier sales or stock")
    if "price" in s:
        for name, value in (("price",prices),("stock",stocks)):
            require(s[name].shape == value.shape and np.allclose(s[name],value,rtol=1e-9,atol=1e-7), "Supplier response mismatch")
    require(np.all(sales+sales[a["quota_neighbor"]]+1e-7 >= a["quota"]), "Geographic sales quota violated")
    return result(r @ sales,"geographic_subsidy_expenditure")
