"""Original data domain and a constructive nonemptiness check for certified policies."""
from fractions import Fraction
import math

NUMBERS = ("initial_inventory", "selling_horizon", "price_lower", "price_upper", "demand_rate_bound",
           "demand_slope_lower", "demand_slope_upper", "minimum_peak_revenue_rate")


def number(value):
    if type(value) not in (float, int) or (isinstance(value, float) and not math.isfinite(value)):
        raise ValueError("A finite JSON number is required")
    return Fraction(str(value))


def read_model_parameters(p):
    required = {*NUMBERS, "shutoff_price", "poisson_process"}
    if not isinstance(p, dict) or required != set(p):
        raise ValueError(f"The parameters object must supply exactly {sorted(required)}")
    x, T, a, b, M, low, high, m = map(number, (p[key] for key in NUMBERS))
    if not (x > 0 and T > 0 and 0 < a < b and M > 0 and 0 < low <= high and 0 < m <= b*M):
        raise ValueError("Invalid input domain or incompatible demand ceiling and peak revenue floor")
    if p["poisson_process"] != {"family":"poisson", "rate":1} or type(p["poisson_process"]["rate"]) not in (int,float):
        raise ValueError("Equation (1) requires a unit-rate operational Poisson process")
    off = p["shutoff_price"]
    if off == {"kind": "positive_infinity"}:
        choke_limit = None
    elif isinstance(off, dict) and set(off) == {"kind","value"} and off["kind"] == "finite":
        choke_limit = number(off["value"])
        if choke_limit <= 0:
            raise ValueError("Finite shutoff price must be positive")
    else:
        raise ValueError("Specify a finite positive shutoff price or positive infinity")
    return x, T, a, b, M, low, high, m, choke_limit


def class_witness(p, supplied=None):
    _, _, a, b, M, low, high, m, off = read_model_parameters(p)
    # A positive-part affine curve has a concave rate-indexed revenue, a finite
    # choke price, and a linear inverse on the attainable ordinary-rate interval.
    candidates = []
    if isinstance(supplied, dict) and set(supplied) == {"A","B"}:
        try:
            candidates.append((number(supplied["A"]),number(supplied["B"])))
        except ValueError:
            pass
    slopes = [low, high]
    if off is not None and off > a:
        slopes.append(min(high,max(low,M / (off-a))))
    for slope in slopes:
        intercept = M + slope*a
        candidates.append((intercept if off is None else min(intercept,slope*off), slope))
    for A, B in candidates:
        if not low <= B <= high or not 0 <= A-B*b < A-B*a <= M:
            continue
        if off is not None and A-B*off > 0:
            continue
        best = max(a,min(b,A / (2*B)))
        if best*(A-B*best) >= m:
            return {"formula":"max(0,A-B*p)", "A":str(A), "B":str(B), "peak_price":str(best)}
    return None


def reference_quote(instance, time, past_prices=(), past_sales=()):
    # A constant path is measurable with respect to every strict-past history.
    return dict(instance["parameters"]["shutoff_price"])
