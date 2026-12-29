"""Check a submitted policy independently of its optimality."""
import json
import math
from fractions import Fraction as F
from pathlib import Path


def rational(value):
    if type(value) not in (str, int, float):
        raise ValueError("Expected a finite number or a rational string")
    return F(str(value))


def mean_absolute(offset, radius):
    # E |offset - U| for U uniform on [-radius, radius].
    if abs(offset) >= radius:
        return abs(offset)
    return (offset * offset + radius * radius) / (2 * radius)


def evaluate(d, policy):
    T = d["T"]
    u, b, w, k, c, h, ell, x = (
        rational(d[key]) for key in ("u", "b", "w", "k", "c", "h0", "ell", "x1")
    )
    if type(T) is not int or T < 2 or not (u > w > 0 and min(b, k, c, h) > 0 and ell >= 1):
        raise ValueError("Invalid uniform-demand environment")
    p, regular, last = (
        rational(policy[key]) for key in ("price", "ordinary_target", "terminal_target")
    )
    if not 0 <= p <= 1:
        raise ValueError("Price outside [0,1]")
    mean = u + b * (1 - p)
    # Regular orders after period 1 replenish exactly the preceding demand.
    # Opening stock in the final period has upper support regular - mean + w.
    if regular < x or last < regular - mean + w:
        raise ValueError("Target below possible opening inventory")
    # At the boundary an order of zero in the final period has probability zero.
    orders = T - 1 + int(regular > x)
    if "strict_orders" in policy and (type(policy["strict_orders"]) is not int
                                      or policy["strict_orders"] != orders):
        raise ValueError("Incorrect count of positive orders")
    purchases = (T - 1) * mean + last - x
    inventory = ((T - 1) * mean_absolute(regular - mean, w)
                 + mean_absolute(last - mean, w))
    return (T * (p * mean - h) - c * purchases - k * orders - ell * inventory) / T


def check(instance_path, solution_path):
    try:
        data = json.loads(Path(instance_path).read_bytes())
        packet = json.loads(Path(solution_path).read_bytes())
        decision = packet.get("decisions", packet.get("decision_variables", packet.get("solution", packet)))
        policy = decision.get("policy")
        if policy is None:
            policy = decision["variables"]["policy"]
        value = evaluate(data, policy)
        for key in ("objective_value", "objective", "value", "objective_exact"):
            if key in decision and not math.isclose(
                float(rational(decision[key])), float(value), abs_tol=1e-8, rel_tol=1e-10
            ):
                raise ValueError("Reported profit differs from the recomputed profit")
        if not math.isfinite(float(value)):
            raise ValueError("Profit is outside the finite reporting range")
        return dict(passed=True, objective_exact=str(value))
    except (KeyError, TypeError, ValueError, IndexError, ArithmeticError, OSError, AttributeError) as exc:
        return dict(passed=False, reason=str(exc)[:180])
