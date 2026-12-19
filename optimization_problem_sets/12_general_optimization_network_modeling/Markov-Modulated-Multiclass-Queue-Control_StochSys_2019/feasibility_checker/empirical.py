"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'bank_priority_diffusion') != 'bank_priority_diffusion':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


from fractions import Fraction as F
from mpmath import mp

def evaluate(T, P):
    if set(P) - {'workload', 'cuts_microscale', 'first_class_share_ppb', 'negative_half_share_ppb', 'second_class'}:
        raise NotImplementedError('Supply a piecewise constant priority policy')
    assert type(P['cuts_microscale']) is list and type(P['first_class_share_ppb']) is list
    assert all((type(z) is int for z in P['cuts_microscale']))
    assert all((type(z) is int for z in P['first_class_share_ppb']))
    assert type(P['negative_half_share_ppb']) is int
    ctx = mp.clone()
    ctx.prec = 256
    arb = ctx.mpf

    def ab(v):
        z = F(v)
        return arb(z.numerator) / z.denominator
    mu = ab(T['mu'])
    g0, g1 = (ab(u) / mu for u in T['gamma'])
    diff = g0 - g1
    scale = sum((ab(z) for row in T['covariance'] for z in row)) / (2 * mu)
    cuts = [ab(F(i, 10 ** 6)) for i in P['cuts_microscale']]
    p = [ab(F(i, 10 ** 9)) for i in P['first_class_share_ppb']]
    assert cuts[0] == 0 and all((x < y for x, y in zip(cuts, cuts[1:]))) and (len(p) == len(cuts))
    assert all((type(k) is int and 0 <= k <= 10 ** 9 for k in P['first_class_share_ppb'])) and 0 <= P['negative_half_share_ppb'] <= 10 ** 9
    a = [g1 + diff * u for u in p]
    cost = [u ** 2 + (1 - u) ** 2 for u in p]
    root = ctx.sqrt(ctx.pi / 2)

    def mill(x, a):
        return root / ctx.sqrt(a) * ctx.exp(a * x * x / 2) * ctx.erfc(x * ctx.sqrt(a / 2))

    def decay(l, r, a):
        return ctx.exp(-a * (r - l) * (r + l) / 2)
    normal = root
    moment = arb(0)
    density = arb(1)
    for i, l in enumerate(cuts):
        rate = a[i]
        r = cuts[i + 1] if i + 1 < len(cuts) else None
        el = ctx.erfc(l * ctx.sqrt(rate / 2))
        if r is None:
            m0 = density * mill(l, rate)
            m2 = (l * density + m0) / rate
        else:
            m0 = density * ctx.exp(rate * l * l / 2) * root / ctx.sqrt(rate) * (el - ctx.erfc(r * ctx.sqrt(rate / 2)))
            dn = density * decay(l, r, rate)
            m2 = (l * density - r * dn + m0) / rate
            density = dn
        assert m0 > 0 and m2 > 0
        normal += m0
        moment += cost[i] * m2
    j = moment / normal
    return j * scale
