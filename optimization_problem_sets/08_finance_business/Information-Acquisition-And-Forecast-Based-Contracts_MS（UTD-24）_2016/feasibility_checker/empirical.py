"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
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


def evaluate(case, sol):
    """A scalar pair offers the same contract at every report.
    All reports tie, optimal effort equals the commission, and 1/s-1
    is minimized uniquely at s=1. Check ex ante participation directly.
    """
    if set(sol) - {'alpha', 'beta', 'effort', 'induced_sigma', 'ex_ante_agent_utility', 'expected_principal_profit', 'all_menu_upper', 'status', 'solve_seconds', 'policy'}:
        raise NotImplementedError('Supply a report-independent pair of scalar contract coefficients')
    a, b = (sol['alpha'], sol['beta'])
    assert all((type(q) in (float, int) and math.isfinite(q) for q in (a, b)))
    assert a >= 0 and case['c_prime'] - case['c'] == case['c'] - case['v'] == 0.5
    m = case['mu_theta']
    utility = a * (m + a / 2) + b
    assert utility >= -1e-09
    sig = case['sigma_theta2'] + case['sigma_eps2']
    v = m + a - a * a / 2 - math.sqrt(sig / (2 * math.pi)) - utility
    for key, target in [('effort', a), ('induced_sigma', 1), ('ex_ante_agent_utility', utility), ('expected_principal_profit', v)]:
        if key in sol:
            assert type(sol[key]) in (int, float) and abs(sol[key] - target) <= 1e-09
    return v
