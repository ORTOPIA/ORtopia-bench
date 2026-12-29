"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'empirical_01') != 'empirical_01':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Gaussian envelope policy parameters, incentive threshold equation and expected return', 'optimality_checked': False, 'value': score}

def verify(case, sol):
    from statistics import NormalDist as N
    m = case['theta']
    w = case['w']
    var = case['market_variance']
    mse = case['signal_noise_variance']
    if 'alpha=max(0,w-c-A*(1-Phi(z))/(k*phi(z)))' not in sol['policy']:
        raise NotImplementedError('Only the stated Gaussian envelope menu is supported')
    sd = (var + mse) ** 0.5
    A = var / sd
    gap = w - case['c']
    k = case['k']
    z0 = sol['standardized_threshold']
    nd = N()
    assert math.isfinite(k) and k>0 and abs(gap - A / k * (math.erfc(z0 / math.sqrt(2)) / 2) / nd.pdf(z0)) < 1e-10
    assert abs(m + z0 * sd - sol['raw_threshold']) < 1e-09 and 0 < case['c'] < w < case['p']

    def integrand(z):
        f = nd.pdf(z)
        tail = math.erfc(z / math.sqrt(2)) / 2
        alpha = max(0, gap - A * tail / (k * f))
        return (k * gap * alpha - k * alpha ** 2 / 2) * f - A * tail * alpha
    n = 14000
    h = (14 - z0) / n
    gain = h / 3 * sum(((1 if i in (0, n) else 4 if i % 2 else 2) * integrand(z0 + i * h) for i in range(n + 1)))
    q = nd.inv_cdf((case['p'] - w) / case['p']) * math.sqrt(var * mse / (var + mse))
    assert math.isclose(q, case['q0'], abs_tol=1e-08)
    assert math.isclose(sol['A'], A) and math.isclose(sol['posterior_weight'], var / (var + mse))
    assert math.isclose(sol['signal_sd'], sd)
    return gap * (m + q) + gain
