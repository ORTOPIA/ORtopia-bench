"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2') != 'P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = _candidate_score(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter
from decimal import Decimal, localcontext

def size(d):
    return 3 * len(d['reviews'])

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def evaluate(d, x):
    previous = {}
    used = Counter()
    changes = in_changes = fees = 0
    for i, (b, t, _, _) in enumerate(d['reviews']):
        q, Q, S = x[3 * i:3 * i + 3]
        u, cap, M = d['caps'][b]
        require(1 <= q <= u and S <= M, f'branch limit at {i}')
        require(q <= Q, f'lower reset at {i}')
        require(1 <= S - Q <= cap, f'upper reset at {i}')
        if b in previous:
            a, g, h = previous[b]
            require(abs(Q - g) <= d['reset_ramp'], f'reset ramp at {i}')
            if u > d['inflow_ramp'] + 1:
                require(abs(q - a) <= d['inflow_ramp'], f'inflow ramp at {i}')
                in_changes += 1
            require(abs(S - Q - h) <= d['outflow_ramp'], f'outflow ramp at {i}')
            fees += (q - a) ** 2 + (Q - g) ** 2 + (S - Q - h) ** 2
            changes += 1
        previous[b] = (q, Q, S - Q)
        used[t] += S
    for t, cap in d['pool'].items():
        require(used[t] <= cap, 'network reserve ' + t)
    with localcontext() as ctx:
        ctx.prec = 55
        D = Decimal
        total = D(fees) / d['change_divisor']
        n = D(d['window'])
        for i, (_, _, A, B) in enumerate(d['reviews']):
            q, Q, S = (D(v) / d['ticks_per_million'] for v in x[3 * i:3 * i + 3])
            mu = D(A) / n / 10 ** 8
            var = (D(B) - D(A) ** 2 / n) / (n - 1) / 10 ** 16
            beta = 2 * mu / var
            s = S - Q
            c = (-beta * q).exp() - 1
            z = (-beta * Q).exp() * ((-beta * s).exp() - 1)
            den = s * c - q * z
            inbound = mu * z / den
            outbound = mu * c / den
            stock = ((S ** 2 - Q ** 2) * c - q ** 2 * z) / (2 * den) - var / (2 * mu)
            require(inbound > 0 and outbound > 0 and (0 < stock < S), 'invalid diffusion evaluation')
            total += stock * D(3000) / 73 + 1168 * inbound + (1168 + 300 * s) * outbound
    count = len(d['reviews'])
    return (float(total / count), dict(lower_reset=count, withdrawal_interval=count, reset_ramp=changes, inflow_ramp=in_changes, outflow_ramp=changes, network_reserve=len(used)))

def _candidate_score(d, x):
    require(type(x) is list and len(x) == size(d), 'decision vector length')
    require(all((type(v) is int and 0 <= v <= d['max_tick'] for v in x)), 'integer decision range')
    score, rows = evaluate(d, x)
    require(math.isfinite(score), 'non-finite score')
    return score
