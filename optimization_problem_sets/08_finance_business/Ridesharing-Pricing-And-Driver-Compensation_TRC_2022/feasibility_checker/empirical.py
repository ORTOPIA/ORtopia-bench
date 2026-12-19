"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0115-REAL45-R3') != 'P0115-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    from decimal import Decimal
    model = json.loads(instance.read_bytes(), parse_float=Decimal)
    decisions = json.loads(solution.read_bytes(), parse_float=Decimal)['decisions']
    try:
        value = check0115(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

def close(a, b, tol=1e-07):
    a = float(a)
    b = float(b)
    assert math.isfinite(a) and math.isfinite(b) and (abs(a - b) <= tol), (a, b, tol)

def check0115(x, dec):
    d = x['model_data']
    actions = d['actions']
    n = len(actions)
    pol = {(s, l): (i, v) for s, l, i, v in dec['policy']}
    assert len(pol) == len(dec['policy']) and n == 216
    fees = []
    for z in actions:
        fees.append([sum((d['change_fee'][k] * sum((abs(a - b) for a, b in zip(z[k + '_per_km'], y[k + '_per_km']))) for k in d['change_fee'])) for y in actions])
    V = {'terminal': [0] * n}
    checked = 0
    for state in sorted(d['states'], key=lambda t: -t['time']):
        s = state['id']
        if s == 'terminal':
            continue
        choices = d['transition_reward'][s]
        assert len(choices) == n
        gross = []
        for j, r in enumerate(choices):
            assert sum((i['probability'] for i in r['next'])) == 1
            gross.append(r['reward'] + d['gamma'] * sum((i['probability'] * V[i['state']][j] for i in r['next'])))
        V[s] = []
        for old in range(n) if state['time'] else [-1]:
            a, w = pol[s, old]
            costs = fees[old] if old >= 0 else [0] * n
            assert a in range(n)
            chosen = gross[a] - costs[a]
            assert all((g - c <= chosen for g, c in zip(gross, costs)))
            close(chosen, w, 1e-10)
            V[s].append(chosen)
            checked += 1
    assert checked == len(pol)
    value = sum((z * V[s][0] for s, z in d['initial_distribution'].items()))
    return value
