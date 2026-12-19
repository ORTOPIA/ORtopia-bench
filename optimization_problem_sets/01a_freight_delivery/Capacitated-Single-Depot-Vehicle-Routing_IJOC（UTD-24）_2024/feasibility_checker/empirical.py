"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I013') != 'I013':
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
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

def verify(a, s):
    q = a['demand']
    n = len(q) - 1
    Q = a['Q']
    m = a['K']
    assert {j for j in s['loads']} == {str(i) for i in range(1, n + 1)}
    u = [0] + [s['loads'][str(j)] for j in range(1, n + 1)]
    assert all((q[j] <= u[j] <= Q for j in range(1, n + 1))) and s['arc_default'] == 0
    x = [[0] * (n + 1) for i in range(n + 1)]
    for k, value in s['selected_arcs'].items():
        i, j = map(int, k.split(','))
        assert i != j and 0 <= i <= n and (0 <= j <= n) and (value == 1) and (x[i][j] == 0)
        x[i][j] = value
    assert sum(x[0]) <= m
    assert {(i, j) for i, row in enumerate(x) for j, v in enumerate(row) if v} == {(i, j) for tour in s['routes'] for i, j in zip(tour, tour[1:])}
    for j in range(1, n + 1):
        assert sum((row[j] for row in x)) == sum(x[j]) == 1
        for i in range(1, n + 1):
            if i != j:
                assert u[j] >= u[i] + q[j] - Q * (1 - x[i][j])
    cost = sum((a['cost_ticks'][i][j] * v for i, row in enumerate(x) for j, v in enumerate(row)))
    assert all((r[0] == r[-1] == 0 for r in s['routes']))
    assert s['tick_seconds'] == a['tick_seconds']
    return cost
