"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'eia_new_england_20261208') != 'eia_new_england_20261208':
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
from collections import defaultdict

def verify(data, solution):
    nodes = data['nodes']
    den = data['mass_denominator']
    choices = solution['node_decisions']
    assert len(choices) == len(nodes)
    base = data['initial_MWh']
    fee = data['fee_cents_per_GWh']
    reserve = data['shared_MWh']
    children = defaultdict(list)
    paths = []
    for i, n in enumerate(nodes):
        p = n['parent']
        assert i == n['id'] and (i == 0 and p == -1 or 0 <= p < i)
        children[p].append(i)
        paths.append((paths[p] if p >= 0 else []) + [i])
        assert len(paths[i]) == n['stage']
    assert nodes[0]['mass'] == den
    mask64 = (1 << 64) - 1
    dp = {}
    actual = 0
    total_columns = rows = capacity_classes = states = active_grants = 0
    for i in reversed(range(len(nodes))):
        n = nodes[i]
        path = paths[i]
        depth = len(path)
        size = 1 << depth
        mass = n['mass']
        kids = children[i]
        if kids:
            assert sum((nodes[k]['mass'] for k in kids)) == mass
        demand = n['demand_MWh']
        firm = n['firm_rate']
        flex = n['shared_rate']
        ret = n['retail_cents_per_MWh']
        step = n['block_GWh']
        assert all((0 < firm[s] < flex[s] < ret[s] for s in range(2)))
        blocks = [[nodes[h]['block_GWh'][s] for h in path] for s in range(2)]
        c = choices[i]
        assert c['node'] == i and c['path'] == path
        assert len(c['requests']) == depth and all((len(pair) == 2 for pair in c['requests']))
        for pos, h in enumerate(path):
            for s in range(2):
                req = c['requests'][pos][s]
                grant = choices[h]['grants'][s]
                assert grant in (0, 1) and req in (0, 1) and (req <= grant)
        assert c['mask'] == [sum((c['requests'][k][s] << k for k in range(depth))) for s in range(2)]
        expanded = tuple((sum((c['requests'][k][s] * blocks[s][k] for k in range(depth))) for s in range(2)))
        assert list(expanded) == c['additional_GWh']
        v = 0
        for s in range(2):
            f, g, e = [c[k][s] for k in ('firm_MWh', 'flexible_MWh', 'external_MWh')]
            assert min(f, g, e) >= 0 and f + g + e == demand[s] and (f <= base[s] + 1000 * expanded[s])
            v += firm[s] * f + flex[s] * g + ret[s] * e
        assert sum(c['flexible_MWh']) <= reserve and v == c['operation_cents']
        invest = sum((c['grants'][s] * step[s] * fee[s] for s in range(2)))
        assert invest == c['investment_cents']
        active_grants += sum(c['grants'])
        actual += mass * (v + invest)
    return actual / den
