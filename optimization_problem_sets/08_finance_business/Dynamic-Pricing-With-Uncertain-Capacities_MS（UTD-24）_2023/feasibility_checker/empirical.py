"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'barcelona_stay_capacity') != 'barcelona_stay_capacity':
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
    return {'passed': True, 'category': 'verified', 'scope': 'Pooling equilibrium payoffs, continuation distributions and deviations', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(p, o):
    a = F(p['capacity_type_prior'])
    if o['equilibrium'] != 'symmetric pooling PBE':
        raise NotImplementedError('Only symmetric pooling equilibria are encoded')
    assert set(o['price_1_by_type']) == {'one', 'two_or_more'}
    assert a == F(p['capacity_type_prior']) and 0 < a < 1 and p['firm_types_independent']
    assert (p['firms'], p['selling_periods'], p['arrivals_per_period'], p['cost'], p['willingness_to_pay'], F(p['tie_probability'])) == (2, 2, 1, 0, 1, F(1, 2))
    assert set(map(F, o['price_1_by_type'].values())) == {a}
    post = {k: F(z) for k, z in o['sold_price_beliefs'].items()}
    assert post['equal_to_pool'] == a and post['greater_than_pool'] == a and (0 < post['less_than_pool'] <= a / 2)
    assert set(map(F, o['continuation'])) == set(post.values())
    for key, cont in o['continuation'].items():
        b = F(key)
        assert b == F(cont['posterior']) and 0 < b < 1 and (list(map(F, cont['support_endpoints'])) == [b, 1])
        curve = {}
        for role in ['winner_if_stock', 'nonseller']:
            c = cont[role]
            A, B = map(F, c['numerator'])
            zero, D = map(F, c['denominator'])
            atom = F(c['atom_at_1'])
            assert zero == 0 and D > 0 and (A + B * b == 0) and (-A > 0)
            assert (A + B) / D + atom == 1 and 0 <= atom < 1
            curve[role] = (A, B, D, atom)
        A, B, D, atom = curve['nonseller']
        assert 1 - B / D == 0 and -A / D == b
        assert atom / 2 <= b
        A, B, D, atom = curve['winner_if_stock']
        assert 1 - (1 - b) * B / D == 0 and -(1 - b) * A / D == b
        assert b + (1 - b) * atom / 2 == b
    assert F(o['after_no_sale']['both_prices']) == 0 and o['after_no_sale']['both_in_stock'] is True
    tie = F(1, 2)
    c = tie * a + (1 - tie) * a
    u = tie * (a + a) + (1 - tie) * a
    up = a
    under_c = a
    under_u = a + post['less_than_pool']
    assert max(up, under_c) <= c and max(up, under_u) <= u
    return a * c + (1 - a) * u
