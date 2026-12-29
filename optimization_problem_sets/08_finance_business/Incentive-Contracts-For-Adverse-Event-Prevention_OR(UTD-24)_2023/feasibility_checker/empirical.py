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
    return {'passed': True, 'category': 'verified', 'scope': 'Allocations, promises and incentive constraints for the transfer-free policy', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(c, s):
    agents = c['agents']
    n = len(agents)
    Fraction = F
    assert agents == s['agent_order'] and s['state_order'] == ['initial'] + agents
    goods, freight = (c['price_centavos'], c['freight_centavos'])
    q = Fraction
    assert q(c['commission_fraction']) == q(1, 5)
    Rp = q(goods + freight, 500)
    assert Rp == q(c['R_principal'])
    la, ls, b, Ra, rho, C, cap = [q(c[k]) for k in ['lambda_effort', 'lambda_shirk', 'b', 'R_agent', 'rho', 'C', 'W_max']]
    assert n==c['n'] and n>1 and len(set(agents))==n
    assert 0<la<ls and min(b,Ra,rho,C,cap)>0
    if 'scenario' in c:
        assert Ra==q(goods,100)-Rp
        assert C==q(freight,100*c['eligible_orders'])
        assert cap<=Ra/rho
    x = [[q(y) for y in row] for row in s['allocations']]
    w = [[q(y) for y in row] for row in s['promises']]
    assert len(x) == len(w) == n + 1 and all((len(row) == n for row in x + w))
    assert all((sum(row) == 1 and min(row) >= 0 for row in x))
    assert all((0 <= v <= cap for row in w for v in row))
    assert s['cumulative_transfer'] == '0 identically for every agent and every history' and s['event_transition'] == 'on an observed incident of seller j, set the state to j regardless of the previous state'
    incentive = []
    for state in range(n + 1):
        for i in range(n):
            jumps = [w[k + 1][i] - w[state][i] for k in range(n)]
            reward = Ra * x[state][i]
            assert rho * w[state][i] == reward + la * sum(jumps)
            shirk = (Ra + b) * x[state][i] + la * sum(jumps) + (ls - la) * jumps[i]
            slack = rho * w[state][i] - shirk
            assert slack >= 0
            if x[state][i] > 0:
                incentive.append(slack)
    principal = (Rp - C * la) / rho
    for row in x:
        assert Rp * sum(row) - sum((C * share * la for share in row)) == rho * principal
    return principal
