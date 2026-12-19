"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0195-REAL45-R3') != 'P0195-REAL45-R3':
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
    return {'passed': True, 'category': 'verified', 'scope': 'Reservation decisions and recourse in all 19,683 joint scenarios', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
import itertools

def verify(x, z):
    from fractions import Fraction
    K = [x['K1']] + x['passenger'] + [x['K3']]
    a = z['alpha']
    m = z['mu']
    b0 = z['beta']
    I = range(len(x['I']))
    W = range(len(x['loads']))
    assert type(b0) == int and b0 in [0, 1] and (len(a) == len(m) == len(x['passenger']))
    F = 3 * b0 * x['K3']['F2_cent']
    for k, t in enumerate(x['passenger']):
        assert type(a[k]) == int and type(m[k]) is int and (m[k] in [0, 1]) and (m[k] <= a[k] <= m[k] * x['N'])
        F += 3 * a[k] * t['seat_loss_cost_cent']
    index = z['recourse']['index']
    dec = z['recourse']['decisions']
    assert len(index) == len(x['loads']) and all((len(l) == len(x['levels']) ** len(x['blocks']) for l in index))
    net = total = count = 0
    for w in W:
        for t, levels in enumerate(itertools.product(range(len(x['levels'])), repeat=len(x['blocks']))):
            prob = x['demand_weights'][w] * math.prod((x['weights'][k][v] for k, v in enumerate(levels)))
            assert type(index[w][t]) is int and 0 <= index[w][t] < len(dec)
            count += 1
            total += prob
            rec = dec[index[w][t]]
            demand = x['loads'][w].copy()
            money = -F
            lic = rec['theta']
            sums = [0] * len(K)
            board = [[0] * 3 for _ in K]
            alight = [[0] * 3 for _ in K]
            assert len(lic) == len(I) and len(rec['onboard']) == len(K)
            seen = set()
            for k, i, n in rec['gamma']:
                assert type(k) == type(i) == int and 0 <= k < len(K) and (i in I) and ((k, i) not in seen) and (type(n) == int) and (n > 0)
                seen.add((k, i))
                demand[i] -= n
                sums[k] += n
                money += n * (300 * x['cP3'][i] - K[k]['cP1_300'][i])
                for s in range(3):
                    board[k][s] += x['g1'][i][s] * n
                    alight[k][s] += x['g2'][i][s] * n
            assert lic == demand and min(demand) >= 0
            money -= 300 * sum((n * h for n, h in zip(lic, x['cP2'])))
            for k, g in enumerate(K):
                load = rec['onboard'][k]
                assert len(load) == 3 and min(load) >= 0
                for s in range(3):
                    assert board[k][s] + alight[k][s] <= g['Q'][s]
                    assert load[s] == (board[k][s] if not s else board[k][s] - alight[k][s] + sum((u * A[s] for u, A in zip(load, x['predecessor']))))
                if not k:
                    assert sums[k] <= g['c1']
                elif k == len(K) - 1:
                    assert max(load) <= b0 * g['c3']
                else:
                    h = x['blocks'].index(g['block'])
                    assert sums[k] <= x['levels'][levels[h]] * (1 - m[k - 1]) + a[k - 1] * x['c2']
            net += prob * money
    assert count == 19683
    return Fraction(net, 300 * total)
