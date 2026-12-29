"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0087-Seoul-Room-Scheduling') != 'P0087-Seoul-Room-Scheduling':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade87(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import itertools
from fractions import Fraction as F

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

def _replay_math1(x, I, J, M, tail, a, r, seq, s):
    assert sorted(seq) == list(I)
    for i in I:
        assert a[i] in x['ar'][i] and r[i] in x['rr'][i] and (x['start'][a[i]] <= s[i] <= 480)

    def fixed(a, r):
        return sum((x['fr'][j] for j in set(r))) + sum((x['fa'][j] for j in set(a)))

    def replay(a, r, seq, s):
        losses = []
        wtotal = 0
        late = 0
        for ds in x['durations']:
            q = [0] * 5
            fin = [0] * 5
            last = {}
            for i in seq:
                q[i] = max(s[i], last.get(('a', a[i]), 0), last.get(('r', r[i]), 0))
                fin[i] = q[i] + ds[i]
                last['a', a[i]] = last['r', r[i]] = fin[i]
            assert max(fin) <= M
            now = 0
            for j in J:
                av = [i for i in I if j in x['ar'][i]]
                rv = [i for i in I if j in x['rr'][i]]
                oa = max([0] + [fin[i] - x['end'][j] - M * (int(a[i] != j) + int(j == 2 and j in a)) for i in av])
                ov = max([0] + [fin[i] - 480 - M * int(r[i] != j) for i in rv])
                ga = max(0, (x['end'][j] - x['start'][j] - sum((ds[i] for i in I if a[i] == j))) * x['regular'][j] + oa)
                gr = max(0, 480 * int(j in r) - sum((ds[i] for i in I if r[i] == j)) + ov)
                now += oa * x['over_a'][j] + ov * x['over_r'][j] + ga * x['idle_a'][j] + gr * x['idle_r'][j]
                late += int(ov > 0)
            wtotal += sum((q[i] - s[i] for i in I))
            losses.append(now + sum((x['wait'][i] * (q[i] - s[i]) for i in I)))
        tau = sorted(losses)[-tail]
        val = tail * (tau + fixed(a, r)) + sum((max(0, t - tau) for t in losses))
        return (val, dict(tau=str(tau), total_wait=str(wtotal), room_overtime_events=late))
    return locals()

def grade87(x, d):
    a = d['team']
    r = d['room']
    seq = d['order']
    s = list(map(num, d['times']))
    assert len(a) == len(r) == len(s) == 5
    if type(seq[0]) == list:
        pairs = {tuple(v) for v in seq}
        assert len(seq) == len(pairs)
        req(all(((i, j) in pairs or (j, i) in pairs for i, j in itertools.combinations(range(5), 2) if a[i] == a[j] or r[i] == r[j])), 'resource order')
        seq = next((v for v in itertools.permutations(range(5)) if all((v.index(i) < v.index(j) for i, j in pairs))))
    tail = len(x['durations']) * (1 - F(x['gamma']))
    assert 0 < tail <= len(x['durations']) and tail.denominator == 1
    ns = _replay_math1(x=x, I=range(5), J=range(3), M=x['M'], tail=int(tail), a=a, r=r, seq=seq, s=s)
    v = ns['replay'](a, r, seq, s)[0]
    return v / ns['tail']
