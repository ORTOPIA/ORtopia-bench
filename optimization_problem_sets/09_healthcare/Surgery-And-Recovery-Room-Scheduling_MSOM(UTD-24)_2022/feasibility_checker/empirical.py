"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0012-Ontario-one-recovery-pair' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0012-Ontario-one-recovery-pair') != 'P0012-Ontario-one-recovery-pair':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade12(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def integ(a):
    v = num(a)
    req(abs(v - round(v)) <= 1e-06, 'nonintegral')
    return round(v)

def eq(x, y, tol=1e-06):
    return abs(num(x) - num(y)) <= tol + 1e-10 * abs(num(y))

def _replay_math1():

    def verify_schedule(J, T, K, lim, starts, assignment):
        load = [[0] * K for _ in lim]
        rooms = [[[] for _ in range(q)] for q in lim]
        assert len(starts) == len(J) == len(assignment)
        for i, (a, b) in enumerate(J):
            t = starts[i]
            assert type(t) is int and t >= 0 and (t + a + b <= K)
            for s, l, r in [(0, t, t + a), (1, t + a, t + a + b)]:
                k = assignment[i][s]
                assert type(k) is int and 0 <= k < lim[s]
                rooms[s][k].append((l, r, i))
                for u in range(l, r):
                    load[s][u] += 1
        over = []
        tails = []
        for stage in rooms:
            for intervals in stage:
                intervals.sort()
                assert all((x[1] <= y[0] for x, y in zip(intervals, intervals[1:])))
            end = [max((x[1] for x in intervals), default=0) for intervals in stage]
            tails.append(end)
            over.append(sum((max(0, t - T) for t in end)))
        assert all((max(v) <= q for v, q in zip(load, lim)))
        return dict(peak=list(map(max, load)), slots_at_capacity=[v.count(q) for v, q in zip(load, lim)], room_finish=tails, extra_slots=over, overtime_scaled=2 * over[0] + over[1])
    return locals()

def grade12(x, d):
    j = x['patients']
    starts = d['starts']
    assert len(starts) == len(j)
    if isinstance(starts[0], list):
        req(all((eq(t[0] + v[0], t[1]) for t, v in zip(starts, j))), 'transfer')
        starts = [integ(t[0]) for t in starts]
    fn = _replay_math1()['verify_schedule']
    z = fn(j, x['T'], x['K'], x['fixed_capacity'], starts, d['assignment'])
    cost=x['relative_cost']
    return sum(v*f+e*t*x['time_unit_minutes']/60 for v,f,e,t in zip(x['fixed_capacity'],cost['construction_per_day'],z['extra_slots'],cost['overtime_per_hour']))
