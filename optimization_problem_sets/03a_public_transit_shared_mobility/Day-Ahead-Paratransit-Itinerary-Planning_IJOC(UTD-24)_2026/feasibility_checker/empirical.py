"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0015-GoDurham-Friday-peak' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0015-GoDurham-Friday-peak') != 'P0015-GoDurham-Friday-peak':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade15(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter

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

def ok(value, reference, direction='min', reason='primal replay'):
    return dict(feasible=True, objective=num(value), reference=num(reference), sense=direction, reason=reason)

def _replay_math1():

    def validate(d, s):
        allvar = {}
        sel = set(s['chosen'])
        nrows = 0

        def flag(parts, price):
            key = '|'.join(map(str, parts))
            assert key not in allvar
            allvar[key] = price
            return int(key in sel)

        def check(ok):
            nonlocal nrows
            assert ok, nrows
            nrows += 1
        rosters = d['duty_requests']
        x = {i: flag(('x', i), F(d['first_stage_cost'][i])) for i in rosters}
        check(sum(x.values()) <= d['worker_limit'])
        for r in d['requests']:
            check(sum((x[i] for i in rosters if r in rosters[i])) == 1)
        total_prob = F(0)
        f = F(d['adhoc_fixed_cost'])
        assert f == F(d['pickup_calibration']['hourly_rate_USD']) * d['pickup_calibration']['median_seconds'] / 3600
        for w, sc in d['scenarios'].items():
            live, ns, tt = (sc['live'], sc['ns'], sc['duties'])
            wt = F(sc['probability'])
            total_prob += wt
            ins = {int(r) for t in tt.values() for r in t['insert_cost']}
            yy = Counter()
            aa = Counter()
            bb = Counter()
            changes = Counter()
            for i, sh in tt.items():
                for r in sh['live']:
                    credit = F(sh['remove_credit'].get(str(r), 0))
                    yb = flag(('y', w, i, r), wt * (f + F(d['adhoc_cost'][str(r)]) - credit))
                    yy[r] += yb
                    if r not in ns:
                        changes[i] += yb
                        if r in ins:
                            bv = flag(('b', w, i, r), -wt * credit)
                            bb[r] += bv
                            changes[i] += bv
                for r, amount in sh['insert_cost'].items():
                    v = flag(('a', w, i, r), wt * F(amount))
                    aa[int(r)] += v
                    changes[i] += v
            z = {}
            for key, c in sc['adhoc_edges'].items():
                a, b = map(int, key.split(','))
                assert F(c) >= 0
                z[a, b] = flag(('z', w, a, b), wt * (F(c) - f))
            for h0 in ns:
                check(aa[h0] + yy[h0] == 1)
            for r in ins - set(ns):
                check(aa[r] == bb[r])
            for r in live:
                check(sum((val for (a, b), val in z.items() if a == r)) <= yy[r])
                check(sum((val for (a, b), val in z.items() if b == r)) <= yy[r])
            for i in tt:
                check(changes[i] <= x[i])
        assert sel <= set(allvar) and len(sel) == len(s['chosen'])
        return sum((allvar[i] for i in sel))
    return locals()

def grade15(x, d):
    req(sum((s.startswith('x|') for s in d['chosen'])) <= x['worker_limit'], 'first-stage worker limit')
    return _replay_math1()['validate'](x, d)
