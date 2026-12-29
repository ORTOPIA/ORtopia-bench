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
    return {'passed': True, 'category': 'verified', 'scope': 'Continuous arrival probabilities under the named two-line boarding rule', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(case, sol):
    Q = F

    def envelope(p, q, length, eps):
        d0, d1, d2 = [a - b for a, b in zip(p, q)]
        c, b, a = (d0, 2 * (d1 - d0), d0 - 2 * d1 + d2)

        def delta(x):
            return (a * x + b) * x + c

        def primitive(x):
            return ((a * x / 3 + b / 2) * x + c) * x
        ends = [Q(0), Q(1)]
        if a != 0:
            stationary = -b / (2 * a)
            if 0 < stationary < 1:
                ends.insert(1, stationary)
        lo = hi = length * sum(q) / 3
        for left, right in zip(ends, ends[1:]):
            u, v = (delta(left), delta(right))
            if min(u, v) >= 0:
                lo += length * (primitive(right) - primitive(left))
                hi += length * (primitive(right) - primitive(left))
            elif max(u, v) > 0:
                l, r = (left, right)
                while length * (r - l) * max(delta(l), delta(r)) > eps / 2:
                    m = (l + r) / 2
                    y = delta(m)
                    if y == 0:
                        l = r = m
                        break
                    if (y > 0) == (u > 0):
                        l = m
                    else:
                        r = m
                known = primitive(l) - primitive(left) if u > 0 else primitive(right) - primitive(r)
                lo += length * known
                hi += length * (known + (r - l) * max(Q(0), delta(l), delta(r)))
        return (lo, hi)

    def make_law(line, T):
        gaps = {int(k): int(v) for k, v in line['gap_counts'].items()}
        rides = {int(k): int(v) for k, v in line['ride_bin_counts'].items()}
        assert all((g >= 0 and n > 0 for g, n in gaps.items()))
        assert all((z >= 0 and z % 30 == 0 and (n > 0) for z, n in rides.items()))
        duration = sum((g * n for g, n in gaps.items()))
        den = sum(rides.values()) * 30
        density = [Q(sum((n for g, n in gaps.items() if g > k)), duration) for k in range(T)]
        H = [Q(1)]
        F = [Q(0)]
        for k in range(T):
            H.append(H[-1] - density[k])
            F.append(F[-1] + Q(rides.get(k // 30 * 30, 0), den))
        reward = list(reversed(F))
        skip = [Q(0)] * (T + 1)
        for k in reversed(range(T)):
            skip[k] = skip[k + 1] + density[k] * (reward[k] + reward[k + 1]) / 2
        return (density, H, reward, skip)

    def certificate(case, eps):
        T = int(case['deadline_seconds'])
        assert T > 0 and set(case['lines']) == {'71', '73'}
        law = {i: make_law(obj, T) for i, obj in case['lines'].items()}
        low = high = Q(0)
        by_line = {}
        for i, j in [('71', '73'), ('73', '71')]:
            fi, _, Ri, _ = law[i]
            fj, Hj, Rj, Sj = law[j]
            ilow = ihigh = Q(0)
            for k in range(T):
                p = (Hj[k] * Ri[k], (Hj[k] * Ri[k + 1] + Hj[k + 1] * Ri[k]) / 2, Hj[k + 1] * Ri[k + 1])
                q = (Sj[k], Sj[k] - fj[k] * Rj[k] / 2, Sj[k + 1])
                if fi[k]:
                    a, b = envelope(p, q, Q(1), eps / (2 * T * fi[k]))
                    ilow += fi[k] * a
                    ihigh += fi[k] * b
            low += ilow
            high += ihigh
            by_line[i] = [str(ilow), str(ihigh)]
        return (low, high, by_line)
    expected = 'At the first observed arrival i at elapsed time t, board iff H_j(t) F_i(T-t) >= integral from t to T of f_j(s) F_j(T-s) ds. When only one line remains, board it upon arrival. Alight at the common destination. Ties: board.'
    if sol['policy'] != expected:
        raise NotImplementedError('Only the conditional two-line boarding rule is supported')
    T = case['deadline_seconds']
    assert T == sol['deadline_seconds'] and type(T) is int and T > 0
    first_bus = Q(0)
    for i, j in [('71', '73'), ('73', '71')]:
        fi, _, ri, _ = make_law(case['lines'][i], T)
        _, hj, _, _ = make_law(case['lines'][j], T)
        one = Q(0)
        for k in range(T):
            first_bus += fi[k] * (2 * hj[k] * ri[k] + hj[k + 1] * ri[k] + hj[k] * ri[k + 1] + 2 * hj[k + 1] * ri[k + 1]) / 6
            one += fi[k] * (ri[k] + ri[k + 1]) / 2
        assert Q(sol['only_line'][i]) == one
    assert first_bus == Q(sol['always_board_first'])
    lo, hi, _ = certificate(case, Q(1, 10 ** 15))
    assert 0 <= first_bus <= hi <= 1 and 0 <= lo <= hi and (hi - lo <= Q(1, 10 ** 12))
    return (lo + hi) / 2
