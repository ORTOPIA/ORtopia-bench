"""Feasibility checks for the registered empirical instance."""
import json
import math

class ConstraintViolation(ValueError):
    pass


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0493-REAL45-R3') != 'P0493-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check0493(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except ConstraintViolation as exc:
        return {'passed': False, 'category': 'constraint_violation', 'reason': str(exc)[:300]}
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import numpy as np
import itertools
from decimal import Decimal
from fractions import Fraction as Q

def close(a, b, tol=1e-07):
    assert type(b) in (int, float)
    a = float(a)
    b = float(b)
    assert math.isfinite(a) and math.isfinite(b) and (abs(a - b) <= tol), (a, b, tol)

def check0493(x, dec):
    from decimal import localcontext
    from functools import lru_cache

    def R(v):
        a = Q(str(v))
        return Decimal(a.numerator) / Decimal(a.denominator)
    with localcontext() as ctx:
        ctx.prec = 56
        P = x['parameters']
        od = x['od']
        scens = x['scenarios']
        N = len(od)
        T = len(scens)
        K = len(x['site_branches'])
        assert (N, T, K) == (52, 32, 6)
        m = P['m']
        cap = P['capacity']
        v1, v2, mu, fixed, port = map(R, (P['v1'], P['v2'], P['rate'], P['site'], P['port']))
        assert P['range_miles'] == [73, 125] and R(P['alpha']) < R('1/2')
        limit = R(P['mi_in_km']) * 1000 * min(P['range_miles'])
        j1, j2 = P['branch_gates_m']
        extra = x['extra_B_m']
        assert all((o['origin_m'] <= j1 < j2 <= o['destination_m'] for o in od))
        assert max((o['destination_m'] - o['origin_m'] + extra for o in od)) < P['gas_miles'] * 1000 * R(P['mi_in_km'])
        # The station set is an upper-level decision, not input data.
        # (6)-(10) constrain each station and its count independently.
        assert isinstance(dec['x'], list) and len(dec['x']) == K
        assert isinstance(dec['u'], list) and len(dec['u']) == K
        assert all(type(h) is int and h in (0, 1) for h in dec['x'])
        assert all(type(v) is int and 0 <= v <= m * h for v, h in zip(dec['u'], dec['x']))
        mask = sum(h << k for k, h in enumerate(dec['x']))

        def predecessors(setting, i, b):
            o = od[i]
            path = [(z, g) for g, (z, site) in enumerate(zip(P['markers_m'], x['site_branches'])) if setting >> g & 1 and site in ('common', 'AB'[b]) and (o['origin_m'] < z < o['destination_m'])]
            points = [(o['origin_m'], -1)] + sorted(path) + [(o['destination_m'] + extra * b, -2)]
            if max((v[0] - u[0] for u, v in itertools.pairwise(points))) >= limit:
                return None
            visits = [Decimal(0)] * K

            def walk(j, wt):
                if not j:
                    return wt
                if j < len(points) - 1:
                    visits[points[j][1]] += wt
                nxt = [h for h in range(j) if points[h][0] + limit > points[j][0]]
                return sum((walk(h, wt / len(nxt)) for h in nxt))
            close(walk(len(points) - 1, Decimal(1)), 1, 1e-13)
            return visits

        @lru_cache(None)
        def delay(z, n):
            if not z:
                return Decimal(0)
            a = z / mu
            assert a < n
            u = sum((a ** j / math.factorial(j) for j in range(n)))
            w = a ** n / math.factorial(n) * n / (n - a)
            return v1 * w / (u + w) * a / (n - a)
        lines = dec['scenarios']
        assert isinstance(lines, list) and len(lines) == T

        def costs(L, t0, center, q, g):
            t = t0 * (1 + Decimal('.15') * (q ** 4 + 6 * center ** 2 * q) / cap ** 4)
            return v1 * q * t + v2 * Decimal('11.063927') * g * t * (Decimal('.008493') * L / 1000 / t).exp()
        times = [R(x['branch'][b]['p10_seconds']) / 60 for b in 'AB']
        cen = [R(x['branch'][b]['count']) / 60 for b in 'AB']
        rows = [[R(z) / 60 for z in y['demand_per_hour']] for y in scens]
        ev = [[q * R(y['ev_fraction']) for q in row] for row, y in zip(rows, scens)]

        def road(t, onB, gasB):
            row = rows[t]
            prop = R(scens[t]['ev_fraction'])
            total = sum(row)
            g = total * (1 - prop)
            z = Decimal(0)
            for branch in (0, 1):
                L = j2 - j1 + extra * branch
                marker = P['markers_m'][4 + branch]
                q, gq = (onB, gasB) if branch else (total - onB, g - gasB)
                for w in (marker - j1, L - marker + j1):
                    z += costs(w, times[branch] * w / L, cen[branch], q, gq)
            path = sorted(set([j1, j2] + P['markers_m'][:4] + [o[u] for o in od for u in ('origin_m', 'destination_m')]))
            for l, r in itertools.pairwise(path):
                if l >= j1 and r <= j2:
                    continue
                q = sum((a for a, o in zip(row, od) if o['origin_m'] <= l and o['destination_m'] >= r), start=Decimal(0))
                z += costs(r - l, R(r - l) * 60 / (1000 * scens[t]['kmh']), q, q, q * (1 - prop))
            return z
        invest = port * sum(dec['u']) + fixed * sum(dec['x'])
        close(invest, dec['investment_cost'])
        val = invest
        for t, line in enumerate(lines):
            assert np.shape(line['y']) == np.shape(line['f']) == (52, 2, 2)
            z = [Decimal(0)] * K
            B = gasB = Decimal(0)
            for i in range(N):
                for cls, dem in enumerate((ev[t][i], rows[t][i] - ev[t][i])):
                    selected = line['y'][i][cls]
                    assert all(type(v) is int and v in (0, 1) for v in selected)
                    # One enabled path fixes the lower-level flow by conservation.
                    # Either A or B may be enabled separately for each class.
                    if selected == [1, 1]:
                        raise NotImplementedError('Two enabled routes require a stochastic split-equilibrium check')
                    assert sum(selected) == 1
                    for b in (0, 1):
                        f = line['f'][i][cls][b]
                        if type(f) not in (int, float) or not math.isfinite(f):
                            raise ValueError('Expected a finite numeric path flow')
                        if not (0 <= f <= float(sum(rows[t])) * selected[b]) or abs(float(selected[b] * dem) - f) > 1e-14:
                            raise ConstraintViolation(
                                f'Path flow violates route availability or demand at scenario {t}, OD {i}, class {cls}, branch {b}')
                    if cls == 0:
                        v = predecessors(mask, i, selected[1])
                        assert v is not None
                        for k, w in enumerate(v):
                            z[k] += w * dem
                    if cls == 1:
                        gasB += dem * selected[1]
                    B += dem * selected[1]
            assert len(line['queue']) == K
            qc = Decimal(0)
            for k, (w, n, q) in enumerate(zip(z, dec['u'], line['queue'])):
                assert type(q['u']) is int and q['u'] == n and (w == 0 or w < n * mu)
                close(w, q['arrival_per_min'], 1e-13)
                cost = v1 * w / mu + delay(w, n)
                close(cost / v1 / w if w else 0, q['W_minutes'], 1e-11)
                qc += cost
            rc = road(t, B, gasB)
            close(qc, line['queue_cost'], 1e-11)
            close(rc, line['travel_cost'], 1e-10)
            close(qc + rc, line['objective_value'], 1e-10)
            val += (rc + qc) / T
        return val
    return 0
