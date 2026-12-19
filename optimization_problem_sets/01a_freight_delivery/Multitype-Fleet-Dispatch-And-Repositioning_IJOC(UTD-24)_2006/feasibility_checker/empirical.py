"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'stb_two_hopper_types') != 'stb_two_hopper_types':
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
    return {'passed': True, 'category': 'verified', 'scope': 'First-stage dispatch and all second-stage observations using the registered terminal rule', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter

def verify(J, S):
    areas = J['areas']
    n = len(areas)
    ks = J['equipment']
    assert ks == ['C114', 'C214'] and J['loaded_handling_premium_cents'] == [0, 5000]
    premium = 5000
    assert J['cents_per_empty_car_mile'] == 120 and J['weekly_car_miles'] == 1400
    mat = J['distance_miles']

    def lag(i, j):
        return max(1, (mat[i][j] + 1399) // 1400)
    market = [(areas.index(m[0]), areas.index(m[1]), m[3]) for m in J['market_table']]
    dem = [dict(z['loads']) for z in J['weeks']]
    assert all((len(m) == len(z['loads']) and all((i >= 0 and i < len(market) and (q > 0) for i, q in m.items())) for m, z in zip(dem, J['weeks'])))
    I, J2 = (J['first_stage_draw_indices'], J['second_stage_draw_indices'])
    assert len(I) == len(J2) == 13 and len(set(I + J2)) == 26
    asset = [tuple(v) for v in J['initial_fleet']]
    fleet = sum(map(sum, asset))
    cheap = sum((v[0] for v in asset))
    if not all((rule in S['terminal_policy'] for rule in ('descending published credit', 'ascending market index', 'C114 cars before C214', 'stop each class at nonpositive net credit', 'Park remaining cars at their origin'))):
        raise NotImplementedError('Only the registered terminal dispatch policy is supported')
    score = 0
    nodes = []
    scale_rows = []
    ledgers = []
    state_set = set()
    for z, sol in zip(I, S['first_stage'], strict=True):
        assert sol['draw'] == z
        req = dem[z]
        used = Counter()
        moved = Counter()
        ledger = Counter()
        base = 0
        seen = set()
        loaded = empty = stayed = 0
        for kind, i, k, to, m, q in sol['actions']:
            assert type(q) == int and q > 0 and (0 <= i < n) and (0 <= to < n) and (k in (0, 1))
            key = (kind, i, k, to, m)
            assert key not in seen
            seen.add(key)
            used[i, k] += q
            ledger[to, k, lag(i, to)] += q
            if kind == 'L':
                assert m in req and (i, to) == market[m][:2]
                moved[m] += q
                base += q * (market[m][2] - k * premium)
                loaded += q
            else:
                assert kind == 'E' and m == -1
                base -= 120 * mat[i][to] * q
                if i != to:
                    empty += q
                else:
                    stayed += q
        assert all((used[i, k] == asset[i][k] for i in range(n) for k in (0, 1)))
        assert all((q <= req[m] for m, q in moved.items()))
        assert sum(ledger.values()) == fleet
        state_set.add(tuple(sorted(ledger.items())))
        immediate = [[ledger.get((i, k, 1), 0) for k in (0, 1)] for i in range(n)]
        profits = []
        terminal_loads = []
        for z2 in J2:
            stocks = [list(v) for v in immediate]
            ret = 0
            assigned = 0
            future = Counter({(i, k, delay - 1): v for (i, k, delay), v in ledger.items() if delay > 1})
            for m in sorted(dem[z2], key=lambda m: (-market[m][2], m)):
                i, to, credit = market[m]
                rem = dem[z2][m]
                for k in (0, 1):
                    take = min(rem, stocks[i][k]) if credit > k * premium else 0
                    if take:
                        ret += take * (credit - k * premium)
                        stocks[i][k] -= take
                        rem -= take
                        assigned += take
                        future[to, k, lag(i, to)] += take
                        pass
            for i, (a, b) in enumerate(stocks):
                for k, q in enumerate((a, b)):
                    assert q >= 0
                    if q:
                        future[i, k, 1] += q
            for k in (0, 1):
                assert sum((q for (i, typ, h), q in future.items() if typ == k)) == sum((r[k] for r in asset))
            terminal_loads.append(assigned)
            profits.append(ret)
        score += len(J2) * base + sum(profits)
    return F(score, len(I) * len(J2) * 100)
