"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'stb_hopper_20261208') != 'stb_hopper_20261208':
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

def verify(m, sol):
    import hashlib
    n = len(m['areas'])
    R = sum(m['fleet'])
    L = len(m['commodities'])
    origin = m['fleet']
    assert len(sol) == len(m['weeks']) == 26
    rcost = {tuple(x[:3]): x[3] for x in m['observed_training_credit']}
    bytype = dict(m['commodity_credit'])

    def pert(t, i, j, l):
        raw = ('P0449-STB-2024/%d/%d/%d/%d' % (t, i, j, l)).encode('ascii')
        return int(hashlib.sha256(raw).hexdigest()[:8], 16) % 97

    def unit(t, i, j, l):
        if l == 0:
            return 0 if i == j else 12000 * m['empty_miles'][i][j] + pert(t, i, j, 0)
        key = (m['areas'][i], m['areas'][j], l)
        return pert(t, i, j, l) - rcost.get(key, bytype[l])
    details = []
    op_total = loaded_total = demand_total = 0
    for t, cert in enumerate(sol):
        assert cert['resources'] == origin
        incoming = [0] * n
        outgoing = [0] * n
        flows = {}
        op = 0
        loaded = 0
        for i, j, l, x in cert['moves']:
            key = (i, j, l)
            assert type(x) == int and x > 0 and (0 <= i < n) and (0 <= j < n) and (l == 0 or l in bytype) and (key not in flows)
            flows[key] = x
            incoming[j] += x
            outgoing[i] += x
            op += unit(t, i, j, l) * x
            if l:
                loaded += x
        assert outgoing == origin and incoming == cert['next_state'] and (sum(incoming) == R)
        assert op == cert['operating_cost']
        p = cert['potential']
        assert len(p) == 2 * n + 1 and all((type(x) == int for x in p))
        dual = R * p[-1] - sum((x * y for x, y in zip(origin, p)))
        for i in range(n):
            for j in range(n):
                red = unit(t, i, j, 0) + p[i] - p[n + j]
                assert red >= 0
                if (i, j, 0) in flows:
                    assert red == 0
        caps = {(i, j, l): cnt for i, j, l, cnt in m['weeks'][t]}
        assert len(caps) == len(m['weeks'][t])
        assert all((l == 0 or (i, j, l) in caps for i, j, l in flows))
        for (i, j, l), cap in caps.items():
            x = flows.get((i, j, l), 0)
            red = unit(t, i, j, l) + p[i] - p[n + j]
            assert 0 <= x <= cap and (x == 0 or red <= 0) and (x == cap or red >= 0)
            dual += min(red, 0) * cap
        future = 0
        segments = 0
        negative_units = 0
        for j, available in enumerate(incoming):
            runs = m['continuation'][j] if t < 25 else []
            cost_floor = None
            start = 0
            for stop, slope in [*runs, [R, 0]]:
                if start >= R:
                    break
                stop = min(stop, R)
                assert stop >= start and (cost_floor is None or slope >= cost_floor) and (slope <= 0)
                if stop == start:
                    continue
                taken = max(0, min(stop, available) - start)
                red = slope + p[n + j] - p[-1]
                assert (taken == 0 or red <= 0) and (taken == stop - start or red >= 0)
                future += taken * slope
                dual += (stop - start) * min(0, red)
                segments += 1
                if slope < 0:
                    negative_units += stop - start
                cost_floor = slope
                start = stop
            assert start == R
        assert op + future == dual == cert['embedded_objective']
        demand_total += sum(caps.values())
        loaded_total += loaded
        op_total += op
        origin = incoming
    return op_total
