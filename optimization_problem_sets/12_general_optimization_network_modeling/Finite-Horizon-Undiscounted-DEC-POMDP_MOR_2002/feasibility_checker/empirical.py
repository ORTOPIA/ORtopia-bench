"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0539-TLC-DEC-POMDP-v2') != 'P0539-TLC-DEC-POMDP-v2':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = _candidate_score(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

def press(w, t):
    if t == 0:
        return w['signals']
    a = [0, 0]
    for rt, _, o, _ in w['requests']:
        if max(0, t - 600) <= rt < t:
            a[o] = 1
    return a

def fail_if(bad, msg):
    if bad:
        raise ValueError(msg)

def array(xs, n, msg, lo=None, hi=None):
    fail_if(type(xs) != list or len(xs) != n, msg + ' length')
    if lo is not None:
        fail_if(any((type(x) != int or not lo <= x <= hi for x in xs)), msg + ' integer domain')

def evaluate(d, s):
    X = s['flow']
    nodes = d['nodes']
    array(X, len(nodes), 'flow')
    index = {}
    for j, node in enumerate(nodes):
        i, e, o, v, x, p, a = node
        array(X[j], 2, 'flow ' + str(j), 0, 1)
        fail_if(sum(X[j]) != (1 if p < 0 else X[p][a]), f'sequence flow {j}')
        index[tuple(node)] = j
    moves = served = 0
    visits = set()
    for w in d['windows']:
        ready = [0, 0]
        zone = [0, 1]
        first = [-1, -1]
        prior = [-1, -1]
        last = [-1, -1]
        cur = 0
        req = w['requests']
        for e in range(30):
            t = e * 80
            msg = press(w, t)
            for i in (0, 1):
                if ready[i] > t:
                    continue
                z = zone[i]
                key = (i, e, z, first[i], msg[z], prior[i], last[i])
                fail_if(key not in index, 'unrecognized private state')
                j = index[key]
                fail_if(sum(X[j]) != 1, f'missing active action {j}')
                visits.add(j)
                prior[i] = j
                last[i] = X[j][1]
                if last[i]:
                    ready[i] = t + d['travel_seconds'][z]
                    zone[i] = 1 - z
                    moves += 1
            end = 3000 if e == 29 else t + 80
            while cur < len(req) and req[cur][0] < end:
                rt, y, o, z = req[cur]
                cur += 1
                for i in (0, 1):
                    if ready[i] <= rt and zone[i] == o:
                        ready[i] = y
                        zone[i] = z
                        if first[i] < 0:
                            first[i] = e + 1
                        served += 1
                        break
    M = 8 * len(d['windows']) + 1
    count = d['productive_nonroot']
    return dict(objective=M * served - moves)

def _candidate_score(d, v):
    return evaluate(d, v)['objective']
