"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0079-REAL45-R3') != 'P0079-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value, proved = verify79(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': proved, 'optimality_passed': True if proved else None, 'value': score}
from fractions import Fraction as Q
import numpy as np
import itertools

def verify79(x, d):
    n = x['jobs']
    h = x['periods']
    m = x['workers']
    release = x['release']
    cap = x['capacity']
    demand = x['consumption']
    dur = x['processing_duration_ticks']
    assert m == 2 and len(dur) == 3 and all((Q(z) == Q(1, 3) for z in x['probability']))
    jobs = d['assignment']
    start = d['starts']
    assert len(jobs) == n and np.shape(start) == (3, n) and all((type(i) == int and 0 <= i < m for i in jobs))
    ends = []
    peaks = []
    for s, times in enumerate(dur):
        lanes = np.zeros((m, h), np.int64)
        finish = 0
        for i, q in enumerate(jobs):
            a = start[s][i]
            z = a + times[q][i]
            assert type(a) == int and release[i] <= a < h and (times[q][i] > 0)
            lanes[q, a:min(z, h)] += demand[q][i]
            finish = max(finish, z)
        peaks.append(lanes.max(axis=1).tolist())
        assert np.all(lanes <= np.array(cap)[:, None])
        ends.append(finish)
    assert ends == d['completion']
    names = sorted(range(n), key=lambda j: release[j])[-12:]
    M = 1 << len(names)
    bound = np.zeros((m, 3, M), np.int64)
    for q in range(m):
        for mask in range(1, M):
            batch = [names[k] for k in range(len(names)) if mask >> k & 1]
            if all((demand[q][i] + demand[q][j] > cap[q] for i, j in itertools.combinations(batch, 2))):
                for s in range(3):
                    clock = 0
                    for j in batch:
                        clock = max(clock, release[j]) + dur[s][q][j]
                    bound[q, s, mask] = clock
        for k in range(len(names)):
            qrow = bound[q].reshape(3, -1, 2, 1 << k)
            np.maximum(qrow[:, :, 0, :], qrow[:, :, 1, :], out=qrow[:, :, 1, :])
    low = int(np.maximum(bound[0], bound[1, :, ::-1]).sum(axis=0).min())
    # A lower bound can certify equality. A gap to this bound does not invalidate a schedule.
    return Q(sum(ends), 3), low == sum(ends)
