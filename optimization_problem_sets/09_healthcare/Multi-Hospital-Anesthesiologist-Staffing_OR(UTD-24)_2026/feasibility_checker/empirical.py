"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0025-REAL45-R3' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0025-REAL45-R3') != 'P0025-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        raw = instance.with_name('demand-vectors.u8.gz').read_bytes()
        if hashlib.sha256(raw).hexdigest() != '00ecf53a015db777867b51affc54736010dc8d1ecdfd4b08cd12f11a78c784b5':
            return {'passed': None, 'reason': 'Unrecognized empirical demand vectors'}
        model['_demand'] = raw
        value = doctors(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import numpy as np
import gzip

def doctors(x, d):
    n = len(x['people'])
    k = len(x['center'])
    y = d['regular']
    r = d['reserve']
    assert len(y) == len(r) == n
    for i in range(n):
        assert r[i] in (0, 1) and (y[i] == -1 or (y[i] in x['people'][i]['regular_sites'] and (not r[i]))) and x['people'][i]['available']
    src = np.frombuffer(gzip.decompress(x['_demand']), np.uint8).reshape(-1, k)
    call = d['calls']
    ids = call['columns']
    q = np.asarray(call['rows'])
    assert q.dtype.kind in 'iu' and all((type(v) is int for v in y + r + ids))
    assert np.all((q >= -1) & (q < k)) and ids == [i for i, t in enumerate(r) if t] and (q.shape == (len(src), sum(r)))
    for a, b in x['priority_pairs']:
        assert r[a] >= r[b]
        if r[b]:
            qb = q[:, ids.index(b)]
            assert np.all((qb < 0) | (q[:, ids.index(a)] == qb))
    cc = x['costs']
    bill = ((q != -1) * cc['called'] + (q == -1) * cc['unused']).sum(axis=1) * 100
    for i in range(k):
        h = (y.count(i) + (q == i).sum(axis=1)) * x['shift']
        diff = x['slope'] * (src[:, i].astype(np.int64) - x['center'][i])
        lo = x['lower_at_center'][i] + diff
        up = x['upper_at_center'][i] + diff
        assert np.all((lo <= up) & (lo >= 0))
        bill += np.maximum((up - h) * cc['overtime'], (h - lo) * cc['idle'])
    return int(bill.max()) / 100
