"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0174-HAPPYCHIC-0214-132885-Z1') != 'P0174-HAPPYCHIC-0214-132885-Z1':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        path = instance.with_name('wave.txt')
        if not path.is_file():
            return {'passed': None, 'reason': 'Missing registered wave.txt'}
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != 'e0fa64a699de0435a414be5e61defcd941a7731d0ae056147f576c8b3ee2f948':
            return {'passed': None, 'reason': 'Registered data mismatch wave.txt'}
        model['_wave'] = raw.decode('latin1')
        value = check_P0174(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Order assignments, inventory, synchronized resources, sequencing and timing', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
import collections
from collections import Counter
import numpy as np
Counter = collections.Counter

def number(x):
    if type(x) not in (int, float, str) or len(str(x)) > 100:
        raise Unknown('non-scalar')
    n = float(F(str(x)))
    known(math.isfinite(n), 'non-finite')
    return n

def near(x, y, eps=1e-06):
    return abs(x - y) <= eps

class Unknown(Exception):
    pass

class Invalid(Exception):
    pass

def require(c, label):
    if not c:
        raise Invalid(label)

def replay(d, alpha, beta, gamma, qty, mu, robot, rank_r, worker, rank_p, service, rank_s, eps, theta, rho, sol):
    S, U, O, R, P = (len(d['shelves']), len(d['products']), len(d['orders']), d['robots'], d['pickers'])
    assert sorted(map(int, d['products'])) == list(range(1, U + 1))
    assert sorted(map(int, d['orders'])) == list(range(1, O + 1))
    H = d['handling_ticks_per_positive_sku']
    M = d['timing_bounds']['M_time']
    ss = list(d['shelves'])
    sloc = {s: i + 1 for i, s in enumerate(ss)}
    idx = {**sloc, d['start']: 0, d['end']: S + 1}
    D = np.full((S + 2, S + 2), -1, dtype=np.int64)
    text = d['_wave']
    for line in text.split('//LocStart LocEnd ShortestPath')[1].split('//Location coordinates')[0].splitlines():
        if line.strip():
            u, v, dd = map(int, line.split())
            if u in idx and v in idx:
                D[idx[u], idx[v]] = dd
    assert np.all(D[0, 1:] >= 0) and np.all(D[:-1, -1] >= 0)
    a, b = np.nonzero(D >= 0)
    edgecount = len(a)
    assert edgecount == S * (S - 1) // 2 + 2 * S + 1
    ends = range(1, S + 1)
    demand = np.zeros((O, U), dtype=np.int64)
    stock = np.zeros((S, U), dtype=np.int64)
    attrs = np.zeros((U, 2), dtype=np.int64)
    for us, (s, w, v) in d['products'].items():
        stock[sloc[s] - 1, int(us) - 1] = d['available_qty'][us]
        attrs[int(us) - 1] = (w, v)
    for oid, rec in d['orders'].items():
        for us, q in rec['lines'].items():
            demand[int(oid) - 1, int(us) - 1] = q
    assert not np.any(robot[:, D < 0]) and (not np.any(worker[:, D < 0])), 'forbidden directed shelf arc'
    nops = mu.sum(axis=2)
    families = Counter()

    def check(label, mask):
        arr = np.asarray(mask)
        assert np.all(arr), label
        families[label] += arr.size
    check('4.1_epigraph', eps[:, -1] <= sol['objective'])
    assert eps[:, -1].max() == sol['objective']
    check('4.2', alpha.sum(axis=1) == 1)
    check('4.3', alpha.sum(axis=0) <= d['order_limit'])
    check('4.4', gamma.sum(axis=0) <= 1)
    check('4.5', gamma.sum(axis=0) <= beta.sum(axis=0))
    check('4.6', beta <= gamma.sum(axis=0))
    check('4.7_lower', mu <= qty)
    check('4.7_upper', qty <= stock * mu)
    check('4.8', qty <= stock * beta[:, :, None])
    check('4.9', beta <= nops)
    check('4.10', alpha.T @ demand == qty.sum(axis=1))
    check('4.11', qty.sum(axis=0) <= stock)
    load = qty.sum(axis=1) @ attrs
    check('4.12', load[:, 0] <= d['robot_capacity'][0])
    check('4.13', load[:, 1] <= d['robot_capacity'][1])

    def route_checks(tag, arc, rank, vis, sources, targets, orderM):
        check(tag + '_in', arc.sum(axis=1)[:, 1:-1] == vis)
        check(tag + '_out', arc.sum(axis=2)[:, 1:-1] == vis)
        check(tag + '_leave', arc[:, 0, :].sum(axis=1) == 1)
        check(tag + '_return', arc[:, :, -1].sum(axis=1) == 1)
        for rid in range(len(arc)):
            check(tag + '_mtz', rank[rid, sources] + 1 - orderM * (1 - arc[rid, sources, targets].astype(np.int64)) <= rank[rid, targets])
        check(tag + '_visit_rank', rank[:, 1:-1] <= vis.sum(axis=1)[:, None])
        assert np.all(rank[:, 0] == 0) and np.min(rank) >= 0
    route_checks('robot', robot, rank_r, beta, a, b, d['timing_bounds']['M_shelf_rank'])
    route_checks('picker', worker, rank_p, gamma, a, b, d['timing_bounds']['M_shelf_rank'])
    ra, rb = zip(*[(i, k) for i in range(R + 1) for k in range(1, R + 2) if i != k])
    ra, rb = (np.array(ra), np.array(rb))
    route_checks('service', service, rank_s, beta.T, ra, rb, d['timing_bounds']['M_robot_rank'])
    for mat, label in [(gamma, 'picker_symmetry'), (alpha.T, 'robot_symmetry')]:
        sums = mat @ np.arange(1, mat.shape[1] + 1)
        for i in range(mat.shape[0]):
            check(label, sums[i] <= sums[i + 1:])
    check('4.26', eps[:, 1:] >= robot[:, 0, 1:] * D[0, 1:])
    check('4.28', theta[:, 1:] >= worker[:, 0, 1:] * D[0, 1:])
    orig, dest = (a[a > 0], b[a > 0])
    for r in range(R):
        force = rho[r, orig - 1] + H * nops[r, orig - 1] + D[orig, dest]
        check('4.27', eps[r, dest] >= force - M * (1 - robot[r, orig, dest].astype(np.int64)))
        for p in range(P):
            check('4.29', theta[p, dest] >= force - M * (1 - worker[p, orig, dest].astype(np.int64)))
            off = M * (2 - beta[r].astype(np.int64) - gamma[p])
            check('4.30_robot', rho[r] >= eps[r, 1:-1] - off)
            check('4.30_picker', rho[r] >= theta[p, 1:-1] - off)
        for k in range(R):
            if r != k:
                check('4.31', rho[k] >= rho[r] + H * nops[r] - M * (1 - service[:, r + 1, k + 1].astype(np.int64)))
    check('4.32', eps[:, 1:-1] <= M * beta.astype(np.int64))
    check('4.33', theta[:, 1:-1] <= M * gamma.astype(np.int64))
    check('4.34', rho <= M * beta.astype(np.int64))
    assert all((np.min(t) >= 0 for t in [qty, eps, theta, rho])) and np.min(alpha) >= 0 and (np.max(alpha) <= 1)
    assert max(eps.max(), theta.max(), rho.max()) <= d['timing_bounds']['horizon']

def known(c, label):
    if not c:
        raise Unknown(label)

def integer(x):
    y = number(x)
    require(near(y, round(y), 1e-07), 'integrality')
    return round(y)

def check_P0174(x, d):
    import numpy as np
    R = x['robots']
    P = x['pickers']
    S = len(x['shelves'])
    U = len(x['products'])
    O = len(x['orders'])
    sizes = dict(O=O, R=R, S=S, P=P, U=U)
    fields = {}
    for label, axes in dict(alpha='OR', beta='RS', gamma='PS', quantity='RSU', mu='RSU', delta='Rss', delta_order='Rs', varepsilon='Pss', varepsilon_order='Ps', sigma='Srr', sigma_order='Sr', epsilon='Rs', theta='Ps', rho='RS').items():
        fields[label] = (np.zeros(tuple((sizes[a.upper()] + 2 * int(a.islower()) for a in axes)), dtype=np.int64), axes)
    for k, v in d.items():
        if k == 'makespan' or v == 0:
            continue
        name, s = k[:-1].split('[')
        arr, axes = fields[name]
        inds = []
        for a, z in zip(axes, s.split(','), strict=True):
            if a.islower() and z in ['__start', '__end']:
                j = 0 if z == '__start' else sizes[a.upper()] + 1
            else:
                known(z.startswith(a.upper()) and 1 <= int(z[1:]) <= sizes[a.upper()], 'invalid label')
                j = int(z[1:]) - int(a.isupper())
            inds.append(j)
        y = integer(v)
        require(0 <= y <= x['timing_bounds']['horizon'] and (not arr[tuple(inds)]), 'decision domain')
        if name in ('alpha', 'beta', 'gamma', 'mu', 'delta', 'varepsilon', 'sigma'):
            require(y == 1, 'binary ' + name)
        arr[tuple(inds)] = y
    fields = {k: v[0] for k, v in fields.items()}
    require(not fields['sigma'][:, np.arange(R + 2), np.arange(R + 2)].any(), 'self service')
    require(not fields['sigma'][:, :, 0].any() and (not fields['sigma'][:, -1, :].any()), 'dummy service arc')
    cost = integer(d['makespan'])
    replay(x, *[fields[k] for k in 'alpha beta gamma quantity mu delta delta_order varepsilon varepsilon_order sigma sigma_order epsilon theta rho'.split()], {'objective': cost})
    return cost
