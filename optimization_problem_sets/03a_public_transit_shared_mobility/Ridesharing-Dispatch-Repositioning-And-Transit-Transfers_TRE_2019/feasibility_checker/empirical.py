"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'rideaustin_capmetro_20160813_evening_dispatch') != 'rideaustin_capmetro_20160813_evening_dispatch':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        from os import environ
        from pathlib import Path
        import gzip, hashlib
        folder = Path(environ.get('ORTOPIA_EMPIRICAL_DIR') or instance.parent)
        materials = {}
        for filename, digest in {'dated-routing.json': ('9e9ce324c58780896259574ae6cb7a91', '9f8e306c0f42588dacbfcdf46c5a3dbd'), 'parameters.json': ('5bf225046ce128d1477da8b40fdf6e5e', '0fa517e0df482b625fc9fab1492a737c'), 'drive-edges.csv.gz': ('d4d52270a185764e10fe97c22ed52c0c', '05cb1babecc62740a39d84e70d6b018a'), 'osm-20160813-roads.json.gz': ('f7d42befc7cefcb93f50a98ae739c29d', 'b8db38598f82b356199af179e7c8892a')}.items():
            file = folder / filename
            if not file.is_file():
                return {'passed': None, 'category': 'missing_artifact', 'reason': 'Supply the registered P0495 routing files with --empirical-dir (missing ' + filename + ')'}
            raw = file.read_bytes()
            if hashlib.sha256(raw).hexdigest() != ''.join(digest):
                return {'passed': None, 'category': 'missing_artifact', 'reason': 'Wrong routing file: ' + filename}
            materials[filename] = raw
        model['_routing'] = json.loads(materials['dated-routing.json'])
        model['_params'] = json.loads(materials['parameters.json'])
        model['_edges'] = gzip.decompress(materials['drive-edges.csv.gz'])
        model['_osm'] = json.loads(gzip.decompress(materials['osm-20160813-roads.json.gz']))
        results = replay(model, decisions)
        if 'lookahead_calibration' in model:
            assert all(r['served']==r['scheduled'] and not r['halt'] for r in results.values()), 'Incomplete new scenario'

    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'All requests completed on every dispatch and P2 branch' if 'lookahead_calibration' in model else 'Four modeled branches including the documented halt condition, excluding a guarantee of complete service', 'optimality_checked': False, 'verified_components': {
                k: {'完成时间': v['last_passenger_time'], '已服务': v['served'],
                    '计划': v['scheduled'], '各次P2目标': [r.get('objective') for r in v['P2_certificates']]}
                for k, v in results.items()},
            'branches': {k: {'served': v['served'], 'scheduled': v['scheduled'], 'halted': bool(v['halt'])} for k, v in results.items()}}
from fractions import Fraction as F
from itertools import product
from collections import defaultdict, deque
from functools import lru_cache

def p2(d, row, floor):
    idle = row['idle']
    B = sum(idle)
    caps = d['relocation']['limits']
    rates = list(map(F, row['rates']))
    service = list(map(F, row['service']))
    times = [[F(x) for x in r] for r in row['zone_times']]
    cost = d['relocation']['flow_cost']
    theta = F(d['relocation']['theta'])
    rhos = [[(F(0), F(0))] + [tuple(map(F, x)) for x in k] for k in d['queue']['rho_root_enclosures']]
    options = {}
    for a in range(floor, idle[0] - floor + 1):
        for b in range(floor, idle[0] - a + 1):
            for c in range(floor, idle[1] - floor + 1):
                for e in range(floor, idle[1] - c + 1):
                    n = idle[0] - b + c
                    if not (0 <= n <= caps[0] and 0 <= B - n <= caps[1]):
                        continue
                    value = a * cost[0][0] + b * cost[0][1] + c * cost[1][0] + e * cost[1][1]
                    options[n] = min(options.get(n, value), value)
    low = None
    high = None
    for n, move in options.items():
        ns = [n, B - n]
        zbound = []
        for i, num in enumerate(ns):
            if not num:
                zbound.append((0, 0))
                continue
            pts = rhos[i]
            lower = []
            upper = []
            for j in range(1, num + 1):
                for k in range(num, len(pts)):
                    mix = F(0) if j == k else F(num - j, k - j)
                    lower.append((1 - mix) * pts[j][0] + mix * pts[k][0])
                    upper.append((1 - mix) * pts[j][1] + mix * pts[k][1])
            zbound.append((max(lower) * service[i], max(upper) * service[i]))
        for pair in product((0, 1), repeat=2):
            loads = [sum((rates[k] for k, v in enumerate(pair) if v == z)) for z in (0, 1)]
            if any((z in pair and ns[z] == 0 for z in (0, 1))):
                continue
            value = sum((rates[k] * times[k][dest] for k, dest in enumerate(pair))) + theta * move
            if all((loads[z] <= zbound[z][1] for z in (0, 1))):
                low = value if low is None else min(low, value)
            if all((loads[z] <= zbound[z][0] for z in (0, 1))):
                high = value if high is None else min(high, value)
    result = row['result']
    if high is None:
        assert low is None and result['status'] == 'proven_infeasible'
        return {'feasible': False}
    assert low == high == F(result['objective']) and result['status'] == 'proven_optimal'
    ans = result['optimum']
    w = ans['W']
    X = ans['X']
    Y = [list(map(F, r)) for r in ans['Y']]
    for z in (0, 1):
        assert sum(X[z]) == 1 and all((x in (0, 1) for x in X[z]))
        assert len(Y[z]) == caps[z] and all((0 <= v <= 1 for v in Y[z])) and (list(reversed(sorted(Y[z]))) == Y[z])
        assert all((isinstance(v, int) and v >= floor for v in w[z]))
        assert sum(w[z]) == ans['S'][z] <= idle[z] and w[0][z] + w[1][z] == ans['D'][z]
        assert sum(Y[z]) == idle[z] - ans['S'][z] + ans['D'][z] and max(X[0][z], X[1][z]) <= Y[z][0]
        mixture = [Y[z][j] - (Y[z][j + 1] if j + 1 < len(Y[z]) else 0) for j in range(len(Y[z]))]
        assert sum((rates[i] * X[i][z] for i in (0, 1))) <= service[z] * sum((p * rhos[z][j + 1][0] for j, p in enumerate(mixture)))
    original = sum((rates[i] * times[i][j] * X[i][j] + theta * cost[i][j] * w[i][j] for i, j in product((0, 1), repeat=2)))
    assert original == low
    return dict(feasible=True, objective=str(low), enumerated_splits=len(options))

def replay(packet, submission):
    data = packet
    params = data['_params']
    if 'lookahead_calibration' in data:
        record=data['lookahead_calibration']
        ids=record['history_units']
        assert ids and ids==sorted(set(ids)) and min(ids)>=0 and max(ids)<len(data['history'])
        ar=sum(len(data['history'][j]['arrivals']) for j in ids)
        times=[q['duration'] for j in ids for q in data['history'][j]['completed']]
        N=len(data['station_ids'])*params['initial_taxis_per_station']
        lam=F(ar,N*len(ids)*params['relocation_interval_seconds'])
        mu=F(len(times),sum(times))
        assert 0<lam<mu
        beta=mu*lam/(2*(mu-lam))
        assert record==dict(history_units=ids,arrivals=ar,completed=len(times),duration=sum(times),fleet=N,rate_per_vehicle=str(lam),mu=str(mu),beta_per_second=str(beta))
        params=dict(params,beta_per_second=str(beta))

    routing = data['_routing']
    speed = F(params['car_mm_per_second'])
    walk_speed = F(params['walk_mm_per_second'])
    anchors = routing['modes']['drive']['snap_ids']
    walk = routing['modes']['walk']['millimeters']
    before = {}
    back = defaultdict(list)
    edge = defaultdict(dict)
    for l in packet['_edges'].splitlines():
        u, v, w = map(int, l.split(b','))
        back[v].append((u, w))
        edge[u][v] = w

    @lru_cache(maxsize=None)
    def labels(t):
        ds = {t: 0}
        q = deque([t])
        inside = {t}
        while q:
            u = q.popleft()
            inside.remove(u)
            for v, w in back[u]:
                if ds[u] + w < ds.get(v, 10 ** 32):
                    ds[v] = ds[u] + w
                    if v not in inside:
                        q.append(v)
                        inside.add(v)
        return ds

    def norm(x):
        if isinstance(x, (list, tuple)):
            return (int(x[0]), int(x[1]), F(x[2]))
        return int(x)

    def travel(x, y):
        y = int(y)
        x = norm(x)
        if isinstance(x, tuple):
            return (x[2] + labels(y)[x[1]]) / speed
        return F(labels(y)[x]) / speed

    def advance(x, y, dt):
        if y is None:
            return x
        x = norm(x)
        y = int(y)
        dist = dt * speed
        if isinstance(x, tuple):
            if dist < x[2]:
                return (x[0], x[1], x[2] - dist)
            dist -= x[2]
            x = x[1]
        while dist and x != y:
            v = sorted((v for v, w in edge[x].items() if w + labels(y)[v] == labels(y)[x]))[0]
            if dist < edge[x][v]:
                return (x, v, F(edge[x][v]) - dist)
            dist -= edge[x][v]
            x = v
        return x

    def compute(v, jobs, route, t):
        start = norm(v['x'])
        board = set(v['aboard'])
        passenger = 0
        at = t
        picks = {}
        drops = {}
        for ident, act in route:
            trip = jobs[ident]
            dest = anchors[trip['o' if act == 'p' else 'd']]
            at += travel(start, dest)
            start = dest
            if act == 'p':
                assert ident not in board and len(board) < params['passenger_capacity']
                at = max(at, F(trip['ready']))
                board.add(ident)
                picks[ident] = at
            else:
                assert ident in board
                board.remove(ident)
                drops[ident] = at
                passenger += at - F(trip['requested'])
        assert not board
        span = at - t
        g = F(params['gamma'])
        return (g * span + (1 - g) * (F(params['beta_per_second']) * span * span + passenger), picks, drops)

    def connection(a, b, ready):
        ts = sorted(((q['dep'], q['arr']) for q in data['train_schedule'] if q['origin'] == a and q['dest'] == b))
        for i, (d, e) in enumerate(ts):
            if d >= ready:
                return (d, e, F(d - ts[i - 1][0] if i else ts[1][0] - d, 2) + e - d)
        return None

    def root(m):

        def passes(x):
            if not x:
                return True
            return sum((F((m - k) * math.factorial(m), math.factorial(k)) * x ** (k - m - 1) for k in range(m))) >= 20
        den = 10 ** 13
        a = 0
        b = m * den
        while passes(F(b, den)):
            b *= 2
        while b - a > 1:
            mid = (a + b) // 2
            if passes(F(mid, den)):
                a = mid
            else:
                b = mid
        return (F(a, den), F(b, den))
    roots = [root(i) for i in range(1, 21)]

    def verify(s):
        count = 0
        options = 0
        initial = data['station_ids']
        vstates = {f'fleet-{z}-{i:02}': {'x': anchors[initial[z]], 'route': [], 'jobs': {}, 'aboard': [], 'relocating': None} for z in range(2) for i in range(params['initial_taxis_per_station'])}
        epochs = defaultdict(lambda: defaultdict(list))
        for k in ('dispatches', 'riding_events', 'relocation_movements', 'relocations'):
            for e in s[k]:
                epochs[F(e['time'] if 'time' in e else e['t'])][k].append(e)
        prev = F(0)
        completed = {}
        picked = {}
        dispatch = {}
        p2_summary = []
        observed = defaultdict(lambda: [{'at': [], 'served': []}, {'at': [], 'served': []}])
        for i, w in enumerate(data['history'], -3):
            for e in w['arrivals']:
                observed[i][initial.index(e['zone'])]['at'].append(e['point'])
            for e in w['completed']:
                observed[i][initial.index(e['origin_zone'])]['served'].append(F(e['duration']))

        def zone(k):
            return min(range(2), key=lambda i: geo(routing['coordinates'][k], routing['coordinates'][initial[i]]))

        def dest(v):
            if v['route']:
                j, a = v['route'][0]
                return anchors[v['jobs'][j]['o' if a == 'p' else 'd']]
            return v['relocating']
        osm = packet['_osm']
        coord = {n['id']: (n['lat'], n['lon']) for n in osm['elements'] if n['type'] == 'node' and n['id'] in edge}
        for t, ev in sorted(epochs.items()):
            for v in vstates.values():
                v['x'] = advance(v['x'], dest(v), t - prev)
            prev = t

            def apply_stop(e):
                j, act, vid = (e['job'], e['action'], e['vehicle'])
                v = vstates[vid]
                assert v['route'].pop(0) == [j, act] and norm(v['x']) == int(e['x']) == anchors[e['origin'] if act == 'p' else e['destination']]
                if act == 'p':
                    assert j not in picked and t >= F(v['jobs'][j]['ready']) and (len(v['aboard']) < params['passenger_capacity'])
                    v['aboard'].append(j)
                    picked[j] = t
                else:
                    assert j in v['aboard'] and j not in completed
                    v['aboard'].remove(j)
                    del v['jobs'][j]
                    completed[j] = t
                    observed[t // 900][zone(e['origin'])]['served'].append(t - picked[j])
            delayed = []
            for e in ev['riding_events']:
                if e['job'] in vstates[e['vehicle']]['jobs']:
                    apply_stop(e)
                else:
                    delayed.append(e)
            for m in ev['relocation_movements']:
                if 'arrived' in m:
                    v = vstates[m['arrived']]
                    assert v['relocating'] == int(m['x']) == v['x']
                    v['relocating'] = None
            for e in ev['dispatches']:
                j = e['request']
                dispatch[j] = e
                logv = e['before']['vehicles']
                assert set(logv) == set(vstates)
                for vid, v in vstates.items():
                    lv = logv[vid]
                    assert norm(v['x']) == norm(lv['x']) and v['route'] == lv['route'] and (sorted(v['aboard']) == lv['aboard']) and (v['relocating'] == lv['relocating'])
                    assert set(v['jobs']) == set(lv['jobs'])
                    for job, d in v['jobs'].items():
                        assert all((str(d[k]) == str(lv['jobs'][job][k]) for k in d))
                menu = []
                evaluated = {}
                for ch in e['alternatives']:
                    mode = ch['mode']
                    aa, bb = (ch['a'], ch['b'])
                    o, d = (e['origin'], e['destination'])

                    def checkoffer(off):
                        nonlocal count
                        k = (off['o'], off['d'], off['ready'])
                        if k in evaluated:
                            return
                        evaluated[k] = True
                        ranks = []
                        by = off['by_vehicle']
                        assert set(by) == {vid for vid, v in logv.items() if travel(v['x'], anchors[off['o']]) <= params['road_search_seconds']}
                        for vid, x in by.items():
                            v = logv[vid]
                            old = compute(v, v['jobs'], v['route'], t)[0]
                            if v['relocating'] is not None:
                                h = travel(v['x'], v['relocating'])
                                g = F(params['gamma'])
                                old = g * h + (1 - g) * F(params['beta_per_second']) * h * h
                            jobs = {**v['jobs'], j: {'o': x['o'], 'd': x['d'], 'ready': x['ready'], 'requested': x['ready']}}
                            cost, pu, dr = compute(v, jobs, x['route'], t)
                            assert set(dr) == set(jobs) and cost - old == F(x['delta']) and (old == F(x['prior_cost'])) and (cost == F(x['cost']))
                            assert dr[j] - t == F(x['eta']) and pu[j] - t == F(x['wait'])
                            ranks.append((s['sign'] * (cost - old), dr[j], vid))
                            count += 1
                        assert min(ranks)[2] == off['veh'] and all((off[k] == by[off['veh']][k] for k in by[off['veh']]))
                    pre, post = (ch['pre'], ch['post'])
                    for offer in (pre, post):
                        if offer:
                            checkoffer(offer)
                    if mode == 'r':
                        sc = s['sign'] * F(pre['delta'])
                        elapsed = F(pre['eta'])
                    else:
                        wi = 0 if pre else F(walk[o][aa]) / walk_speed
                        wo = 0 if post else F(walk[bb][d]) / walk_speed
                        dep, arr, base = connection(aa, bb, t + (F(pre['eta']) if pre else wi))
                        sc = wi + wo + base + s['sign'] * sum((F(x['delta']) for x in (pre, post) if x))
                        elapsed = F(post['eta']) if mode == 'wtr' else arr + (F(post['eta']) if post else wo) - t
                    assert (sc, elapsed) == (F(ch['score']), F(ch['elapsed']))
                    menu.append((mode, elapsed, sc, aa or '', bb or '', ch))
                    options += 1
                keys = set(((x[0], x[3], x[4]) for x in menu))
                assert ('r', '', '') in keys
                if '/exit' not in j:
                    assert keys == {('r', '', '')} | {(mode, a, b) for a in initial for b in initial if a != b for mode in ('rtw', 'wtr', 'rtr')}
                per_mode = [min([row for row in menu if row[0] == k], key=lambda r: r[1:5]) for k in set((row[0] for row in menu))]
                win = min(per_mode, key=lambda row: (row[2], row[1], row[0]))
                ch = win[5]
                off = ch['pre'] or ch['post']
                vid = off['veh']
                assert (e['mode'], e['assigned'], F(e['score']), e['actual_inserted_route']) == (win[0], vid, win[2], off['route'])
                v = vstates[vid]
                v['relocating'] = None
                v['route'] = off['route'].copy()
                v['jobs'][j] = {'o': off['o'], 'd': off['d'], 'requested': off['ready'], 'ready': off['ready']}
                observed[t // 900][zone(e['origin'])]['at'].append(e['origin'])
            for q in ev['relocations']:
                zt = [[travel(a, b) for b in q['centroids']] for a in q['centroids']]
                assert zt == [[F(n) for n in row] for row in q['zone_times']]
                windows = [observed[k] for k in range(t // 900 - 3, t // 900)]
                for z in range(2):
                    assert all((row[z]['at'] == original[z]['at'] and row[z]['served'] == list(map(F, original[z]['served'])) for row, original in zip(windows, q['recent_three'])))
                    calc = [sum((sum((routing['coordinates'][k][j] for k in w[z]['at'])) / len(w[z]['at']) for w in windows)) / 3 for j in (0, 1)]
                    assert min(coord, key=lambda u: (geo(calc, coord[u]), u)) == int(q['centroids'][z])
                    assert q['idle'][z] == sum((not v['route'] and v['relocating'] is None and (min(range(2), key=lambda k: geo(coord[int(v['x'])], routing['coordinates'][initial[k]])) == z) for v in vstates.values()))
                    observed_rate = sum((F(len(row[z]['at']), 900) for row in windows)) / 3
                    assert F(q['rates'][z]) == observed_rate + F(sum((1 for tt, zz in q['anticipated_exits'].values() if zz == z and t <= F(tt) < (t // 900 + 1) * 900)), 900)
                    assert F(q['service'][z]) == sum((F(len(row[z]['served']), sum(row[z]['served'])) for row in windows)) / 3
                dd = {'relocation': {'limits': [20] * 2, 'theta': params['theta'], 'flow_cost': zt}, 'queue': {'rho_root_enclosures': [roots, roots]}}
                p2_summary.append(p2(dd, q, s['W_min']))
            for m in ev['relocation_movements']:
                if 'departing' in m:
                    v = vstates[m['departing']]
                    assert not v['route'] and v['relocating'] is None and (norm(v['x']) == int(m['origin']))
                    v['relocating'] = m['target']
            for e in delayed:
                apply_stop(e)
        recorded_requests = {a['ref']: a for a in data['requests']}
        assert set(recorded_requests) == {k for k in dispatch if '/' not in k}
        for k, a in recorded_requests.items():
            assert (a['origin'], a['dest'], a['requested']) == (dispatch[k]['origin'], dispatch[k]['destination'], F(dispatch[k]['time']))
        rail = {q['root']: q for q in s['train_segments']}
        for k, q in rail.items():
            d = dispatch[k]
            walkin = F(walk[d['origin']][q['entry']]) / walk_speed
            ready = F(d['time']) + walkin if d['mode'] == 'wtr' else completed[k]
            dep, arr, _ = connection(q['entry'], q['exit'], ready)
            assert (dep, arr, ready) == (F(q['depart']), F(q['arrival']), F(q['readiness']))
            if d['mode'] == 'wtr' and k in picked:
                assert picked[k] >= arr
            if d['mode'] == 'rtr' and k + '/exit' in dispatch:
                assert F(dispatch[k + '/exit']['time']) == arr
        for k, time in s['finished'].items():
            mode = dispatch[k]['mode']
            expected = completed[k + '/exit'] if mode == 'rtr' else completed[k] if mode != 'rtw' else F(rail[k]['arrival']) + F(walk[rail[k]['exit']][recorded_requests[k]['dest']]) / walk_speed
            assert expected == F(time)
        assert len(s['finished']) == s['served_original']
        if s['halt']:
            h = s['halt']
            period = int(F(h['time']) // 900)
            assert any((not x['at'] or not sum(x['served']) for b in range(period - 3, period) for x in observed[b]))
        else:
            assert set(s['finished']) == set(recorded_requests) and all((not v['jobs'] and (not v['route']) and (not v['aboard']) and (v['relocating'] is None) for v in vstates.values()))
        return {'served': len(s['finished']), 'scheduled': len(recorded_requests), 'projected_vehicle_offers_evaluated': count, 'route_mode_station_combinations': options, 'P2_certificates': p2_summary, 'halt': s['halt'], 'train_trips_used': len(rail), 'last_passenger_time': str(max(map(F, s['finished'].values())))}

    def geo(a, b):
        a1, a2, b1, b2 = map(math.radians, (*a, *b))
        return math.sin((a1 - b1) / 2) ** 2 + math.cos(a1) * math.cos(b1) * math.sin((a2 - b2) / 2) ** 2
    assert set(submission) == {f'sign{sign}_flow{floor}' for sign in (-1, 1) for floor in (0, 1)}
    completed = {}
    for name, branch in submission.items():
        assert branch['sign'] in (-1, 1) and branch['W_min'] in (0, 1)
        assert name == f"sign{branch['sign']}_flow{branch['W_min']}"
        assert branch['scheduled_original'] == len(data['requests'])
        assert branch['finished'] and max(map(F, branch['finished'].values())) == F(branch['maximum_completion_time'])
        completed[name] = verify(branch)
    return completed
