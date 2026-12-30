"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'air_liquide_direct') != 'air_liquide_direct':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        # An explicit asset directory is authoritative. Otherwise read the
        # decision attachments shipped next to this submission only.
        root = Path(os.environ.get("ORTOPIA_EMPIRICAL_DIR") or solution.parent)
        if "attachments_base64" in packet:
            # Decode a full set of decision files for this registered case.
            # Never fill missing parts from previously evaluated submissions.
            from base64 import b64decode
            required = {"values.npz"}
            files = packet["attachments_base64"]
            if not isinstance(files, dict) or set(files) != required:
                raise ValueError("Missing or unexpected decision attachments")
            root = scratch / "attachments"
            root.mkdir()
            for name in sorted(required):
                if not isinstance(files[name], str):
                    raise ValueError("Expected base64 text for " + name)
                (root / name).write_bytes(b64decode(files[name], validate=True))
        value = evaluate(model, decisions, root)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score, "metric":"discounted calendar reward" if "delivery_calendar" in decisions else "initial lookahead reward"}


import numpy as np
from scipy.ndimage import maximum_filter1d
import os, zipfile, io
from pathlib import Path

def read_arrays(path, customers):
    """Only bounded, one-dimensional numerical arrays are admitted."""
    needed = {f'{key}_{j}.npy': v['capacity_kg'] + 1 for j, v in enumerate(customers) for key in ('count', 'visits', 'v0', 'v1')}
    labels = {f'{key}_{j}.npy' for j in range(len(customers)) for key in ('lb0', 'lb1', 'ub0', 'ub1')}
    if path.stat().st_size > 40000000:
        raise ValueError('Invalid archive size')
    arrays = {}
    try:
        with zipfile.ZipFile(path) as zipped:
            names = zipped.namelist()
            assert len(names) == len(set(names)) and set(needed) <= set(names) <= set(needed) | labels
            assert sum((t.file_size for t in zipped.infolist())) <= 40000000
            for name, n in needed.items():
                info = zipped.getinfo(name)
                assert info.file_size <= 8 * n + 4096
                stream = io.BytesIO(zipped.read(name))
                version = np.lib.format.read_magic(stream)
                if version == (1, 0):
                    fn = np.lib.format.read_array_header_1_0
                elif version == (2, 0):
                    fn = np.lib.format.read_array_header_2_0
                else:
                    raise ValueError('Unsupported array format')
                shape, _, dtype = fn(stream)
                assert shape == (n,) and dtype.kind == ('f' if name.startswith('v0_') or name.startswith('v1_') else 'i') and (dtype.itemsize in (4, 8))
                a = np.frombuffer(stream.read(), dtype=dtype)
                assert a.shape == shape and np.all(np.isfinite(a))
                arrays[name[:-4]] = a
    except (zipfile.BadZipFile, EOFError, OSError) as exc:
        raise ValueError('Malformed values.npz') from exc
    return arrays

def calendar(i, out):
    """Precommit one optional direct trip per day. Ship the smaller of
    the nominated cap and available space. All later days are idle.
    """
    rows = out['delivery_calendar']
    assert set(out) == {'delivery_calendar'} and type(rows) is list and rows
    assert i['truck_count'] == 1 and i['delivery_revenue'] == 0
    scheduled = {}
    sites = {s['id']: s for s in i['customers']}
    for t, row in enumerate(rows):
        if row is None:
            continue
        assert type(row) is dict and set(row) == {'customer', 'cap_kg'}
        site = row['customer']
        amount = row['cap_kg']
        assert type(site) is int and site in sites and (sites[site]['trip_minutes'] <= i['minutes'])
        assert type(amount) is int and 0 < amount <= i['truck_kg']
        scheduled.setdefault(site, {})[t] = amount
    value = 0.0
    a = i['discount']
    h = i['holding_cost_per_kg']
    for site, s in sites.items():
        C = s['capacity_kg']
        grid = np.arange(C + 1)
        u, k = np.unique(s['daily_kg'], return_counts=True)
        weights = k / k.sum()
        transitions = [(np.maximum(grid - z, 0), p) for z, p in zip(u, weights)]
        costs = -h * grid - i['shortage_cost_per_kg'] * sum((p * np.maximum(z - grid, 0) for z, p in zip(u, weights)))
        tail = np.empty(C + 1)
        tail[0] = costs[0] / (1 - a)
        positive = [(int(z), float(p)) for z, p in zip(u, weights) if z]
        denom = 1 - a * sum((p for z, p in zip(u, weights) if not z))
        for b in range(1, C + 1):
            tail[b] = (costs[b] + a * sum((p * tail[max(0, b - z)] for z, p in positive))) / denom
        days = scheduled.get(site, {})
        for day in range(max(days, default=-1), -1, -1):
            outcome = costs + a * sum((p * tail[nxt] for nxt, p in transitions))
            upper = days.get(day, 0)
            stock = np.minimum(C, grid + upper)
            tail = outcome[stock] - s['trip_cost'] * (stock > grid)
        value += tail[s['initial_kg']]
    return value

def evaluate(i, out, root, inventory=None):
    assert i['truck_count']==1 and i['delivery_revenue']==0
    assert i['shift_minutes']==i['minutes']+i['stem_minutes'] and i['minutes']>0
    assert 0<i['discount']<1 and i['shortage_cost_per_kg']>0 and i['holding_cost_per_kg']>=0
    assert all(len(r['daily_kg'])==35 and min(r['daily_kg'])>=0 and r['trip_cost']>=0 and i['minutes']/2<r['trip_minutes']<=i['minutes'] and 0<=r['initial_kg']<=r['capacity_kg'] for r in i['customers'])
    if 'delivery_calendar' in out:
        return calendar(i, out)
    assert set(out) <= {'problem', 'first_customer', 'delivery_kg', 'lookahead_reward', 'runner_up_score', 'alternative_customer_or_idle_count', 'policy', 'discounted_optimum_lower', 'discounted_optimum_upper', 'global_optimality_proved', 'feasible_bound_policy', 'iterations', 'calendar_lower', 'relaxation_upper'}
    s = i['customers']
    a = i['discount']
    h = i['holding_cost_per_kg']
    U = np.array([v['daily_kg'] for v in s])
    C = np.array([v['capacity_kg'] for v in s])
    x = np.array([v['initial_kg'] for v in s])
    truck = i['truck_kg']
    n = len(s)
    if inventory is None:
     assert type(out['first_customer']) is int and type(out['delivery_kg']) is int
    if inventory is not None: pass
    elif out['first_customer'] == -1:
        assert out['delivery_kg'] == 0
    else:
        ids = [j for j, v in enumerate(s) if v['id'] == out['first_customer']]
        k, = ids
        assert 0 < out['delivery_kg'] <= min(C[k] - x[k], truck) and s[k]['trip_minutes'] <= i['minutes'] and (min((v['trip_minutes'] for v in s)) * 2 > i['minutes'])
    path = root / 'values.npz'
    if not path.is_file():
        raise NotImplementedError('Initial shipment fits. Submit values.npz next to the submission or via --empirical-dir for all-state policy verification.')
    if path.is_symlink():
        raise ValueError('Expected a regular values.npz file')
    B = read_arrays(path, s)
    op = U.mean(axis=1) / np.minimum(C, truck)
    op /= op.sum()
    state = x.copy()
    nr = [np.zeros(c + 1, dtype=int) for c in C]
    yes = [q.copy() for q in nr]
    for jday in np.random.Generator(np.random.PCG64(i['simulation_seed'])).integers(35, size=i['simulation_days']):
        choices = [(state[j] / U[j].mean(), j) for j in range(n) if state[j] < C[j] and U[j].sum() > 0]
        j = min(choices)[1] if choices else None
        for k, current in enumerate(state):
            nr[k][current] += 1
        if j is not None:
            yes[j][state[j]] += 1
            state[j] = min(C[j], state[j] + truck)
        state = np.maximum(0, state - U[:, jday])
    maxres = 0.0
    maxabs = 0.0
    scale = 0

    def ahead(values, width):
        return maximum_filter1d(values, size=width, origin=-(width // 2), mode='nearest')
    for j, v in enumerate(s):
        assert np.array_equal(nr[j], B[f'count_{j}']) and np.array_equal(yes[j], B[f'visits_{j}'])
        o = B[f'v0_{j}']
        p = B[f'v1_{j}']
        mix = o + (p - o) * (yes[j] + op[j]) / (1 + nr[j])
        grid = np.arange(C[j] + 1)
        u, counts = np.unique(U[j], return_counts=True)
        states = [(np.maximum(0, grid - z), int(k)) for z, k in zip(u, counts)]
        S = sum((k * np.maximum(z - grid, 0) for z, k in zip(u, counts)))
        future = sum((k * mix[m] for m, k in states)) / 35
        net = a * future - i['shortage_cost_per_kg'] * S / 35
        w0 = net - h * grid
        w1 = np.maximum(w0, ahead(net, min(truck, C[j]) + 1) - v['trip_cost'] - h * grid)
        maxres = max(maxres, float(np.max(abs(o - w0))), float(np.max(abs(p - w1))))
        maxabs = max(maxabs, float(abs(o).max()), float(abs(p).max()))
    if inventory is not None:
        if len(inventory)!=n or not all(type(v)is int and 0<=v<=cap for v,cap in zip(inventory,C)):
            raise ValueError("inventory domain")
        x=np.array(inventory,dtype=int)
    no_stage = -h * x.sum() - i['shortage_cost_per_kg'] * np.maximum(U - x[:, None], 0).sum() / 35
    base = np.stack([B[f'v0_{k}'][np.maximum(x[k] - U[k], 0)] for k in range(n)])
    gain = np.stack([(B[f'v1_{k}'] - B[f'v0_{k}'])[np.maximum(x[k] - U[k], 0)] for k in range(n)])
    scores = [(float(no_stage + a * np.mean(base.sum(axis=0) + gain.max(axis=0))), -1, 0)]
    actions = 1
    for j, v in enumerate(s):
        qs = np.arange(1, min(truck, C[j] - x[j]) + 1)
        actions += len(qs)
        if not len(qs):
            continue
        other = [k for k in range(n) if k != j]
        const = float(-h * (x.sum() - x[j]) - i['shortage_cost_per_kg'] * np.maximum(U[other] - x[other, None], 0).sum() / 35) - v['trip_cost']
        off = base[other].sum(axis=0)
        alt = gain[other].max(axis=0)
        vec = np.zeros(len(qs))
        y = qs + x[j]
        v0 = B[f'v0_{j}']
        v1 = B[f'v1_{j}']
        for day, req in enumerate(U[j]):
            stock = np.maximum(0, y - req)
            left = np.maximum(0, req - y)
            vec += -i['shortage_cost_per_kg'] * left + a * (off[day] + v0[stock] + np.maximum(alt[day], v1[stock] - v0[stock]))
        vec = const - h * y + vec / 35
        for k in np.argsort(vec)[-2:]:
            scores.append((float(vec[k]), v['id'], int(qs[k])))
    scores.sort(reverse=True)
    assert maxabs < 100000.0 and maxres < 3e-08
    err = (maxres + 1e-08) / (1 - a)
    margin = scores[0][0] - scores[1][0] if len(scores)>1 else None
    if inventory is not None:
        return dict(customer=scores[0][1],kg=scores[0][2],score=scores[0][0],margin=margin,
          error=2*a*n*err+2e-07,certified=bool(margin is None or margin>2*a*n*err+2e-07),actions=actions)
    assert margin > 2 * a * n * err + 2e-07
    assert scores[0][1:] == (out['first_customer'], out['delivery_kg'])
    if 'lookahead_reward' in out:
        assert abs(scores[0][0] - out['lookahead_reward']) < 1e-07
    if 'runner_up_score' in out:
        assert abs(scores[1][0] - out['runner_up_score']) < 1e-07
    if 'alternative_customer_or_idle_count' in out:
        assert out['alternative_customer_or_idle_count'] == len(s) + 1
    return scores[0][0]

def replay(x,d,folder):
 a=evaluate(x,d,folder,[v['initial_kg']for v in x['customers']])
 assert (a['customer'],a['kg'])==(d['first_customer'],d['delivery_kg']) and a['certified']
 return float(a['score'])
