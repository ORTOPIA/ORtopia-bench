"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'polish_offpeak_regional_scacopf') != 'polish_offpeak_regional_scacopf':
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
        root = solution.parent if any(solution.parent.glob("*.gz")) else Path(os.environ.get("ORTOPIA_EMPIRICAL_DIR") or solution.parent)
        if "attachments_base64" in packet:
            # Decode a full set of decision files for this registered case.
            # Never fill missing parts from previously evaluated submissions.
            from base64 import b64decode
            required = {f"states-{i:02}.i32.gz" for i in range(math.ceil(len(model["events"]) / 64))}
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
            "optimality_checked": False, "value": score}


from pathlib import Path
from decimal import Decimal as Dec, ROUND_CEILING, ROUND_FLOOR
import gzip, os
import numpy as np

def sample(root, name, limit):
    path = root / name
    if not path.is_file() or path.is_symlink():
        raise NotImplementedError('Missing contingency decision shard ' + name)
    if path.stat().st_size > 2 * limit + 1024:
        raise ValueError('Oversize contingency decision shard')
    try:
        with gzip.open(path, 'rb') as source:
            data = source.read(limit + 1)
        if len(data) > limit:
            raise ValueError('Oversized decision payload')
        return data
    except (OSError, EOFError) as exc:
        raise ValueError('Malformed decision shard ' + name) from exc

def evaluate(T, S, root):
    assert type(S) is dict
    assert set(S) <= {'angle_base_i32', 'voltage_base_i32', 'units_real_MW', 'delta_microMW', 'angle_rad_quantum', 'voltage_quantum', 'state_chunks', 'lift'}
    for key in ('angle_rad_quantum', 'voltage_quantum'):
        if key in S:
            assert Dec(str(S[key])) == Dec('1e-8')
    assert all((type(i) is int and -2 ** 31 <= i < 2 ** 31 for k in ('angle_base_i32', 'voltage_base_i32') for i in S[k]))
    assert all((type(i) in (int, float) and math.isfinite(i) for i in S['units_real_MW']))
    nodes, edges, units = (T['buses'], T['branches'], T['units'])
    ev = T['events']
    n, m, g, K = (len(nodes), len(edges), len(units), len(ev))
    states = K + 1
    N = np.asarray(nodes)
    E = np.asarray(edges)
    loc = np.array([u[1] for u in units])
    area = N[:, 1].astype(int)
    a, b = E[:, 1:3].astype(int).T
    tx = E[:, 3].astype(bool)
    ref = T['reference']
    dec = lambda v: Dec(str(v))

    def col(i):
        return np.array([u[i] for u in units], float)
    pg = np.asarray(S['units_real_MW'], float)
    assert pg.shape == (g,)
    pmin, pmax, qmin, qmax, alpha = map(col, [4, 5, 6, 7, 8])
    a0 = np.array(S['angle_base_i32'], np.int64)
    v0 = np.array(S['voltage_base_i32'], np.int64)
    assert a0.shape == v0.shape == (n,) and a0[ref] == 0 and (len(S['delta_microMW']) == K)
    assert all((type(y) is int for ar in [S['angle_base_i32'], S['voltage_base_i32'], S['delta_microMW']] for y in ar))
    vmin = np.array([int((dec(z[8]) * 10 ** 8).to_integral_value(rounding=ROUND_CEILING)) for z in nodes])
    vmax = np.array([int((dec(z[9]) * 10 ** 8).to_integral_value(rounding=ROUND_FLOOR)) for z in nodes])
    cost = Dec(0)
    for u, x in zip(units, S['units_real_MW']):
        assert dec(u[4]) <= dec(x) <= dec(u[5])
        pts = u[9]
        frac = (dec(x) - dec(u[4])) / (dec(u[5]) - dec(u[4])) if u[5] > u[4] else Dec(0)
        cost += dec(pts[0][1]) + frac * (dec(pts[-1][1]) - dec(pts[0][1]))

    def at(ix, x):
        return np.bincount(ix, weights=x, minlength=n)

    def both(x, y):
        return at(a, x) + at(b, y)
    R, X = (E[:, 4], E[:, 5])
    G = 100 * R / (R ** 2 + X ** 2)
    B = -100 * X / (R ** 2 + X ** 2)
    tap = E[:, 7]
    ch = 50 * E[:, 6]
    mag = 100 * E[:, 9]
    phase = E[:, 8] * math.pi / 180

    def series(x, odd):
        z = x * x
        v = np.zeros_like(x)
        for k in reversed(range(20)):
            v = v * z + (-1) ** k / math.factorial(2 * k + int(odd))
        return v * x if odd else v
    assert min(tap) > 0.5 and max(vmax) * 1e-08 < 1.5 and (max(abs(phase)) < 0.1)
    err = 1e-09 + 1e-10 * (1 + abs(G) + abs(B) + abs(ch) + abs(mag)) * (1 + 1 / tap ** 2 + 1 / tap) * 3
    degree = np.bincount(np.r_[a, b], minlength=n)
    assert max(degree) < 50
    berr = 2e-06 + 2 * both(err, err)
    trerr = 4 * err + 2e-07

    def penalty(v):
        return 1000 * np.minimum(2, v) + 5000 * np.clip(v - 2, 0, 50) + 1000000 * np.maximum(v - 52, 0)

    def mean_up(ls):
        return math.fsum(ls) / len(ls)
    numerics = []
    uppers = []
    nonpart = online = changed_a = changed_v = changed_states = responded = distinct_p = 0
    controlled_changes = 0
    part = 0
    peak_angle = 0.0
    for start in range(0, K, 64):
        name = f'states-{start // 64:02}.i32.gz'
        block = np.frombuffer(sample(root, name, min(64, K - start) * 8 * n), dtype='<i4').reshape(min(64, K - start), 2, n)
        cases = ([(-1, np.zeros((2, n), dtype=np.int32))] if start == 0 else []) + [(start + h, z) for h, z in enumerate(block)]
        for k, (da, dv) in cases:
            amps = v0 + dv
            angs = a0 + da
            assert np.all((amps >= vmin) & (amps <= vmax))
            v = amps * 1e-08
            phi = (angs[a] - angs[b]) * 1e-08 - phase
            peak_angle = max(peak_angle, float(np.max(abs(phi))))
            assert peak_angle <= 3 and max(abs(angs)) * 1e-08 < 10
            co = series(phi, False)
            sn = series(phi, True)
            vi = v[a] / tap
            vj = v[b]
            prod = vi * vj
            po = G * vi ** 2 - prod * (G * co + B * sn)
            pd = G * vj ** 2 - prod * (G * co - B * sn)
            qo = -(B + ch) * vi ** 2 - mag * v[a] ** 2 + prod * (B * co - G * sn)
            qd = -(B + ch) * vj ** 2 + prod * (B * co + G * sn)
            kind, j = ev[k] if k >= 0 else ('base', -1)
            moving = pg.copy()
            ql = qmin.copy()
            qh = qmax.copy()
            active = np.ones(g, bool)
            if kind == 'branch':
                po[j] = pd[j] = qo[j] = qd[j] = 0
                allowed = np.isin(area[loc], [area[a[j]], area[b[j]]])
            if kind == 'generator':
                active[j] = False
                allowed = (area[loc] == area[loc[j]]) & active
            if k >= 0:
                nonpart += int((active & ~allowed).sum())
                part += int(allowed.sum())
                d = S['delta_microMW'][k]
                assert abs(d) <= 10001 * 10 ** 6
                moving[allowed] = np.clip(pg[allowed] + alpha[allowed] * d / 1000000.0, pmin[allowed], pmax[allowed])
                if not active.all():
                    moving[j] = ql[j] = qh[j] = 0
                assert np.all(moving[active] >= pmin[active]) and np.all(moving[active] <= pmax[active])
                down = dv[loc] < 0
                up = dv[loc] > 0
                controlled_changes += int(np.count_nonzero((down | up) & active))
                ql[down] = qh[down]
                qh[up] = ql[up]
                distinct_p += int(np.count_nonzero((moving != pg) & active))
                responded += int(np.any((moving != pg) & active))
                changed_a += int(np.count_nonzero(da))
                changed_v += int(np.count_nonzero(dv))
                changed_states += int(da.any() or dv.any())
            online += m - int(kind == 'branch')
            mismatch = at(loc, moving) - N[:, 2] - N[:, 4] * v * v - both(po, pd)
            need = N[:, 3] - N[:, 5] * v * v + both(qo, qd)
            L, H = (at(loc, ql), at(loc, qh))
            assert np.all(L <= H + 1e-08)
            rq = np.maximum.reduce([np.zeros(n), L - need, need - H])
            limit = E[:, 11 if k >= 0 else 10]
            over = np.maximum.reduce([np.zeros(m), np.hypot(po, qo) - limit * np.where(tx, 1, v[a]), np.hypot(pd, qd) - limit * np.where(tx, 1, v[b])])
            val = lambda p, q, s: float(penalty(p).sum() + penalty(q).sum() + penalty(s).sum())
            numerics.append(val(abs(mismatch), rq, over))
            uppers.append(val(abs(mismatch) + berr, rq + berr, over + trerr) * (1 + 1e-09) + 0.001)
    assert len(numerics) == states
    return float(cost) + 0.5 * (numerics[0] + mean_up(numerics[1:]))
