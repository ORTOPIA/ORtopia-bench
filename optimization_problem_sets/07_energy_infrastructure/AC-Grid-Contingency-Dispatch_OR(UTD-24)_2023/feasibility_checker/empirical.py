"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes(),parse_float=Dec)
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'polish_winter_line_scopf') != 'polish_winter_line_scopf':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes(),parse_float=Dec)
    try:
        # An explicit asset directory is authoritative. Otherwise read the
        # decision attachments shipped next to this submission only.
        root = Path(os.environ.get("ORTOPIA_EMPIRICAL_DIR") or solution.parent)
        if "attachments_base64" in packet:
            # Decode a full set of decision files for this registered case.
            # Never fill missing parts from previously evaluated submissions.
            from base64 import b64decode
            required = {f"angles-{i:02}.i32.gz" for i in range(math.ceil(len(model["lines"]) / 128))}
            required.add("post-adjustments.json.gz")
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
from decimal import Decimal as Dec, getcontext, ROUND_CEILING, ROUND_FLOOR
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
    getcontext().prec = 75
    assert type(S) is dict
    # The legacy representation is unmodified. A new, explicit policy derives
    # every post-outage active power from a single frequency decrease per event.
    controlled = S.get('controller_deviations') == 'saturated_droop_v1'
    if controlled:
        required = {'controller_deviations', 'frequency_drop_hz', 'base_active_generation_MW',
                    'bus_voltage_pu', 'base_angles_1e8_rad', 'post_angle_delta_shards',
                    'post_adjustments', 'post_common_voltage_offsets_1e8_pu'}
        if set(S) != required:
            raise ValueError('Provide only the required saturated_droop_v1 fields')
        def finite(x):
            return type(x) is int or (type(x) is Dec and x.is_finite())
        for key in ('bus_voltage_pu', 'base_active_generation_MW'):
            if type(S[key]) is not list or not all(map(finite, S[key])):
                raise ValueError('Expected a finite numerical vector for ' + key)
        angles = S['base_angles_1e8_rad']
        if type(angles) is not list or not all(type(i) is int and -2**31 <= i < 2**31 for i in angles):
            raise ValueError('Expected signed integer angles')
    else:
        assert set(S) <= {'base_angles_1e8_rad', 'pre_and_post_active_generation_MW', 'post_angle_delta_shards', 'rows_per_shard', 'scalar_format', 'reference_index', 'frequency_drop_hz', 'controller_deviations', 'bus_voltage_pu', 'voltage_magnitudes', 'shunts', 'reactive_policy', 'derived', 'post_adjustments', 'post_adjustments_units'}
        assert all((type(i) is int and -2 ** 31 <= i < 2 ** 31 for i in S['base_angles_1e8_rad']))
        assert all((type(i) in (int, Dec) for key in ('bus_voltage_pu', 'pre_and_post_active_generation_MW') for i in S[key]))
        assert all((type(S[k]) in (int, Dec) for k in ('controller_deviations', 'frequency_drop_hz')))
    assert S.get('reference_index', 0) == 0 and S.get('rows_per_shard', 128) == 128

    def d(x):
        return Dec(x)
    nodes = T['buses']
    gens = T['generators']
    lines = T['lines']
    n, g, e = (len(nodes), len(gens), len(lines))
    N = e + 1
    incidences = e * e
    loc = np.array([z[1] for z in gens])
    gb = len(set(loc))
    a = np.array([z[1] for z in lines])
    b = np.array([z[2] for z in lines])
    vol = list(map(d, S['bus_voltage_pu']))
    active = list(map(d, S['base_active_generation_MW' if controlled else 'pre_and_post_active_generation_MW']))
    if controlled:
        frequency = S['frequency_drop_hz']
        if finite(frequency):
            frequency = [frequency] * e
        if type(frequency) is not list or len(frequency) != e or not all(map(finite, frequency)):
            raise ValueError('Use one frequency decrease or a vector with one entry per outage')
        signed_offsets = S['post_common_voltage_offsets_1e8_pu']
        if type(signed_offsets) is not list or len(signed_offsets) != n or not all(type(i) is int for i in signed_offsets):
            raise ValueError('Use one signed common voltage offset per bus')
    else:
        assert S['frequency_drop_hz'] == S['controller_deviations'] == 0
    assert T['reference_bus_index'] == 0
    assert all((d(z[9]) <= v <= d(z[10]) for v, z in zip(vol, nodes, strict=True)))
    assert all((d(z[4]) <= p <= d(z[5]) and d(z[10]) >= 0 for p, z in zip(active, gens, strict=True)))
    base = np.array(S['base_angles_1e8_rad'], dtype=np.int64)
    assert len(base) == n and base[0] == 0
    coeff = []
    limits = []
    prad = []
    for z in lines:
        _, i, j, rr, xx, ch, ra, rc = z
        rr, xx, ch = map(d, (rr, xx, ch))
        den = rr * rr + xx * xx
        assert rr >= 0 and xx > 0 and (ra > 0) and (rc >= ra)
        gg = 100 * rr / den
        bb = -100 * xx / den
        sh = 50 * ch
        vi, vj = (vol[i], vol[j])
        cross = vi * vj
        cs = ((gg * vi * vi, -gg * cross, -bb * cross), (-(bb + sh) * vi * vi, bb * cross, -gg * cross), (gg * vj * vj, -gg * cross, bb * cross), (-(bb + sh) * vj * vj, bb * cross, gg * cross))
        bound = max((sum((abs(y) for y in expr)) for expr in cs))
        assert bound < 10 ** 7 and all((abs(d(float(y)) - y) < d('1e-8') * (1 + abs(y)) * d('.0001') for expr in cs for y in expr))
        coeff.append(cs)
        prad.append(float(d('1e-10') * (1 + bound)) + 1e-10)
        limits.append([d(ra) * vi, d(ra) * vj, d(rc) * vi, d(rc) * vj])
    coeff = np.array(coeff, dtype=float)
    limits = np.array(limits, dtype=float)
    err = np.array(prad)
    deg = np.bincount(np.r_[a, b], minlength=n)
    assert deg.max() <= 10

    def add(ix, x):
        return np.bincount(ix, weights=x, minlength=n)

    def nd(x, y):
        return add(a, x) + add(b, y)
    node_err = 1e-06 + 2 * nd(err, err)
    pd = np.array([v[4] for v in nodes], float)
    qd = np.array([v[5] for v in nodes], float)
    shv = np.array([z[6] * v * v for z, v in zip(nodes, vol)], float)
    pg = add(loc, np.array(active, float))
    low = np.array([z[6] for z in gens], float)
    high = np.array([z[7] for z in gens], float)
    lo = add(loc, low)
    hi = add(loc, high)
    prior = np.zeros(g)
    sofar = np.zeros(n)
    for i, place in enumerate(loc):
        prior[i] = sofar[place]
        sofar[place] += high[i] - low[i]
    assert max((np.max(np.abs(y)) for y in [pg, pd, qd, shv, lo, hi, limits])) < 1000000.0
    sin_poly = [(-1) ** k / math.factorial(2 * k + 1) for k in range(9)]
    cos_poly = [(-1) ** k / math.factorial(2 * k) for k in range(10)]

    def horner(poly, xx):
        val = poly[-1]
        for c in reversed(poly[:-1]):
            val = val * xx + c
        return val
    changed = 0
    distinct_pg = int(np.count_nonzero(np.array([z[2] for z in gens], float) != np.array(active, float)))
    base_mismatch = {}
    penalties = []
    upper = []
    flow_count = 0
    max_excursion = 0
    unique_angles = set()
    assert S['post_adjustments'] == 'post-adjustments.json.gz'
    assert S['post_angle_delta_shards'] == [f'angles-{p:02}.i32.gz' for p in range(math.ceil(e / 128))]
    adjustments = json.loads(sample(root, 'post-adjustments.json.gz', 32 * 1024 ** 2))
    assert type(adjustments) is list and all((type(x) is list for x in adjustments))
    assert len(adjustments) == e
    fixed_v = np.array(vol, float)
    gv = set(loc)
    if controlled:
        # The common offset is a compression basis, not an extra operating point.
        # Bounds and controller signs refer to the final voltage after both offsets.
        common = np.asarray([float(d(v) / 10**8) for v in signed_offsets])
        bad_common = {i for i, v in enumerate(signed_offsets)
                      if not d(nodes[i][9]) <= vol[i] + d(v) / 10**8 <= d(nodes[i][10])}
        if not np.all(np.isfinite(common)):
            raise ValueError('Nonfinite voltage offsets')
        common_v = np.array([float(x + d(v) / 10**8) for x, v in zip(vol, signed_offsets)])
        sign_v = np.sign(common).astype(np.int8)
        last_delta = None
        def response(delta):
            # Equations (10)-(12) give exactly the saturated affine response.
            answer = []
            for p, z in zip(active, gens):
                lo_p, hi_p, slope = map(d, (z[4], z[5], z[10]))
                target = p + slope * d(delta) if slope else p
                answer.append(min(hi_p, max(lo_p, target)))
            return add(loc, np.array(answer, float))
    changed_v = 0
    changed_scenarios = 0
    for part, name in enumerate(S['post_angle_delta_shards']):
        start = 128 * part
        assert name == f'angles-{part:02}.i32.gz' and part < len(range(0, e, 128))
        length = min(128, e - start)
        delta = np.frombuffer(sample(root, name, length * n * 4), dtype='<i4').reshape(length, n).cumsum(axis=1, dtype=np.int64)
        assert np.all(delta[:, 0] == 0)
        for k, shift in ([(None, np.zeros(n, dtype=np.int64))] if part == 0 else []) + list(zip(range(start, start + length), delta)):
            if controlled and k is not None:
                case_vol = common_v.copy()
                signs = sign_v.copy()
                if frequency[k] != last_delta:
                    case_pg = response(frequency[k])
                    last_delta = frequency[k]
            else:
                case_vol = fixed_v.copy()
                case_pg = pg
            total_shift = shift.copy()
            changes = adjustments[k] if k is not None else []
            assert len({i for i, _, _ in changes}) == len(changes)
            if controlled and k is not None and not bad_common.issubset({i for i, _, _ in changes}):
                raise ValueError('An unchanged bus voltage is outside its interval')
            for i, da, dv in changes:
                assert all((type(t) is int for t in (i, da, dv))) and abs(da) < 2 ** 44 and (0 <= i < n) and (controlled or i not in gv or dv == 0)
                if controlled:
                    dv += signed_offsets[i]
                    signs[i] = (dv > 0) - (dv < 0)
                exact_v = vol[i] + d(dv) / 10 ** 8
                assert d(nodes[i][9]) <= exact_v <= d(nodes[i][10])
                case_vol[i] = float(exact_v)
                total_shift[i] += da
                changed_v += int(dv != 0)
            changed_scenarios += int(bool(np.any(total_shift)) or bool(changes))
            ratio = case_vol / fixed_v
            assert np.all(ratio > 0) and np.max(ratio) < 1.5
            local = coeff.copy()
            local[:, :2, 0] *= ratio[a, None] ** 2
            local[:, 2:, 0] *= ratio[b, None] ** 2
            local[:, :, 1:] *= (ratio[a] * ratio[b])[:, None, None]
            theta = base + total_shift
            dx = theta[a] - theta[b]
            if k is not None:
                dx[k] = 0
            max_excursion = max(max_excursion, int(max(abs(dx))))
            assert theta[0] == 0
            if not controlled:
                assert max(abs(dx)) <= 100000000
            x = dx / 100000000.0
            xx = x * x
            sn = x * horner(sin_poly, xx)
            cs = horner(cos_poly, xx)
            if controlled:
                # Outside the certified polynomial domain use the original AC functions.
                wide = np.abs(dx) > 100000000
                if np.any(wide):
                    sn[wide] = np.sin(x[wide])
                    cs[wide] = np.cos(x[wide])
            fp, fq, tp, tq = (local[:, :, 0] + local[:, :, 1] * cs[:, None] + local[:, :, 2] * sn[:, None]).T
            lim = (limits[:, :2] if k is None else limits[:, 2:]) * np.column_stack((ratio[a], ratio[b]))
            if k is not None:
                changed += np.count_nonzero(total_shift)
                fp[k] = fq[k] = tp[k] = tq[k] = 0
            sp = case_pg - pd - nd(fp, tp)
            requested = qd - shv * ratio * ratio + nd(fq, tq)
            target = np.clip(requested, lo, hi)
            if controlled and k is not None:
                # A rise forces all colocated generators to their lower reactive
                # bounds, a fall to their upper bounds, by (7)-(9).
                target = np.where(signs > 0, lo, np.where(signs < 0, hi, target))
            qg = low + np.clip((target - lo)[loc] - prior, 0, high - low)
            assert np.all(qg >= low - 1e-10) and np.all(qg <= high + 1e-10)
            if controlled and k is not None:
                assert np.all(np.abs(qg[signs[loc] > 0] - low[signs[loc] > 0]) < 1e-7)
                assert np.all(np.abs(qg[signs[loc] < 0] - high[signs[loc] < 0]) < 1e-7)
            sq = add(loc, qg) - requested
            assert max(abs(add(loc, qg) - target)) < 1e-07
            sl1 = np.maximum(0, np.sqrt(fp * fp + fq * fq) - lim[:, 0])
            sl2 = np.maximum(0, np.sqrt(tp * tp + tq * tq) - lim[:, 1])
            if k is None:
                base_mismatch = dict(base_total_abs_P_imbalance_MW=float(sum(abs(sp))), base_total_abs_Q_imbalance_Mvar=float(sum(abs(sq))), base_total_terminal_overload=float(sum(sl1) + sum(sl2)))
            exact_hi = 100 * (sum((np.abs(sp) + 5 * node_err) ** 2) + sum((np.abs(sq) + 5 * node_err) ** 2) + sum((sl1 + 15 * err + 1e-07) ** 2) + sum((sl2 + 15 * err + 1e-07) ** 2))
            upper.append(float(exact_hi) * (1 + 1e-09) + 1e-05)
            penalties.append(100 * (sp @ sp + sq @ sq + sl1 @ sl1 + sl2 @ sl2))
            flow_count += e - (k is not None)
    assert len(upper) == N and flow_count == e * e and (T['one_line_outage_per_branch_row'] == [z[0] for z in lines])
    cost = sum((p * d(z[8]) + d(z[9]) for p, z in zip(active, gens)))
    return float(cost) + penalties[0] + math.fsum(penalties[1:]) / e
