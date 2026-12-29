"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'bts_bet_anc_sea_20261208') != 'bts_bet_anc_sea_20261208':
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
        value = evaluate(model, decisions, root, instance.parent)
        if value is None:
            return {"passed":None, "feasibility_passed":True, "category":"objective_unavailable", "reason":"Itinerary capacity and nonanticipativity verified. Supply fare-histogram.csv next to the submission or via --empirical-dir for expected revenue."}
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score,
            "feasibility_passed": True,
            "objective_kind": "policy_value" if "thresholds_cents" in decisions else "policy_lower_bound",
            "objective_verified": "thresholds_cents" in decisions, "objective_units":"USD", "objective_rounding_width":0.0 if "thresholds_cents" in decisions else model["periods"]/(100*model["cell_units_per_cent"])}


import csv, hashlib, io, os
from fractions import Fraction as F
from pathlib import Path
from bisect import bisect_left
from functools import lru_cache
from itertools import accumulate
import numpy as np

def fares(root, sp):
    path = root / 'fare-histogram.csv'
    if not path.is_file():
        return None
    if path.is_symlink() or path.stat().st_size not in (81844, 90120):
        raise NotImplementedError('Unrecognized fare-histogram.csv')
    # Git may have converted LF to CRLF. Only the exact registered LF
    # histogram (length and digest) may be used to compute revenues.
    data = path.read_bytes()
    if len(data) == 90120 and data.count(b'\r\n') == 8276:
        data = data.replace(b'\r\n', b'\n')
    if len(data) != 81844 or hashlib.sha256(data).hexdigest() != '8cadb44d806637fac8d4893c36d6dfcd764bf72dad268f90bdecbbd358987007':
        raise NotImplementedError('Unrecognized fare-histogram.csv')
    groups = [[], [], []]
    for row in csv.DictReader(io.StringIO(data.decode('utf-8-sig'))):
        groups[int(row['leg_mask']) - 1].append((int(row['fare_cents']), int(row['survey_passengers'])))
    assert [sum((n for f, n in g)) for g in groups] == sp['survey_weights']
    return groups

def thresholds(row):
    assert type(row) is list and len(row) == 3
    for q in row:
        if q is None:
            continue
        assert type(q) in (str, float, int) and F(str(q)) >= 0 and math.isfinite(float(F(str(q))))
    return tuple((None if q is None else F(str(q)) for q in row))

def check_thresholds(sp, d, groups):
    """Periods are chronological. Accept iff seats remain and the quoted
    fare strictly exceeds the threshold for its mask. Null rejects the mask.
    """
    T = sp['periods']
    rows = d['thresholds_cents']
    assert type(rows) is list and len(rows) == T
    policy = list(map(thresholds, rows))
    if groups is None:
        return None

    @lru_cache(None)
    def mass(h, cut):
        if cut is None:
            return (0.0, 0.0)
        p = F(0)
        v = F(0)
        for fare, n in groups[h]:
            high = fare + F(1, 2)
            low = min(high, max(fare - F(1, 2), cut))
            p += n * (high - low)
            v += n * (high - low) * (low + high) / 2
        w = F(sp['expected_group_arrivals'][h], T * sp['survey_weights'][h])
        return (float(w * p), float(w * v))
    a, b = sp['capacities']
    value = np.zeros((a + 1, b + 1))
    for row in reversed(policy):
        updated = value.copy()
        for h, (da, db) in enumerate(sp['seat_consumption']):
            prob, receipt = mass(h, row[h])
            updated[da:, db:] += receipt + prob * (value[:a + 1 - da, :b + 1 - db] - value[da:, db:])
        value = updated
    return value[-1, -1] / 100

def integral(points, S, mult):
    weights = [n for f, n in points]
    centers = [f * S for f, n in points]
    lows = [p - S // 2 for p in centers]
    prefix = list(accumulate(weights, initial=0))
    receipts = list(accumulate((p * n for p, n in zip(centers, weights)), initial=0))

    @lru_cache(maxsize=32768)
    def weighted_gain(cost):
        assert cost >= 0
        k = bisect_left(lows, cost)
        prob = S * (prefix[-1] - prefix[k])
        cash = 2 * S * (receipts[-1] - receipts[k])
        if k and lows[k - 1] + S > cost:
            high = lows[k - 1] + S
            mass = weights[k - 1] * (high - cost)
            prob += mass
            cash += mass * (high + cost)
        return mult * (cash - 2 * cost * prob)
    return weighted_gain

def evaluate(sp, d, root, inputs):
    T = sp['periods']
    S = sp['cell_units_per_cent']
    a, b = sp['capacities']
    groups = fares(inputs, sp)
    if set(d) == {'thresholds_cents'}:
        return check_thresholds(sp, d, groups)
    if 'policy' not in d or type(d['policy']) is not str or set(d) - {'policy', 'lower_expected_USD', 'upper_expected_USD', 'certified_max_policy_loss_USD', 'optimum_rounded_USD', 'always_accept_lower_USD', 'always_accept_upper_USD', 'certified_min_gain_over_always_accept_USD', 'global_optimality_proven', 'scope'}:
        raise NotImplementedError('Use a thresholds_cents policy or supply the raw opportunity cost table')
    if groups is None or not (root / 'policy.i64').is_file():
        raise NotImplementedError('Supply the raw little-endian policy.i64 layers and fare-histogram.csv next to the submission or via --empirical-dir')
    path = root / 'policy.i64'
    if path.is_symlink():
        raise ValueError('Expected a regular policy.i64 file')
    assert path.stat().st_size == (T + 1) * (a + 1) * (b + 1) * 8
    W = sp['survey_weights']
    rates = sp['expected_group_arrivals']
    lcm = math.lcm(*W)
    mult = [r * (lcm // n) for r, n in zip(rates, W)]
    gains = [integral(g, S, m) for g, m in zip(groups, mult)]
    D = 2 * S * T * lcm
    n = (a + 1) * (b + 1)
    width = b + 1
    import array, sys

    def layer(stream):
        buf = stream.read(n * 8)
        assert len(buf) == n * 8
        v = array.array('q')
        v.frombytes(buf)
        if sys.byteorder != 'little':
            v.byteswap()
        return v
    with path.open('rb') as stream:
        prev = layer(stream)
        assert not any(prev)
        for t in range(1, T + 1):
            curr = layer(stream)
            for i in range(a + 1):
                for j in range(b + 1):
                    x = i * width + j
                    options = []
                    if i:
                        options.append((0, x - width))
                    if j:
                        options.append((1, x - 1))
                    if i and j:
                        options.append((2, x - width - 1))
                    g = 0
                    for h, y in options:
                        delta = prev[x] - prev[y]
                        g += gains[h](delta)
                    v = curr[x] - prev[x]
                    assert D * v <= g < D * (v + 1), (t, i, j)
            prev = curr
        assert not stream.read(1)
    lower = F(prev[-1], 100 * S)
    if 'lower_expected_USD' in d:
        assert F(str(d['lower_expected_USD'])) == lower
    if 'upper_expected_USD' in d:
        assert F(str(d['upper_expected_USD'])) == lower + F(T, 100 * S)
    return lower
