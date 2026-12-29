"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'ortec_grocery_20261208') != 'ortec_grocery_20261208':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        if value is None:
            return {"passed":None,"feasibility_passed":True,"category":"objective_unavailable","reason":"Route cover and fill rates verified. Supply ORTEC-n701-k64.vrp via --empirical-dir to evaluate travel cost."}
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


import numpy as np
import os, hashlib
from pathlib import Path

def independent_fill(capacity, hist, n):
    H = 16
    S = 10 ** 8
    Q = capacity * H
    q = np.arange(Q + 1, dtype=np.int64)
    L = np.full(Q + 1, S)
    U = L.copy()
    cert = []
    for length in range(1, 30):
        newL = np.zeros(Q + 1, dtype=np.int64)
        newU = newL.copy()
        for d, count in hist:
            den = d * H
            lo = newL * 0
            hi = lo.copy()
            for u in range(min(Q, den) + 1):
                np.maximum(lo[u:], np.minimum(u * S // den, L[:Q + 1 - u]), out=lo[u:])
                best = (np.minimum(q[u:], min(u + 1, den)) * S + den - 1) // den
                np.maximum(hi[u:], np.minimum(best, U[:Q + 1 - u]), out=hi[u:])
            newL += count * lo
            newU += count * hi
        L = newL // n
        U = (newU + n - 1) // n
        assert np.all(L <= U)
        cert.append([length, int(L[-1]), int(U[-1])])
        if U[-1] * 10 < 9 * S:
            break
        assert L[-1] * 10 >= 9 * S
    assert cert[-1][2] * 10 < 9 * S
    return (len(cert) - 1, cert, S)

def evaluate(model, U):
    """Customers use the source's dense route indices 1..n. Zero is the depot."""
    assert type(U) is dict and set(U) <= {'routes', 'total_seconds', 'improvement_seconds', 'exchanges', 'wall_seconds'}
    n = len(model['customer_ids'])
    N = n + 1
    Q = model['capacity']
    freq = model['common_positive_demand_frequency']
    assert model['customer_ids'] == list(range(2, N + 1)) and model['depot_id'] == 1 and (model['target_fill_rate'] == '9/10')
    paths = U['routes']
    assert type(paths) is list and all((type(r) is list and len(r) > 0 and all((type(c) is int for c in r)) for r in paths))
    assert sorted([c for r in paths for c in r]) == list(range(1, N))
    K, fill, scale = independent_fill(Q, freq, n)
    assert max(map(len, paths)) <= K
    V = [10 ** 9] * (Q + 1)
    for _ in range(K):
        V = [sum((freq_d * max((min(x * 10 ** 9 // d, V[q - x]) for x in range(min(d, q) + 1))) for d, freq_d in freq)) // n for q in range(Q + 1)]
    assert 10 * V[-1] >= 9 * 10 ** 9
    name = 'ORTEC-n701-k64.vrp'
    root = os.environ.get('ORTOPIA_EMPIRICAL_DIR')
    if not root or not (Path(root) / name).is_file():
        return None
    raw = (Path(root) / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != 'd1121997dbcd8f315fd2de5f3a0d94895f5e8cfb4d261ad8eac8aec17690d466':
        raise NotImplementedError('Wrong ORTEC matrix digest')
    txt = raw.decode()
    tokens = np.fromstring(txt.split('EDGE_WEIGHT_SECTION')[1].split('NODE_COORD_SECTION')[0], sep=' ', dtype=np.int64)
    C = np.zeros((N, N), dtype=np.int64)
    idx = np.tril_indices(N, -1)
    assert len(tokens) == len(idx[0])
    C[idx] = tokens
    C += C.T.copy()
    cost = sum((int(C[a, b]) for r in paths for a, b in zip([0] + r, r + [0])))
    if 'total_seconds' in U:
        assert U['total_seconds'] == cost
    return cost
