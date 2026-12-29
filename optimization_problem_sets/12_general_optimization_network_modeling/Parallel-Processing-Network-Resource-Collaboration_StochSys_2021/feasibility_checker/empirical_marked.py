"""Certify a submitted FIFO policy for the single-server empirical model.

Independent rate (m-1)*mu marks on each service clock leave the service law
unchanged. Each head label counts remaining marks, capped at h. Its transition
rate is m*mu below h, mu at h. A bit per stream indicates whether the next
job's label is at least D. Only arrived heads can be served. After first
exceeding n jobs the policy uses NE priority. Its tail bound drops all departures.
"""
import base64
from fractions import Fraction as F
import json
import math
import zlib

import numpy as np
from numba import njit


UNIT = 10**10
RATE = 10**9
PROB = 10**12


def _actions(s, n, h):
    # Rows are ordered by total jobs, PS jobs, then the PS and NE bits.
    # The two inner axes are PS and NE head labels, in C order.
    shape = (2 * (n + 1) * (n + 2), h + 1, h + 1)
    size = math.prod(shape)
    text = s["actions_zlib_base64"]
    if size > 160_000_000 or not isinstance(text, str) or len(text) > 96_000_000:
        raise ValueError("Invalid action table size")
    stream = zlib.decompressobj()
    try:
        raw = stream.decompress(base64.b64decode(text, validate=True), size + 1)
    except zlib.error as exc:
        raise ValueError("Invalid compressed actions") from exc
    if len(raw) != size or not stream.eof or stream.unused_data or stream.unconsumed_tail:
        raise ValueError("Expected a single zlib stream of uint8 actions")
    actions = np.frombuffer(raw, dtype=np.uint8).reshape(shape)
    for t in range(n + 1):
        for i in range(t + 1):
            k = 4 * (t * (t + 1) // 2 + i)
            block = actions[k:k + 4]
            lo, hi = (0, 0) if not t else (1 if i else 2, 2 if i < t else 1)
            if block.min() < lo or block.max() > hi:
                raise ValueError("Use 0 only when empty, 1 for a PS head, 2 for an NE head")
    return actions


@njit
def _evaluate(actions, n, m, D, ps, ne, mu, short, weights, tail):
    """Approximate the cost of the fixed actions. The residual check certifies the result."""
    rows, size, _ = actions.shape
    V = np.zeros(actions.shape, np.int64)
    P = np.empty((rows, size))
    N = np.empty((rows, size))
    for _ in range(96):
        change = 0
        for t in range(n + 1):
            for i in range(t + 1):
                base = 4 * (t * (t + 1) // 2 + i)
                P[base:base + 4] = 0.
                N[base:base + 4] = 0.
                cost = (2 * t - i) * UNIT
                for b in range(4):
                    k = base + b
                    wp = short if b < 2 else 1. - short
                    wn = short if b % 2 == 0 else 1. - short
                    for x in range(size):
                        for y in range(size):
                            a = V[k + 4 * (t + 2), x, y] if t < n else tail[i, 0]
                            c = V[k + 4 * (t + 1), x, y] if t < n else tail[i, 1]
                            z = cost + ps * a + ne * c
                            rate = 0.
                            action = actions[k, x, y]
                            if action == 1:
                                rate = mu if x == size - 1 else mu * m
                                z += rate * (V[k, x-1, y] if x else P[k-4*(t+1), y])
                            elif action == 2:
                                rate = mu if y == size - 1 else mu * m
                                z += rate * (V[k, x, y-1] if y else N[k-4*t, x])
                            val = round(z / (.1 + ps + ne + rate))
                            change = max(change, abs(val - V[k, x, y]))
                            V[k, x, y] = val
                            P[base + b % 2 + 2 * (x >= D), y] += val * wp * weights[x]
                            N[base + b // 2 * 2 + (y >= D), x] += val * wn * weights[y]
        if change <= 10:
            break
    return V


@njit
def _ceil_product(x, p):
    # ceil(x*p/10**12), split into base-10**6 limbs to stay within int64.
    r = 10**6
    a, b = x // r, x % r
    c, d = p // r, p % r
    return a*c + (a*d + b*c + (b*d + r-1)//r + r-1)//r


@njit
def _redraw(V, mask, D, m, p, reciprocal):
    """Upper conditional costs on completion, including a fresh next-job bit."""
    rows, size, _ = V.shape
    out = np.empty((rows, size), np.int64)
    for k in range(rows):
        row = k & ~mask
        for j in range(size):
            total = 0
            for i in range(size-1 if k & mask else D-1, D-1 if k & mask else -1, -1):
                long = V[row+mask, i, j]
                diff = V[row, i, j] - long
                mix = long + _ceil_product(diff, p + (diff > 0))
                if i == size - 1:
                    total = mix
                else:
                    total += (mix - total + m-1)//m
            out[k, j] = total if k & mask else _ceil_product(total, reciprocal)
    return out


@njit
def _floor_rate(diff, rates):
    rate = rates[0] if diff >= 0 else rates[1]
    return (diff // 100000) * rate + ((diff % 100000) * rate) // 100000


@njit
def _residual(V, actions, P, N, ps, ne, slow, fast, tail):
    # Lower bound on (discount*V - cost - generator(V))*UNIT*10**4.
    n = len(tail) - 1
    low = 2**62
    for t in range(n + 1):
        for i in range(t + 1):
            for b in range(4):
                k = 4 * (t * (t+1)//2 + i) + b
                for x in range(V.shape[1]):
                    for y in range(V.shape[2]):
                        z = V[k, x, y]
                        a = V[k + 4*(t+2), x, y] if t < n else tail[i, 0]
                        c = V[k + 4*(t+1), x, y] if t < n else tail[i, 1]
                        r = 1000*z - 10000*UNIT*(2*t - i) + _floor_rate(z-a, ps) + _floor_rate(z-c, ne)
                        if actions[k, x, y] == 1:
                            q = V[k, x-1, y] if x else P[k-4*(t+1), y]
                            r += _floor_rate(z-q, slow if x == V.shape[1]-1 else fast)
                        elif actions[k, x, y] == 2:
                            q = V[k, x, y-1] if y else N[k-4*t, x]
                            r += _floor_rate(z-q, slow if y == V.shape[2]-1 else fast)
                        low = min(low, r)
    return low


def policy_upper(instance, s):
    if set(s) != {"kind", "n", "m", "h", "D", "actions_zlib_base64"}:
        raise ValueError("Supply marked FIFO parameters and the complete action table")
    n, m, h, D = (s[key] for key in ("n", "m", "h", "D"))
    if (not all(type(v) is int for v in (n, m, h, D))
            or not (1 <= n <= 30 and 2 <= m <= 180 and 0 < D < h < 600)):
        raise ValueError("Unsupported marked FIFO dimensions")
    c = json.loads(instance.read_bytes(), parse_float=F)
    if (c["initial"] != [0, 0] or c["holding_cost"] != [1, 2] or c["r"] != 1
            or c["incidence_matrix"] != [[1, 1]] or c["actual_load"] != F(9, 10)
            or c["discount_per_min"] != F(1, 10)):
        raise ValueError("Expected the registered single-server model")
    obs = c["observed"]
    mu = [*c["mu_per_minute"], F(60*sum(obs["positive_services_by_class"].values()),
                                   obs["total_service_seconds"])]
    mix = [c["class_mix"], F(obs["calls"]["PS"], sum(obs["calls"].values()))]
    if not (0 < min(mu) <= max(mu) <= F(1, 2) and 0 < min(mix) <= max(mix) < 1):
        raise ValueError("Invalid empirical rates")
    def box(values):
        return math.floor(min(values)*RATE), math.ceil(max(values)*RATE)
    ps = box([u * v * c["actual_load"] for u in mu for v in mix])
    ne = box([u * (1-v) * c["actual_load"] for u in mu for v in mix])
    short = 1 - F(m-1, m)**D
    if not F(1, 10) < short < F(9, 10):
        raise ValueError("Use a nondegenerate label split")
    actions = _actions(s, n, h)
    tail = np.array([[10*UNIT*(2*n-i+1+j) + 100*(UNIT//RATE)*(ps[1]+2*ne[1])
                      for j in range(2)] for i in range(n+1)], dtype=np.int64)
    weights = [F(m-1, m)**i * (1 if i == h else F(1, m)) for i in range(h+1)]
    conditional = np.array([float(w/(short if i < D else 1-short)) for i, w in enumerate(weights)])
    V = _evaluate(actions, n, m, D, ps[1]/RATE, ne[1]/RATE, float(mu[0]), float(short), conditional, tail)
    # With costs below 800, total transition rate below 92 and scaling 10**14,
    # the directed residuals and all intermediate products fit signed int64.
    if V.min() < 0 or max(V.max(), tail.max()) >= 800*UNIT:
        raise ArithmeticError("Cost table outside the certificate range")
    params = D, m, math.floor(PROB*short), math.ceil(PROB/short)
    P = _redraw(V, 2, *params)
    N = _redraw(V.swapaxes(1, 2), 1, *params)
    if min(P.min(), N.min()) < 0 or max(P.max(), N.max()) >= 800*UNIT:
        raise ArithmeticError("Conditional costs outside the certificate range")
    low = _residual(V, actions, P, N, ps, ne, box(mu), box([u*m for u in mu]), tail)
    # A constant shift leaves internal differences unchanged and adds at least
    # discount times the shift to each residual, including at the tail boundary.
    shift = max(0, -(int(low)//1000))
    initial = sum(w * int(P[b, i]) * (short if b < 2 else 1-short) * (short if b % 2 == 0 else 1-short)
                  for b in range(4) for i, w in enumerate(weights))
    return str(F(math.ceil(initial) + shift, UNIT))
